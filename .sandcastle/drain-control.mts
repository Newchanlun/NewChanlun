import { spawn, type ChildProcessByStdio } from "node:child_process";
import { accessSync, closeSync, constants, openSync, readFileSync, readSync } from "node:fs";
import { delimiter, join } from "node:path";
import type { Readable, Writable } from "node:stream";
import { fileURLToPath } from "node:url";

export const DRAIN_ROOT = "/Volumes/AgentStorage/newchanlun-legacy-drain";
const HELPER = fileURLToPath(new URL("./drain-control.py", import.meta.url));

export class DrainFrozenError extends Error {}
export class LockBusyError extends Error {}

export function drainRequested(root = DRAIN_ROOT): boolean {
  try {
    const state = JSON.parse(readFileSync(`${root}/state.json`, "utf8"));
    return state?.v !== 1 || !Number.isInteger(state.generation) || state.generation < 0 || state.mode !== "open";
  } catch (error) {
    return (error as NodeJS.ErrnoException).code !== "ENOENT";
  }
}

interface ServeReply {
  id: number;
  status: "admitted" | "busy" | "frozen" | "error" | "released";
  error?: string;
}

class DrainHelperClient {
  private readonly child: ChildProcessByStdio<Writable, Readable, Readable>;
  private nextId = 1;
  private readonly pending = new Map<number, { resolve: (r: ServeReply) => void; reject: (e: Error) => void }>();
  private activeHolds = 0;
  private closed = false;
  private stderr = "";
  private buf = "";
  private readonly onDead: () => void;

  constructor(pythonBin: string, onDead: () => void) {
    this.onDead = onDead;
    this.child = spawn(pythonBin, [HELPER, "serve"], { stdio: ["pipe", "pipe", "pipe"] });
    const fail = (err: Error) => {
      if (this.closed) return;
      this.closed = true;
      this.onDead();
      for (const [, w] of this.pending) w.reject(err);
      this.pending.clear();
      this.syncRef();
    };
    this.child.stdin.on("error", (err) => fail(new DrainFrozenError(err.message || "drain-control helper stdin error")));
    this.child.stdout.on("error", (err) => fail(new DrainFrozenError(err.message || "drain-control helper stdout error")));
    this.child.stderr.on("error", (err) => fail(new DrainFrozenError(err.message || "drain-control helper stderr error")));
    this.child.stderr.on("data", (d) => { this.stderr += String(d); });
    this.child.stdout.on("data", (d) => {
      this.buf += String(d);
      let nl = this.buf.indexOf("\n");
      while (nl >= 0) {
        const line = this.buf.slice(0, nl).trim();
        this.buf = this.buf.slice(nl + 1);
        if (line) {
          let reply: ServeReply;
          try {
            reply = JSON.parse(line) as ServeReply;
          } catch (err) {
            fail(new DrainFrozenError(`drain-control helper invalid reply: ${err instanceof Error ? err.message : String(err)}`));
            return;
          }
          const wait = this.pending.get(reply.id);
          if (wait) {
            this.pending.delete(reply.id);
            wait.resolve(reply);
          }
        }
        nl = this.buf.indexOf("\n");
      }
      this.syncRef();
    });
    this.child.once("error", fail);
    this.child.once("exit", () => fail(new DrainFrozenError(this.stderr.trim() || "drain-control helper exited")));
    this.syncRef();
  }

  private syncRef(): void {
    const busy = this.pending.size > 0 || this.activeHolds > 0;
    const streams = [this.child.stdin, this.child.stdout, this.child.stderr] as Array<{ ref?: () => void; unref?: () => void }>;
    if (busy) {
      this.child.ref();
      for (const s of streams) s.ref?.();
    } else {
      this.child.unref();
      for (const s of streams) s.unref?.();
    }
  }

  private send(id: number, message: Record<string, unknown>): Promise<ServeReply> {
    if (this.closed) return Promise.reject(new DrainFrozenError("drain-control helper closed"));
    return new Promise<ServeReply>((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
      this.syncRef();
      this.child.stdin.write(JSON.stringify(message) + "\n", (err) => {
        if (err) {
          this.pending.delete(id);
          this.syncRef();
          reject(err);
        }
      });
    });
  }

  async run<T>(payload: Record<string, unknown>, action: () => T | Promise<T>): Promise<T> {
    const id = this.nextId++;
    const reply = await this.send(id, { ...payload, op: "acquire", id });
    if (reply.status === "busy") throw new LockBusyError("运行锁正被另一活进程持有，拒绝");
    if (reply.status !== "admitted") throw new DrainFrozenError(reply.error?.trim() || "旧入口已冻结，未新增动作");
    this.activeHolds++;
    this.syncRef();
    try {
      return await action();
    } finally {
      this.activeHolds--;
      try {
        if (!this.closed) await this.send(id, { op: "release", id });
      } catch {
        // helper 退出时内核已自动释放其全部 flock。
      } finally {
        this.syncRef();
      }
    }
  }

  shutdown(): void {
    if (this.closed) return;
    this.closed = true;
    try { this.child.stdin.end(); } catch { /* 忽略已关闭管道 */ }
    try { this.child.kill("SIGKILL"); } catch { /* 忽略已退出进程 */ }
  }
}

/** 仅当 PATH 上首个可执行 python3 是原生二进制（非测试注入的 #!/bin/sh 替身）时复用常驻 helper。 */
function resolveNativePython3(): string | null {
  const pathEnv = process.env.PATH ?? "";
  for (const dir of pathEnv.split(delimiter)) {
    if (!dir) continue;
    const candidate = join(dir, "python3");
    try {
      accessSync(candidate, constants.X_OK);
    } catch {
      continue;
    }
    const header = Buffer.alloc(2);
    let fd: number | undefined;
    try {
      fd = openSync(candidate, "r");
      const n = readSync(fd, header, 0, 2, 0);
      // 跳过 #! 脚本替身（如 swarm-precheck / merge-source / swarm-planning 注入的伪 python3）
      if (n === 2 && header[0] === 0x23 && header[1] === 0x21) return null;
      return candidate;
    } catch {
      return null;
    } finally {
      if (fd !== undefined) {
        try { closeSync(fd); } catch { /* 忽略 */ }
      }
    }
  }
  return null;
}

let sharedHelper: { bin: string; client: DrainHelperClient } | null = null;
let exitHookInstalled = false;
function getHelper(): DrainHelperClient | null {
  const pythonBin = resolveNativePython3();
  if (!pythonBin) return null;
  if (sharedHelper && sharedHelper.bin === pythonBin) return sharedHelper.client;
  const client = new DrainHelperClient(pythonBin, () => {
    if (sharedHelper?.client === client) sharedHelper = null;
  });
  sharedHelper = { bin: pythonBin, client };
  if (!exitHookInstalled) {
    exitHookInstalled = true;
    process.once("exit", () => { sharedHelper?.client.shutdown(); });
  }
  return client;
}

export async function withLegacyAdmission<T>(action: () => T | Promise<T>, root = DRAIN_ROOT): Promise<T> {
  const helper = getHelper();
  if (!helper) return withAdmission(action, [HELPER, "hold", "--root", root]);
  return helper.run({ cmd: "hold", root }, action);
}

export async function withFrozenAdmission<T>(action: () => T | Promise<T>, o: { generation: number; control: string; controlMode?: "sh" | "ex"; root?: string }): Promise<T> {
  if (!Number.isSafeInteger(o.generation) || o.generation <= 0) throw new DrainFrozenError("冻结代次无效");
  const helper = getHelper();
  if (!helper) {
    return withAdmission(action, [HELPER, "hold", "--root", o.root ?? DRAIN_ROOT, "--frozen-generation", String(o.generation), "--control", o.control, "--control-mode", o.controlMode ?? "sh"]);
  }
  return helper.run({ cmd: "hold", root: o.root ?? DRAIN_ROOT, frozen_generation: o.generation, control: o.control, control_mode: o.controlMode ?? "sh" }, action);
}

export async function withFileLock<T>(path: string, action: () => T | Promise<T>, o: { nonblock?: boolean } = {}): Promise<T> {
  const helper = getHelper();
  if (!helper) return withAdmission(action, [HELPER, "lock", "--path", path, ...(o.nonblock ? ["--nonblock"] : [])]);
  return helper.run({ cmd: "lock", path, nonblock: Boolean(o.nonblock) }, action);
}

export async function withAdmission<T>(action: () => T | Promise<T>, args: string[]): Promise<T> {
  const child = spawn("python3", args, { stdio: ["pipe", "pipe", "pipe"] });
  let errors = "";
  child.stderr.on("data", (data) => { errors += String(data); });
  const ended = new Promise<number | null>((resolve, reject) => {
    child.once("error", reject);
    child.once("exit", resolve);
  });
  try {
    const first = await new Promise<string>((resolve, reject) => {
      let output = "";
      child.stdout.on("data", (data) => {
        output += String(data);
        if (output.includes("\n")) resolve(output.slice(0, output.indexOf("\n")).trim());
      });
      child.once("error", reject);
      child.once("exit", () => resolve(""));
    });
    if (first === "busy") throw new LockBusyError("运行锁正被另一活进程持有，拒绝");
    if (first !== "admitted") { child.stdin.end(); await ended; throw new DrainFrozenError(errors.trim() || "旧入口已冻结，未新增动作"); }
    return await action();
  } finally {
    child.stdin.end();
    await ended;
  }
}
