import { spawn, type ChildProcessByStdio } from "node:child_process";
import { readFileSync } from "node:fs";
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

  constructor(onDead: () => void) {
    this.onDead = onDead;
    this.child = spawn("python3", [HELPER, "serve"], { stdio: ["pipe", "pipe", "pipe"] });
    this.child.stderr.on("data", (d) => { this.stderr += String(d); });
    this.child.stdout.on("data", (d) => {
      this.buf += String(d);
      let nl = this.buf.indexOf("\n");
      while (nl >= 0) {
        const line = this.buf.slice(0, nl).trim();
        this.buf = this.buf.slice(nl + 1);
        if (line) {
          const reply = JSON.parse(line) as ServeReply;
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
    const fail = (err: Error) => {
      if (this.closed) return;
      this.closed = true;
      this.onDead();
      for (const [, w] of this.pending) w.reject(err);
      this.pending.clear();
    };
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
  }
}

let sharedHelper: DrainHelperClient | null = null;
let exitHookInstalled = false;
function getHelper(): DrainHelperClient {
  if (!sharedHelper) {
    const client = new DrainHelperClient(() => { if (sharedHelper === client) sharedHelper = null; });
    sharedHelper = client;
    if (!exitHookInstalled) {
      exitHookInstalled = true;
      process.once("exit", () => { sharedHelper?.shutdown(); });
    }
  }
  return sharedHelper;
}

export async function withLegacyAdmission<T>(action: () => T | Promise<T>, root = DRAIN_ROOT): Promise<T> {
  return getHelper().run({ cmd: "hold", root }, action);
}

export async function withFrozenAdmission<T>(action: () => T | Promise<T>, o: { generation: number; control: string; controlMode?: "sh" | "ex"; root?: string }): Promise<T> {
  if (!Number.isSafeInteger(o.generation) || o.generation <= 0) throw new DrainFrozenError("冻结代次无效");
  return getHelper().run({ cmd: "hold", root: o.root ?? DRAIN_ROOT, frozen_generation: o.generation, control: o.control, control_mode: o.controlMode ?? "sh" }, action);
}

export async function withFileLock<T>(path: string, action: () => T | Promise<T>, o: { nonblock?: boolean } = {}): Promise<T> {
  return getHelper().run({ cmd: "lock", path, nonblock: Boolean(o.nonblock) }, action);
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
