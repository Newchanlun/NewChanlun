import { after, describe, test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync, spawn, type ChildProcess } from "node:child_process";
import { cpSync, mkdtempSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { DEEPAGENTS_OUTPUT_PROTOCOL, workerOutputSchema } from "./codex-child.ts";

const valid = { status: "completed", summary: "已核查", findings: [], validation: ["离线"], confidence: "high", caveats: [] };
const legacy = { status: "completed", summary: "旧协议", findings: [], validation: [] };
const cases = [
  { name: "Kimi 六键成功", output: valid, success: true },
  { name: "Kimi blocked 终态", output: { ...valid, status: "blocked" }, result: true },
  { name: "Kimi failed 终态", output: { ...valid, status: "failed" }, result: true },
  { name: "六键协议拒绝四键", output: legacy },
  { name: "拒绝多余键", output: { ...valid, extra: true } },
  { name: "拒绝错误类型", output: { ...valid, caveats: "none" } },
  { name: "拒绝非 JSON", text: "正在开始工作" },
  { name: "拒绝缺失完成事件", output: valid, incomplete: true },
  { name: "拒绝失败事件", output: valid, failed: true },
  { name: "拒绝非零退出", output: valid, exit: 1 },
  { name: "拒绝模型漂移", output: valid, actual: "claude-opus-5-5" },
  { name: "历史四键协议", output: legacy, protocol: "legacy", success: true },
  { name: "Opus 保留 schema", output: valid, model: "claude-opus-5-5", success: true },
  { name: "历史角色模型 gpt-6-astra 兼容", output: valid, model: "gpt-6-astra", success: true },
];

let seedRepo: { root: string; repo: string; head: string } | undefined;
function getSeedRepo() {
  if (seedRepo) return seedRepo;
  const root = mkdtempSync(join(tmpdir(), "boat-protocol-seed-"));
  const repo = join(root, "repo");
  mkdirSync(repo, { recursive: true });
  const git = (...args: string[]) => execFileSync("git", ["-C", repo, ...args], { encoding: "utf8" }).trim();
  git("init", "-q", "-b", "main");
  writeFileSync(join(repo, "README"), "fixture\n"); git("add", ".");
  git("-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid", "commit", "-qm", "fixture");
  seedRepo = { root, repo, head: git("rev-parse", "HEAD") };
  return seedRepo;
}

type WorkerFixture = { root: string; events: unknown[]; exit: number; actual: string } | { rejectCreate: true };
type WorkerRun = { status: number | null; stderr: string };

let workerHost: {
  dir: string;
  child: ChildProcess;
  queue: Promise<void>;
  close: () => void;
} | undefined;

function getWorkerHost() {
  if (workerHost) return workerHost;
  const dir = mkdtempSync(join(tmpdir(), "boat-worker-host-"));
  const dockerMod = `import { writeFileSync } from "node:fs";
    export const docker = () => ({ create: async () => {
      const f = globalThis.__boatFixture;
      if (!f || f.rejectCreate) throw new Error("should not create container");
      return {
        copyFileIn: async () => {},
        copyFileOut: async (source, target) => writeFileSync(target, source === "/tmp/newchanlun-exit"
          ? String(f.exit) : JSON.stringify({ type: "turn_context", payload: { model: f.actual } }) + "\\n"),
        exec: async (command, options) => {
          if (!options?.onLine) return { exitCode: 0, stdout: "/sessions/fixture-session.jsonl\\n" };
          writeFileSync(f.root + "/observed.json", JSON.stringify({ command, stdin: options.stdin }));
          for (const event of f.events) options.onLine(JSON.stringify(event));
          return { exitCode: f.exit, stdout: "" };
        },
        close: async () => writeFileSync(f.root + "/closed", "yes"),
      };
    } });`;
  const modules: Record<string, string> = {
    "@ai-hero/sandcastle/sandboxes/docker": dockerMod,
    "./docker-isolation.mts": "export const assertContainerIsolationContract = () => ({}); export const hardenProvider = x => x;",
  };
  const loader = join(dir, "loader.mjs");
  writeFileSync(loader, `import { registerHooks } from "node:module";
    const modules = ${JSON.stringify(modules)};
    registerHooks({ resolve(s, c, next) {
      const base = c.parentURL?.split("?")[0];
      return base?.endsWith("/boat-worker.mts") && s in modules
        ? { url: "data:text/javascript," + encodeURIComponent(modules[s]), shortCircuit: true }
        : next(s, c);
    } });`);
  const runner = join(dir, "runner.mjs");
  const workerUrl = pathToFileURL(resolve(".sandcastle/boat-worker.mts")).href;
  writeFileSync(runner, `
    let seq = 0;
    process.on("message", async (msg) => {
      try {
        globalThis.__boatFixture = msg.fixture;
        process.argv[2] = msg.requestPath;
        await import(${JSON.stringify(workerUrl)} + "?case=" + (++seq));
        process.removeAllListeners("SIGTERM");
        process.send({ id: msg.id, status: 0, stderr: "" });
      } catch (err) {
        process.removeAllListeners("SIGTERM");
        process.send({ id: msg.id, status: 1, stderr: String(err?.stack ?? err) });
      }
    });
  `);
  const child = spawn(process.execPath, [
    "--no-warnings", "--experimental-transform-types", "--import", loader, runner,
  ], { stdio: ["ignore", "pipe", "pipe", "ipc"] });
  child.stdout?.resume();
  child.stderr?.resume();
  workerHost = {
    dir,
    child,
    queue: Promise.resolve(),
    close() {
      child.kill("SIGKILL");
      rmSync(dir, { recursive: true, force: true });
    },
  };
  return workerHost;
}

let nextReqId = 0;
function runBoatCase(requestPath: string, fixture: WorkerFixture): Promise<WorkerRun> {
  const host = getWorkerHost();
  const id = ++nextReqId;
  const result = host.queue.then(() => new Promise<WorkerRun>((res, rej) => {
    const timer = setTimeout(() => { // DevSkim: ignore DS172411 回调为函数字面量而非字符串
      cleanup();
      rej(new Error("boat-worker host timed out"));
    }, 15000);
    const onMessage = (msg: { id: number; status: number | null; stderr: string }) => {
      if (msg?.id !== id) return;
      cleanup();
      res({ status: msg.status, stderr: msg.stderr });
    };
    const onExit = (code: number | null) => {
      cleanup();
      rej(new Error(`boat-worker host exited early with code ${code}`));
    };
    const cleanup = () => {
      clearTimeout(timer);
      host.child.off("message", onMessage);
      host.child.off("exit", onExit);
    };
    host.child.on("message", onMessage);
    host.child.on("exit", onExit);
    host.child.send({ id, requestPath, fixture });
  }));
  host.queue = result.then(() => undefined, () => undefined);
  return result;
}

after(() => {
  if (workerHost) { workerHost.close(); workerHost = undefined; }
  if (seedRepo) rmSync(seedRepo.root, { recursive: true, force: true });
});

describe("boat-worker", { concurrency: 4 }, () => {
for (const sample of cases) test(sample.name, async () => {
  const seed = getSeedRepo();
  const dir = mkdtempSync(join(tmpdir(), "boat-protocol-"));
  try {
    const root = join(dir, "package"), repo = join(root, "repo"), claim = join(root, "claim");
    mkdirSync(root, { recursive: true }); mkdirSync(claim); mkdirSync(join(dir, "private"));
    cpSync(seed.repo, repo, { recursive: true });
    const head = seed.head, model = sample.model ?? "kimi-k3.1-pro";
    const events = [
      { type: "thread.started", thread_id: "fixture-session" },
      { type: "item.completed", item: { type: "agent_message", text: sample.text ?? JSON.stringify(sample.output) } },
      ...(!sample.incomplete ? [{ type: sample.failed ? "turn.failed" : "turn.completed" }] : []),
    ];
    const fixture = { root, events, exit: sample.exit ?? 0, actual: sample.actual ?? model };
    writeFileSync(join(dir, "private/model-key"), "fixture-only");
    const request = { root, model, mode: "execute", ticket: 1911, image: "sha256:" + "a".repeat(64),
      endpoint: "https://fixture.invalid/v1", identity: { run_id: "t1911-1", target_head: head },
      package_id: "fixture", allowed_prefixes: ["demo/"], prompt: "完成离线任务",
      ...(sample.protocol === "legacy" ? {} : { output_protocol: DEEPAGENTS_OUTPUT_PROTOCOL }) };
    writeFileSync(join(root, "request.json"), JSON.stringify(request));
    const child = await runBoatCase(join(root, "request.json"), fixture);
    assert.equal(child.status, 0, child.stderr);
    const observed = JSON.parse(readFileSync(join(root, "observed.json"), "utf8"));
    assert.match(observed.command, /--disable multi_agent/);
    assert.match(observed.command, new RegExp(model.replaceAll(".", "\\.")));
    const receipt = JSON.parse(readFileSync(join(claim, "receipt.json"), "utf8"));
    if (model === "kimi-k3.1-pro") {
      assert.doesNotMatch(observed.command, /--output-schema/);
      const schema = JSON.parse(observed.stdin.split("：\n").at(-1));
      assert.deepEqual(schema, workerOutputSchema(sample.protocol === "legacy" ? "legacy" : DEEPAGENTS_OUTPUT_PROTOCOL));
      assert.equal(receipt.record.output_contract, "prompt");
    } else {
      assert.match(observed.command, /--output-schema \/tmp\/output.schema.json/);
      assert.equal(receipt.record.output_contract, "schema");
    }
    assert.equal(receipt.state, "terminal");
    assert.equal(receipt.record.status, sample.success ? "completed" : "failed");
    if (sample.success || sample.result) assert.deepEqual(receipt.record.result, sample.output);
    else assert.ok(receipt.record.failure_reason);
    assert.deepEqual(receipt.files, []);
    assert.equal(readFileSync(join(root, "closed"), "utf8"), "yes");
  } finally { rmSync(dir, { recursive: true, force: true }); }
});
test("Boat 工蜂边界拒绝仅限正式独审的模型 gemini-4-neon-xhigh（建容器前失败）", async () => {
  const seed = getSeedRepo();
  const dir = mkdtempSync(join(tmpdir(), "boat-neon-reject-"));
  try {
    const root = join(dir, "package"), repo = join(root, "repo"), claim = join(root, "claim");
    mkdirSync(root, { recursive: true }); mkdirSync(claim); mkdirSync(join(dir, "private"));
    cpSync(seed.repo, repo, { recursive: true });
    const head = seed.head;
    writeFileSync(join(dir, "private/model-key"), "fixture-only");
    writeFileSync(join(root, "request.json"), JSON.stringify({
      root, model: "gemini-4-neon-xhigh", mode: "review", ticket: 1911, image: "sha256:" + "a".repeat(64),
      endpoint: "https://fixture.invalid/v1", identity: { run_id: "t1911-1", target_head: head },
      package_id: "fixture", allowed_prefixes: ["demo/"], prompt: "完成离线任务",
      output_protocol: DEEPAGENTS_OUTPUT_PROTOCOL,
    }));
    const child = await runBoatCase(join(root, "request.json"), { rejectCreate: true });
    assert.equal(child.status, 0, child.stderr);
    const receipt = JSON.parse(readFileSync(join(claim, "receipt.json"), "utf8"));
    assert.equal(receipt.state, "unknown");
    assert.equal(receipt.exit_code, null);
    assert.equal(receipt.record.status, "failed");
    assert.match(receipt.record.failure_reason, /仅限正式独审入口使用/);
  } finally { rmSync(dir, { recursive: true, force: true }); }
});

test("Boat 工蜂边界拒绝缺失或空字符串的 request.model（建容器前失败）", async () => {
  const seed = getSeedRepo();
  for (const badModel of [undefined, "", "   "]) {
    const dir = mkdtempSync(join(tmpdir(), "boat-missing-model-"));
    try {
      const root = join(dir, "package"), repo = join(root, "repo"), claim = join(root, "claim");
      mkdirSync(root, { recursive: true }); mkdirSync(claim); mkdirSync(join(dir, "private"));
      cpSync(seed.repo, repo, { recursive: true });
      const head = seed.head;
      writeFileSync(join(dir, "private/model-key"), "fixture-only");
      const req: Record<string, unknown> = {
        root, mode: "review", ticket: 1911, image: "sha256:" + "a".repeat(64),
        endpoint: "https://fixture.invalid/v1", identity: { run_id: "t1911-1", target_head: head },
        package_id: "fixture", allowed_prefixes: ["demo/"], prompt: "完成离线任务",
        output_protocol: DEEPAGENTS_OUTPUT_PROTOCOL,
      };
      if (badModel !== undefined) req.model = badModel;
      writeFileSync(join(root, "request.json"), JSON.stringify(req));
      const child = await runBoatCase(join(root, "request.json"), { rejectCreate: true });
      assert.equal(child.status, 0, child.stderr);
      const receipt = JSON.parse(readFileSync(join(claim, "receipt.json"), "utf8"));
      assert.equal(receipt.state, "unknown");
      assert.equal(receipt.exit_code, null);
      assert.equal(receipt.record.status, "failed");
      assert.match(receipt.record.failure_reason, /缺少有效模型/);
    } finally { rmSync(dir, { recursive: true, force: true }); }
  }
});
});
