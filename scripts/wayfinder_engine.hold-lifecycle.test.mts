/**
 * #1915 N1/N2：旧票迁移与 Deep Agents 持有生命周期。真实切流模块与票级 flock 原样运行，
 * 只把执行器状态根与排空根指到临时目录；假 gh 拒绝所有未声明调用，不接触 GitHub。
 */
import { after, describe, test } from "node:test";
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, writeFileSync, rmSync } from "node:fs";
import { createServer, type AddressInfo } from "node:net";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { specBodyDigest, specRulingBody } from "./wayfinder_engine.mts";

const LOOPBACK = "127.0.0.1"; // DevSkim: ignore DS162092 有意使用本机回环（本地服务/测试），非调试残留

const repo = new URL("../", import.meta.url);
const RUNTIME_FILES = [
  "scripts/wayfinder_engine.mts", ".sandcastle/cliproxy-env.mts", ".sandcastle/main-model.mts",
  ".sandcastle/scheduler-config.mts", ".sandcastle/scheduler-config.json", ".sandcastle/drain-control.mts",
  ".sandcastle/drain-control.py", ".sandcastle/deepagents-cutover.mts", ".sandcastle/queue-policy.json",
  ".sandcastle/deepagents-pilot/pilot1742/cutover.py",
].map(file => [file, readFileSync(new URL(file, repo), "utf8")] as const);

function spawnAsync(cmd: string, args: string[], opts: { cwd: string; env: NodeJS.ProcessEnv; timeout: number }) {
  return new Promise<{ status: number | null; stdout: string; stderr: string }>((resolve, reject) => {
    const child = spawn(cmd, args, { cwd: opts.cwd, env: opts.env, stdio: ["ignore", "pipe", "pipe"] });
    let stdout = "", stderr = "";
    const timer = setTimeout(() => { child.kill("SIGKILL"); }, opts.timeout); // DevSkim: ignore DS172411 回调为函数字面量而非字符串
    child.stdout.on("data", d => { stdout += String(d); });
    child.stderr.on("data", d => { stderr += String(d); });
    child.once("error", err => { clearTimeout(timer); reject(err); });
    child.once("close", status => { clearTimeout(timer); resolve({ status, stdout, stderr }); });
  });
}
type Issue = { number: number; title: string; body: string; labels: string[]; state?: "OPEN" | "CLOSED" };
type Write = { n: number; args: string; before: string[] };
type Claim = { state: string; run_id: string; generation: number };

function handleFakeGh(root: string, a: string[]): { rc: number; stdout: string; stderr: string } {
  const p = join(root, "state.json");
  const s = JSON.parse(readFileSync(p, "utf8"));
  const cmd = a.join(" ");
  const val = (k: string) => a[a.indexOf(k) + 1];
  const save = () => writeFileSync(p, JSON.stringify(s));
  const out = (x: unknown) => {
    save();
    return { rc: 0, stdout: `${JSON.stringify(x)}\n`, stderr: "" };
  };
  const spec = { number: 2, title: "SPEC: fixture", body: s.body, state: "OPEN", labels: [] };
  const raw = (i: any) => ({
    ...i,
    id: i.number,
    labels: i.labels.map((name: string) => ({ name })),
    assignees: [],
    state: i.state ?? "OPEN",
    issue_dependencies_summary: { blocked_by: s.edges.filter((e: number[]) => e[0] === i.number).length },
    blockedBy: { nodes: s.edges.filter((e: number[]) => e[0] === i.number).map(() => ({ state: "OPEN" })) },
  });
  if (a[0] === "issue" && a[1] === "list") {
    return out(
      cmd.includes("wayfinder:map")
        ? [{ number: 1, title: "map", body: "", state: "OPEN", labels: [] }]
        : s.issues
            .filter((i: any) => i.labels.includes(val("--label")) && (i.state ?? "OPEN") === "OPEN")
            .map(raw),
    );
  }
  if (a[0] === "issue" && a[1] === "view") {
    return out(a[2] === "2" ? spec : raw(s.issues.find((i: any) => i.number === +a[2])));
  }
  if (a[0] === "issue" && a[1] === "create") {
    const i = {
      number: 101 + s.issues.length,
      title: val("--title"),
      body: readFileSync(val("--body-file"), "utf8"),
      labels: [],
    };
    s.issues.push(i);
    save();
    return { rc: 0, stdout: `https://github.com/fixture/repo/issues/${i.number}\n`, stderr: "" };
  }
  if (a[0] === "issue" && a[1] === "edit") {
    const i = s.issues.find((x: any) => x.number === +a[2]);
    s.writes.push({ n: +a[2], args: a.slice(3).join(" "), before: [...i.labels] });
    if (a.includes("--body")) i.body = val("--body");
    for (let k = 0; k < a.length; k++) {
      if (a[k] === "--add-label") i.labels = [...new Set([...i.labels, ...a[k + 1].split(",")])];
      if (a[k] === "--remove-label") i.labels = i.labels.filter((l: string) => !a[k + 1].split(",").includes(l));
    }
    return out({});
  }
  if (a[0] === "api") {
    const ep = a.find((x) => x.startsWith("repos/")) ?? "";
    if (cmd.includes("--method POST")) {
      if (ep.endsWith("/sub_issues")) {
        const n = +a.find((x) => x.startsWith("sub_issue_id="))!.split("=")[1];
        s.links = [...new Set([...s.links, n])];
      } else if (ep.endsWith("/dependencies/blocked_by")) {
        const n = +ep.split("/").at(-3)!;
        const d = +a.find((x) => x.startsWith("issue_id="))!.split("=")[1];
        s.edges.push([n, d]);
      } else {
        return { rc: 74, stdout: "", stderr: "" };
      }
      return out({});
    }
    if (ep.endsWith("/1/sub_issues"))
      return out([spec, ...s.issues.filter((i: any) => s.links.includes(i.number)).map(raw)]);
    if (ep.endsWith("/2/comments")) return out([s.pass]);
    if (ep.includes("/dependencies/blocked_by"))
      return out([
        s.edges
          .filter((e: number[]) => e[0] === +ep.split("/").at(-3)!)
          .map((e: number[]) => ({ id: e[1], number: e[1], state: "OPEN" })),
      ]);
    if (/issues\?/.test(ep)) {
      if (s.onScan && !s.scanned) {
        s.scanned = true;
        const t = s.issues.find((x: any) => x.number === 101);
        if (s.onScan === "mirror") t.labels = [...new Set([...t.labels, "deepagents"])];
        if (s.onScan === "intent") {
          mkdirSync(join(root, "exec/claims"), { recursive: true });
          writeFileSync(
            join(root, "exec/claims/101.json"),
            JSON.stringify({ state: "intent", run_id: "t101-1", generation: 1 }),
          );
        }
      }
      return out([[], s.issues.map(raw)]);
    }
    if (/issues\/\d+$/.test(ep)) {
      save();
      return { rc: 0, stdout: `${+ep.split("/").pop()!}\n`, stderr: "" };
    }
    return { rc: 74, stdout: "", stderr: `unexpected ${cmd}\n` };
  }
  return { rc: 74, stdout: "", stderr: `unexpected ${cmd}\n` };
}

const ghServer = createServer((sock) => {
  const chunks: Buffer[] = [];
  let handled = false;
  sock.on("data", (chunk) => {
    if (handled) return;
    chunks.push(chunk);
    const buf = Buffer.concat(chunks);
    const fields: string[] = [];
    let start = 0;
    for (let i = 0; i < buf.length; i++) {
      if (buf[i] === 0) {
        fields.push(buf.subarray(start, i).toString("utf8"));
        start = i + 1;
      }
    }
    if (fields.length < 2) return;
    const argc = Number(fields[1]);
    if (fields.length < 2 + argc) return;
    handled = true;
    try {
      const res = handleFakeGh(fields[0], fields.slice(2, 2 + argc));
      sock.end(`${res.rc}\0${res.stdout}\0${res.stderr}\0`);
    } catch (err) {
      sock.end(`1\0\0${String(err)}\n\0`);
    }
  });
});
const ghPortPromise = new Promise<number>((resolve, reject) => {
  ghServer.once("error", reject);
  ghServer.listen(0, LOOPBACK, () => {
    ghServer.unref();
    resolve((ghServer.address() as AddressInfo).port);
  });
});
after(() => {
  ghServer.close();
});

const fakeGhStub = (port: number) => `#!/bin/bash
exec 3<>"/dev/tcp/${LOOPBACK}/${port}"
printf '%s\\0%d\\0' "$FIXTURE" "$#" >&3
for a in "$@"; do printf '%s\\0' "$a" >&3; done
IFS= read -r -d '' rc <&3
IFS= read -r -d '' out <&3
IFS= read -r -d '' err <&3
[ -n "$out" ] && printf '%s' "$out"
[ -n "$err" ] && printf '%s' "$err" >&2
exit "$rc"
`;

async function fixture(issues: Issue[], o: { claim?: Claim; onScan?: "mirror" | "intent"; legacyOpen?: boolean } = {}) {
  const root = mkdtempSync(join(tmpdir(), "wfe-hold-"));
  const drain = join(root, "drain"), exec = join(root, "exec");
  for (const dir of [join(root, "scripts"), join(root, ".sandcastle/deepagents-pilot/pilot1742"), drain, join(exec, "claims")]) mkdirSync(dir, { recursive: true });
  // 执行器持有只在切流后存在：缺省夹具是有效切流（旧入口 draining，引擎走新队列准入）；legacyOpen 模拟旧入口未冻结。
  writeFileSync(join(drain, "state.json"), JSON.stringify({ v: 1, mode: o.legacyOpen ? "open" : "draining", generation: 1 }));
  if (!o.legacyOpen) writeFileSync(join(exec, "cutover.json"), JSON.stringify({ v: 1, drain_generation: 1, frozen_at: "fixture",
    legacy_snapshot: [], workers_log_length: 0, workers_log_path: "/fixture/workers.jsonl", open_claims: [], remote_jobs_idle: true,
    remote_freeze_var: "1", variable_source: "user-token-readonly", release_label: "deepagents:queue", engine_head: "a".repeat(40),
    legacy_services_unloaded: ["com.newchanlun.sandcastle-claimer", "com.newchanlun.sandcastle-harvest"] }));
  for (const [file, rawText] of RUNTIME_FILES) {
    let text = rawText;
    if (file.endsWith("drain-control.mts")) text = text.replace('"/Volumes/AgentStorage/newchanlun-legacy-drain"', JSON.stringify(drain));
    if (file.endsWith("deepagents-cutover.mts")) text = text.replace('"/Volumes/AgentStorage/deepagents-exec"', JSON.stringify(exec));
    if (file === "scripts/wayfinder_engine.mts" && process.env.HOLD_ENGINE_SOURCE) text = readFileSync(process.env.HOLD_ENGINE_SOURCE, "utf8");
    writeFileSync(join(root, file), text);
  }
  if (o.claim) writeFileSync(join(exec, "claims", "101.json"), JSON.stringify(o.claim));
  const body = "<!-- wayfinder-split -->\n```json\n" + JSON.stringify({ tickets: [
    { id: "S1", title: "first", depends_on: [] }, { id: "S2", title: "second", depends_on: ["S1"] }] }) + "\n```";
  const pass = { user: { login: "fixture" }, created_at: "2026-11-07T01:00:00Z",
    body: specRulingBody({ specNumber: 2, verdict: "PASS", author: "draft", reviewer: "review", digest: specBodyDigest(body), evidence: "/fake/review" }) };
  writeFileSync(join(root, "state.json"), JSON.stringify({ body, pass, issues, links: issues.map(i => i.number),
    edges: [[102, 101]], writes: [], onScan: o.onScan ?? null }));
  writeFileSync(join(root, "gh"), fakeGhStub(await ghPortPromise), { mode: 0o755 });
  const run = () => spawnAsync(process.execPath, ["--experimental-strip-types", "scripts/wayfinder_engine.mts", "--live", "--once"], {
    cwd: root, timeout: 30_000,
    env: { ...process.env, PATH: `${root}:${process.env.PATH}`, FIXTURE: root, GH_REPO: "fixture/repo",
      WAYFINDER_ORCHESTRATOR: "fixture", WAYFINDER_GH_MAX_ATTEMPTS: "1" } });
  const read = () => JSON.parse(readFileSync(join(root, "state.json"), "utf8")) as { issues: Issue[]; writes: Write[] };
  const edit = (f: (s: { issues: Issue[] }) => void) => { const s = read(); f(s); writeFileSync(join(root, "state.json"), JSON.stringify(s)); };
  return { root, exec, run, read, edit, done: () => rmSync(root, { recursive: true, force: true }) };
}

const legacy = (labels: string[], state: "OPEN" | "CLOSED" = "OPEN"): Issue[] => [
  { number: 101, title: "[impl] S1 first", body: "原实施票的额外验收条件", labels, state },
  { number: 102, title: "[impl] S2 second", body: "", labels: [] },
];
const published = (i: Issue) => /wayfinder-published:/.test(i.body);

describe("hold-lifecycle", { concurrency: 6 }, () => {
test("N1 已关旧票：持有记录与镜像都还在，迁移照常完成整份 SPEC 的发布", async () => {
  const f = await fixture(legacy(["deepagents", "deepagents:queue"], "CLOSED"), { claim: { state: "active", run_id: "t101-1", generation: 1 } });
  try {
    for (let n = 0; n < 3; n++) {
      const r = await f.run();
      assert.equal(r.status, 0, r.stderr);
      assert.doesNotMatch(r.stderr, /执行失败|unexpected/, r.stderr);
    }
    const [s1, s2] = f.read().issues;
    assert.ok(published(s1!) && published(s2!), "两张计划票都补齐发布凭据");
    assert.ok(!s1!.labels.includes("ready-for-agent"), "已关票不被放行");
    assert.ok(s2!.labels.includes("ready-for-agent"), "S2 发布");
  } finally { f.done(); }
});

test("N1 开着的旧票：释放排空前镜像在、每轮等待且零写入；释放摘镜像后迁移完成", async () => {
  const f = await fixture(legacy(["deepagents", "deepagents:queue"]),
    { claim: { state: "released", run_id: "t101-1", generation: 1 } });
  try {
    for (let n = 0; n < 2; n++) {
      const r = await f.run();
      assert.equal(r.status, 0, r.stderr);
      assert.match(r.stderr, /#101 票面仍有 deepagents 镜像.*重跑 executor release/);
    }
    assert.deepEqual(f.read().writes.filter(w => w.n === 101), [], "持有未结束时不碰旧票");
    f.edit(s => { s.issues[0]!.labels = s.issues[0]!.labels.filter(l => l !== "deepagents"); });
    for (let n = 0; n < 3; n++) assert.doesNotMatch((await f.run()).stderr, /执行失败/);
    const s = f.read();
    assert.equal(s.issues.length, 2, "不重复建票");
    assert.ok(published(s.issues[0]!) && published(s.issues[1]!));
    assert.match(s.issues[0]!.body, /原实施票的额外验收条件/);
  } finally { f.done(); }
});

test("旧入口未冻结：带 sandcastle 的旧票不迁移、零写入；旧消费者照常可领，冻结切流后才迁移", async () => {
  const f = await fixture(legacy(["sandcastle"]), { legacyOpen: true });
  try {
    for (let n = 0; n < 2; n++) {
      const r = await f.run();
      assert.equal(r.status, 0, r.stderr);
      assert.match(r.stderr, /#101 迁移要改票面，但旧 Sandcastle 入口未冻结/);
    }
    assert.deepEqual(f.read().writes.filter(w => w.n === 101), [], "未冻结时不改写、不摘标签");
    assert.equal(f.read().issues[0]!.body, "原实施票的额外验收条件");
    // 冻结旧入口并写入有效切流记录：引擎改走新队列准入，旧消费者领不到票，迁移完成。
    writeFileSync(join(f.root, "drain", "state.json"), JSON.stringify({ v: 1, mode: "draining", generation: 1 }));
    writeFileSync(join(f.exec, "cutover.json"), JSON.stringify({ v: 1, drain_generation: 1, frozen_at: "fixture",
      legacy_snapshot: [], workers_log_length: 0, workers_log_path: "/fixture/workers.jsonl", open_claims: [], remote_jobs_idle: true,
      remote_freeze_var: "1", variable_source: "user-token-readonly", release_label: "deepagents:queue", engine_head: "a".repeat(40),
      legacy_services_unloaded: ["com.newchanlun.sandcastle-claimer", "com.newchanlun.sandcastle-harvest"] }));
    for (let n = 0; n < 3; n++) assert.doesNotMatch((await f.run()).stderr, /执行失败/);
    const s = f.read();
    assert.ok(published(s.issues[0]!), "切流后完成迁移与发布");
    assert.ok(!s.issues[0]!.labels.includes("sandcastle"), "迁移摘掉旧放行标签");
    assert.match(s.issues[0]!.body, /原实施票的额外验收条件/);
  } finally { f.done(); }
});

for (const onScan of ["mirror", "intent"] as const) {
  test(`N2 分页后才出现的持有（${onScan === "mirror" ? "镜像标签" : "本机 intent 记录、镜像未挂"}）：锁内重读后不摘放行标签、不改正文`, async () => {
    const f = await fixture(legacy(["deepagents:queue"]), { onScan });
    try {
      const r = await f.run();
      assert.equal(r.status, 0, r.stderr);
      const s = f.read();
      assert.deepEqual(s.writes.filter(w => w.n === 101), [], JSON.stringify(s.writes));
      assert.ok(s.issues[0]!.labels.includes("deepagents:queue"));
      assert.equal(s.issues[0]!.body, "原实施票的额外验收条件");
      assert.match(r.stderr, /未完整发布的 #101 (票面仍有 deepagents 镜像|正由 t101-1 持有（intent）)/);
    } finally { f.done(); }
  });
}

test("N2 执行器正持票级锁（领取或释放进行中）：迁移不写，下一轮重试", async () => {
  const f = await fixture(legacy(["deepagents:queue"]));
  const holder = spawn("python3", ["-c", "import fcntl,os,sys\nfd=os.open(sys.argv[1],os.O_RDWR|os.O_CREAT,0o600)\nfcntl.flock(fd,fcntl.LOCK_EX)\nprint('locked',flush=True)\nsys.stdin.read()",
    join(f.exec, "claims", "101.lock")], { stdio: ["pipe", "pipe", "inherit"] });
  try {
    await new Promise<void>((resolve, reject) => {
      holder.stdout.once("data", () => resolve());
      holder.once("exit", () => reject(new Error("lock holder exited")));
    });
    const r = await f.run();
    assert.equal(r.status, 0, r.stderr);
    assert.deepEqual(f.read().writes.filter(w => w.n === 101), []);
    assert.match(r.stderr, /#101 的票级动作锁正被执行器持有/);
  } finally {
    holder.stdin.end();
    await new Promise(resolve => holder.once("exit", resolve));
    f.done();
  }
});

});
