/** #1915：完整单轮入口的扫描后变更反例；假 gh 拒绝所有未声明调用，不接触 GitHub。 */
import { describe, test } from "node:test";
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, writeFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { specBodyDigest, specRulingBody } from "./wayfinder_engine.mts";

const repo = new URL("../", import.meta.url);
const RUNTIME_FILES = [
  "scripts/wayfinder_engine.mts", ".sandcastle/cliproxy-env.mts", ".sandcastle/main-model.mts",
  ".sandcastle/scheduler-config.mts", ".sandcastle/scheduler-config.json", ".sandcastle/drain-control.mts",
  ".sandcastle/drain-control.py", ".sandcastle/deepagents-cutover.mts", ".sandcastle/queue-policy.json",
].map(file => [file, readFileSync(new URL(file, repo), "utf8")] as const);

const FAKE_GH = [
  '#!/bin/sh',
  'set -eu',
  'R="$WFE_FIXTURE"',
  'emit() {',
  '  IFS= read -r line < "$R/$1"',
  '  printf "%s\\n" "$line"',
  '}',
  'rec() {',
  '  for a in "$@"; do printf "%s\\037" "$a"; done >> "$R/writes"',
  '  printf "\\036" >> "$R/writes"',
  '}',
  'is_changed() {',
  '  [ -f "$R/scanned" ] || return 1',
  '  if [ "$WFE_CHANGE" = "second-create" ]; then [ -f "$R/created" ] || return 1; fi',
  '  return 0',
  '}',
  'case "${1:-} ${2:-}" in',
  '  "issue list")',
  '    case " $* " in',
  '      *"wayfinder:map"*) emit maps.json ;;',
  '      *) : > "$R/scanned"; emit list_tickets.json ;;',
  '    esac ;;',
  '  "api --paginate")',
  '    case "${3:-}" in',
  '      */1/sub_issues) emit sub1.json ;;',
  '      *"/issues?"*|*/dependencies/blocked_by) printf "[]\\n" ;;',
  '      */2/sub_issues) emit sub2.json ;;',
  '      */3/sub_issues) emit sub3.json ;;',
  '      */2/comments) if is_changed; then emit c2_1.json; else emit c2_0.json; fi ;;',
  '      */3/comments) emit c3.json ;;',
  '      *) exit 71 ;;',
  '    esac ;;',
  '  "issue view")',
  '    case "${3:-}" in',
  '      2) if is_changed; then emit s2_1.json; else emit s2_0.json; fi ;;',
  '      3) emit s3.json ;;',
  '      *) emit ticket.json ;;',
  '    esac ;;',
  '  "issue create")',
  '    rec "$@"',
  '    if [ -f "$R/created" ]; then n=102; else n=101; : > "$R/created"; fi',
  '    printf "https://github.com/fixture/repo/issues/%s\\n" "$n" ;;',
  '  "issue edit")',
  '    rec "$@" ;;',
  '  api\\ *)',
  '    case " $* " in',
  '      *"--method POST"*) rec "$@"; printf "{}\\n" ;;',
  '      *)',
  '        case "${2:-}" in',
  '          *issues/101) printf "101\\n" ;;',
  '          *issues/102) printf "102\\n" ;;',
  '          *) printf "Unexpected fake gh: %s\\n" "$*" >&2; exit 71 ;;',
  '        esac ;;',
  '    esac ;;',
  '  *)',
  '    printf "Unexpected fake gh: %s\\n" "$*" >&2; exit 71 ;;',
  'esac',
  '',
].join("\n");

async function run(path: "split" | "queue", change: "body" | "block" | "closed" | "valid" | "second-create", nested = false) {
  const root = mkdtempSync(join(tmpdir(), "wfe-recheck-"));
  try {
    mkdirSync(join(root, "scripts")); mkdirSync(join(root, ".sandcastle"));
    const drain = join(root, "drain"), state = join(root, "exec");
    mkdirSync(drain); mkdirSync(state);
    writeFileSync(join(drain, "state.json"), JSON.stringify({ v: 1, mode: "open", generation: 1 }));
    for (const [file, rawText] of RUNTIME_FILES) {
      let text = rawText;
      if (file.endsWith("drain-control.mts")) text = text.replace('"/Volumes/AgentStorage/newchanlun-legacy-drain"', JSON.stringify(drain));
      if (file.endsWith("deepagents-cutover.mts")) text = text.replace('"/Volumes/AgentStorage/deepagents-exec"', JSON.stringify(state));
      writeFileSync(join(root, file), text);
    }
    const body = path === "split" ? '<!-- wayfinder-split -->\n```json\n' + JSON.stringify({ tickets: [
      { id: "S1", title: "first", summary: "reviewed A", depends_on: [], rulings: [8] },
      { id: "S2", title: "second", summary: "reviewed A", depends_on: ["S1"], rulings: [8] },
    ] }) + '\n```'
      // map 直挂票只放行 map SPEC 拆票计划里的票；嵌套路径的票在 SPEC 子树里，由祖先链 PASS 授权。
      : nested ? "reviewed A" : '<!-- wayfinder-split -->\n```json\n' + JSON.stringify({ tickets: [
        { id: "S1", title: "existing", summary: "reviewed A", depends_on: [] }] }) + '\n```';
    const ticketBody = `<!-- wayfinder-ticket:2:S1 -->\n<!-- wayfinder-published:2:${specBodyDigest(body)}:S1 -->\n`;
    const ruling = (spec: number, verdict: "PASS" | "BLOCK") => ({ user: { login: "fixture" },
      body: specRulingBody({ specNumber: spec, verdict, author: "draft", reviewer: "review", digest: specBodyDigest(body), evidence: "/fixture/review.json" }),
      created_at: verdict === "PASS" ? "2026-11-07T01:00:00Z" : "2026-11-07T02:00:00Z" });
    const pass = ruling(2, "PASS"), block = ruling(2, "BLOCK"), innerPass = ruling(3, "PASS");
    const ticket = { number: 99, title: "[impl] S1 existing", body: nested ? "" : ticketBody, state: "OPEN", labels: [{ name: "ready-for-agent" }], assignees: [] };
    const spec = (n: number) => ({ number: n, title: "SPEC: fixture", state: "OPEN", body, sub_issues_summary: { total: nested ? 1 : 0, completed: 0 } });
    const payloads: Record<string, unknown> = {
      "maps.json": [{ number: 1, title: "map", body: "", state: "OPEN", labels: [] }],
      "list_tickets.json": path === "queue" ? [ticket] : [],
      "sub1.json": nested ? [spec(2)] : [spec(2), ...(path === "queue" ? [ticket] : [])],
      "sub2.json": [spec(3)],
      "sub3.json": [ticket],
      "c2_0.json": [pass],
      "c2_1.json": [pass, ...(change === "block" ? [block] : [])],
      "c3.json": [innerPass],
      "s2_0.json": spec(2),
      "s2_1.json": {
        ...spec(2),
        state: change === "closed" ? "CLOSED" : "OPEN",
        body: change === "body" || change === "second-create" ? body.replaceAll("reviewed A", "unreviewed B") : body,
      },
      "s3.json": spec(3),
      "ticket.json": ticket,
    };
    for (const [name, value] of Object.entries(payloads)) writeFileSync(join(root, name), JSON.stringify(value) + "\n");
    writeFileSync(join(root, "writes"), "");
    writeFileSync(join(root, "gh"), FAKE_GH, { mode: 0o755 });
    const result = await new Promise<{ status: number | null; stdout: string; stderr: string }>((resolve, reject) => {
      const child = spawn(process.execPath, ["--experimental-strip-types", "scripts/wayfinder_engine.mts", "--live", "--once"], {
        cwd: root,
        env: { ...process.env, PATH: `${root}:${process.env.PATH}`, WFE_FIXTURE: root, WFE_CHANGE: change,
          GH_REPO: "fixture/repo", WAYFINDER_ORCHESTRATOR: "fixture", WAYFINDER_GH_MAX_ATTEMPTS: "1" },
        stdio: ["ignore", "pipe", "pipe"],
      });
      let stdout = "", stderr = "";
      const timer = setTimeout(() => { child.kill("SIGKILL"); }, 20_000);
      child.stdout.on("data", d => { stdout += String(d); });
      child.stderr.on("data", d => { stderr += String(d); });
      child.once("error", err => { clearTimeout(timer); reject(err); });
      child.once("close", status => { clearTimeout(timer); resolve({ status, stdout, stderr }); });
    });
    assert.equal(result.status, 0, result.stderr);
    assert.match(result.stdout, /一轮结束/);
    assert.match(result.stdout, path === "split" ? /spec 已裁定 PASS/ : /待释放 1/);
    assert.doesNotMatch(result.stderr, /Unexpected fake gh|执行失败|释放失败|拉取 tracker 状态失败/);
    const rawWrites = readFileSync(join(root, "writes"), "utf8");
    const writes = rawWrites.split("\x1e").filter(Boolean).map(line => line.split("\x1f").slice(0, -1));
    return { writes, out: result.stdout + result.stderr };
  } finally { rmSync(root, { recursive: true, force: true }); }
}

describe("action-recheck", { concurrency: 4 }, () => {
  for (const path of ["split", "queue"] as const) {
    for (const change of ["body", "block", "closed"] as const) test(`${path}：扫描 PASS 后 ${change}，副作用前重新裁定并拒绝`, async () => {
      const result = await run(path, change);
      assert.deepEqual(result.writes, [], result.out);
    });
    test(`${path}：当前合法 PASS 仍可执行`, async () => {
      const result = await run(path, "valid");
      const actions = result.writes.filter(a => a[0] === "issue" && (path !== "split" || a[1] === "create"));
      assert.equal(actions.length, path === "split" ? 2 : 1, result.out);
      assert.equal(actions[0]![1], path === "split" ? "create" : "edit");
    });
  }
  test("嵌套 SPEC：内层 PASS 不能覆盖扫描后外层 BLOCK", async () => {
    assert.deepEqual((await run("queue", "block", true)).writes, []);
  });
  test("拆票中途正文变更：不继续按旧计划建第二票", async () => {
    const result = await run("split", "second-create");
    assert.equal(result.writes.filter(a => a[0] === "issue" && a[1] === "create").length, 1, result.out);
  });

  test("嵌套 SPEC：外层与内层当前均 PASS 才挂队列", async () => {
    assert.equal((await run("queue", "valid", true)).writes.filter(a => a[1] === "edit").length, 1);
  });
});
