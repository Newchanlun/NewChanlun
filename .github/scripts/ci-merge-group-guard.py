#!/usr/bin/env python3
"""#1926 合并组守卫：合并队列条目落到 main 的，必须正是 PR head 上已审、已验的那一份改动。

ci.yml 的 changes 作业只在 merge_group 事件上运行本脚本，并且取合并组父提交（main 或前序条目）里的版本：
改守卫的 PR 不由自己的版本判自己。输入只读 GitHub 事件负载（GITHUB_EVENT_PATH）与 GITHUB_REPOSITORY，
不经命令行参数，所以改调用方式的 PR 也不会让旧版守卫读错输入。判红即 changes 失败、ci-ok 失败，条目被移出队列。
调用本脚本的 ci.yml 仍由合并组提交自己的版本执行；改它的 PR 由 shipping 的严格路径规则约束（入队时已追平且队列为空）。

记号：HEAD 是合并组提交，P = HEAD^1 是它所叠的父提交，H 是 PR 当前 head，M = merge-base(P, H)。

  前提：ruleset 的合并队列为 SQUASH、ALLGREEN、每次合入 1 条；HEAD 只有一个父提交且等于 merge_group.base_sha；
        PR 打开、未合入、目标为 main、来自本仓（fork 分支入队后仍可被推送，同仓分支被服务端锁住）。
  规则 0 独审结论：只看在本仓有 write 或 admin 权限的账号发的评论（凡发了绑定 H 的结论行的账号都用仓库权限接口核实）。
        其中绑定 H 的最后一条机器可读结论行（VERDICT）须为 PASS 或 PASS+NOTES，base_sha 等于 M，patch_id 等于在默认
        diff 配置下重算的 `git diff --full-index M H | git patch-id --stable`（--full-index 让二进制补丁的结果与对象库无关）。
        共用账号时它证明的是「有写权限的账号发布了绑定这一版本的结论」，非作者身份仍由 shipping 的流程担保。
  规则 1 改动恒等：`git diff --raw -z --no-renames --no-abbrev P HEAD` 与同参数的 `M H` 逐字节相等。
        即本条目改的路径、每条路径两端的模式与对象 ID，都与已审改动相同：main 与前序条目没碰过 PR 的路径，
        合并组里也没有 PR 以外的改动。这是 shipping 方向 A/B/C 第 2 项的同一谓词。
  规则 2 形式化输入：改动触及主线形式化（MAIN_RE）时，MAIN_PATHS 在 HEAD 与 H 上的模式与对象 ID 相同；
        未触及受信面时 H 上须有 formal-math.yml 的 pull_request_target 运行产出的 formal-math-pr success
        （只认绑定本 PR 号与源分支的运行：precheck 按源分支名定角色，同一 SHA 换个分支判定可能不同），
        触及受信面（TRUSTED_RE，formal-math-pr 按设计判红）时须有受保护环境里绑定本 PR 与 H 的
        formal-math-trusted-release 成功作业（其 Validate 步骤成功，且按运行尝试与步骤编号取出的该步日志里，
        runner 展开的 env 中 PR_NUMBER、WANT_SHA 与之相符）。
        触及研究库（LAB_RE）时，LAB_PATHS 相同，H 上有 formal-lab.yml 的 pull_request 运行（同样绑定本 PR）产出的
        formal-lab success，且台账里本条目新引入的 base_commit 都是 HEAD 的祖先
        （formal-lab 的入库检查要求这一点，PR 上验的是合并提交，squash 落地后不一定成立）。
  规则 3 严格路径：改动命中人工确认路径（与 .agents/playbooks/shipping.md 两张清单一致）或 .github 下的
        workflows、actions、scripts 时，HEAD 的树必须等于 H 的树，即与 strict 下的落地结果相同。两人同时入队等竞态
        也由这一条挡住。改工作流的 PR 能改写调用本脚本的 ci.yml，所以 shipping 规定队列只在工作流之外的独立落地门
        就绪后启用；本脚本是那道门之外的第二层，也是它可复用的判定代码。

输入不合形、查询出错、超时（瞬时错误先重试）一律判红：只影响条目能否合入，不会放行。
标准输出逐行打印判定依据，末行为 `guard=pass` 或 `guard=fail`；退出码 0 为通过，1 为判红。
"""

import http.client
import io
import json
import os
import re
import subprocess
import sys
import time
import urllib.parse
import zipfile
from contextlib import closing

SHA = re.compile(r"[0-9a-f]{40}")
REPO = re.compile(r"[\w.-]+/[\w.-]+", re.ASCII)
BASE_REF = re.compile(r"(refs/heads/)?main")
HEAD_REF = re.compile(r"(?:refs/heads/)?gh-readonly-queue/main/pr-([1-9][0-9]{0,9})-([0-9a-f]{40})")
VERDICT = re.compile(
    r"`?verdict: (PASS\+NOTES|PASS|BLOCK) head_sha=([0-9a-f]{40}) base_sha=([0-9a-f]{40})"
    r" base_branch=main patch_id=([0-9a-f]{40})`?"
)
WRITE_PERMISSIONS = {"admin", "write"}
# patch_id 按默认 git 配置算：引号转义中文路径、带 a/ b/ 前缀、检测改名、myers 算法、3 行上下文。
DEFAULT_DIFF = ("-c", "core.quotePath=true", "-c", "diff.noprefix=false", "-c", "diff.mnemonicPrefix=false",
                "-c", "diff.renames=true", "-c", "diff.algorithm=default", "-c", "diff.relative=false",
                "-c", "diff.context=3", "-c", "diff.interHunkContext=0")
ACTIONS_APP = 15368
# DOTALL：git 文件名可以含换行，「目录下的任意路径」必须连换行一起匹配，否则改动能绕过分类。
CI = re.IGNORECASE | re.ASCII | re.DOTALL
MAIN_RE = re.compile(r"formal_math(/.*)?|scripts/fm_env\.sh|\.github/workflows/formal-math\.yml", CI)
LAB_RE = re.compile(r"formal_lab(/.*)?|\.github/workflows/formal-lab\.yml", CI)
# precheck.py 的 TRUSTED_FILES 与门目录：formal-math-pr 对它们按设计判红，放行另走受保护环境。
TRUSTED_RE = re.compile(
    r"formal_math/(lakefile\.toml|lake-manifest\.json|lean-toolchain|ChanTest/Probe\.lean|\.gitignore|verification(/.*)?)"
    r"|scripts/fm_env\.sh|\.github/workflows/formal-math\.yml",
    CI,
)
MAIN_PATHS = ("formal_math", "scripts/fm_env.sh", ".github/workflows/formal-math.yml")
LAB_PATHS = ("formal_lab", *MAIN_PATHS[:2], ".github/workflows/formal-lab.yml", ".gitattributes")
LEDGER = "formal_lab/ledger.jsonl"
FORMAL_MATH_WORKFLOW = ".github/workflows/formal-math.yml"
TRUSTED_JOB = "formal-math-trusted-release"
TRUSTED_STEP = "Validate pinned PR and fetch head object only"
TRUSTED_RUNS_SCANNED = 30
GATE_RE = re.compile(r"\.github/(workflows|actions|scripts)/.*", CI)
LIVE_TRADING_PATTERNS = (
    r"^rust/src/bin/(x_|e_|b_|production_)[^/]*session[^/]*\.rs$",
    r"^rust/src/(economic_session|trading|funding_record)/",
    r"^rust/src/funding_record\.rs$",
    r"^trading_system/(live|execution)/",
    r"^trading_system/config/broker_config\.py$",
    r"^src/newchan/trading/",
    r"^tws_margin_check\.py$",
    r"^analysis/buy_28316_warrant\.py$",
)
SECRET_PATTERNS = (
    r"\.(pem|key|p12|pfx|p8)$",
    r"(^|/)\.env(\.[^/]*)?$",
    r"(^|/)\.(envrc|netrc|npmrc|pypirc)$",
    r"(^|/)id_(rsa|ed25519|ecdsa|dsa)$",
    r"(^|/)(secrets?|credentials?)\.(json|ya?ml|toml|ini)$",
)
HUMAN = [re.compile(p) for p in LIVE_TRADING_PATTERNS] + [re.compile(p, re.IGNORECASE) for p in SECRET_PATTERNS]
PR_HEAD_REF = "refs/merge-group-guard/pr-head"
GIT_TIMEOUT = 120
MAX_COMMENT_PAGES = 10
RETRY_DELAYS = (2, 5)


class Red(Exception):
    pass


class Transient(Exception):
    pass


class NotFound(Red):
    pass


def retried(action, *args):
    for delay in (*RETRY_DELAYS, None):
        try:
            return action(*args)
        except Transient:
            if delay is None:
                raise
            time.sleep(delay)


def sha(value, what):
    if not isinstance(value, str) or not SHA.fullmatch(value):
        raise Red(f"{what} 不是 40 位提交 SHA")
    return value


def git(*args, check=True, stdin=None):
    env = {**os.environ, "GIT_TERMINAL_PROMPT": "0", "GIT_LITERAL_PATHSPECS": "1"}
    result = subprocess.run(["git", "-c", "core.quotePath=false", *args], input=stdin,
                            capture_output=True, timeout=GIT_TIMEOUT, env=env, check=False)
    if check and result.returncode != 0:
        tail = result.stderr.decode("utf-8", "replace").strip().splitlines()[-1:] or [""]
        raise Red(f"git {args[0]} 失败（退出码 {result.returncode}）：{tail[0]}")
    return result


def fetch(spec):
    result = git("fetch", "--no-tags", "--no-recurse-submodules", "--depth=1", "--filter=blob:none",
                 "origin", spec, check=False)
    if result.returncode != 0:
        raise Transient(f"git fetch {spec} 失败（退出码 {result.returncode}）")


def rev(expr):
    """提交或对象 ID；不存在时返回 None。"""
    result = git("rev-parse", "--verify", "--quiet", expr, check=False)
    if result.returncode == 0:
        return result.stdout.decode().strip()
    if result.returncode == 1:
        return None
    raise Red(f"git rev-parse {expr} 失败（退出码 {result.returncode}）")


def entry(commit, path):
    """路径在提交里的「模式 类型 对象 ID」；不存在时为空。"""
    return git("ls-tree", "--full-tree", commit, "--", path).stdout


def raw_diff(a, b):
    return git("diff", "--raw", "-z", "--no-renames", "--no-abbrev", "--no-ext-diff", a, b).stdout


def raw_paths(raw):
    """--raw -z 的输出交替为「:模式 模式 对象 对象 状态」与路径。"""
    fields = raw.split(b"\0")
    return sorted(f.decode("utf-8", "surrogateescape") for f in fields[1::2] if f)


def patch_id(base, head):
    diff = git(*DEFAULT_DIFF, "diff", "--full-index", "--no-ext-diff", "--no-color", base, head).stdout
    out = git("patch-id", "--stable", stdin=diff).stdout.split()
    if not out:
        raise Red("已审改动为空，算不出 patch_id")
    return out[0].decode()


def ledger_bases(commit):
    if not entry(commit, LEDGER):
        return set()
    bases = set()
    for line in git("show", f"{commit}:{LEDGER}").stdout.decode("utf-8").splitlines():
        if line.strip():
            value = json.loads(line).get("base_commit")
            if value is not None:
                bases.add(sha(value, f"{LEDGER} 的 base_commit"))
    return bases


def check_ruleset(api):
    rules = api("rules/branches/main")
    queues = [r.get("parameters") or {} for r in rules if isinstance(r, dict) and r.get("type") == "merge_queue"]
    if len(queues) != 1:
        raise Red(f"main 上生效的合并队列规则有 {len(queues)} 条，应恰为 1 条")
    params = queues[0]
    if (params.get("grouping_strategy"), params.get("merge_method"), params.get("max_entries_to_merge")) != ("ALLGREEN", "SQUASH", 1):
        raise Red("合并队列须为 SQUASH、ALLGREEN、每次合入 1 条：守卫、changes 分类与 push 侧逐提交覆盖都依赖它")


def check_passed(api, head, name, event, path, number, branch):
    """PR head 上名为 name 的检查：都须来自 path 的 event 运行；其中绑定本 PR 号与源分支的最新一次须为 success。"""
    query = urllib.parse.urlencode({"check_name": name, "filter": "latest", "per_page": 100})
    listing = api(f"commits/{head}/check-runs?{query}")
    runs = listing["check_runs"]
    if listing["total_count"] != len(runs):
        raise Red(f"PR head 上的 {name} 检查有 {listing['total_count']} 项，只读到 {len(runs)} 项，不据此判定")
    bound = []
    for check in runs:
        if check["app"]["id"] != ACTIONS_APP:
            raise Red(f"PR head 上的 {name} 检查不是 GitHub Actions（App {ACTIONS_APP}）产出的")
        suite = check["check_suite"]["id"]
        found = api(f"actions/runs?check_suite_id={int(suite)}&per_page=2")["workflow_runs"]
        if len(found) != 1 or found[0]["event"] != event or found[0]["path"] != path:
            raise Red(f"PR head 上的 {name} 检查不全来自 {path} 的 {event} 运行")
        if found[0]["head_branch"] == branch and number in [pr["number"] for pr in found[0]["pull_requests"]]:
            bound.append(check)
    if not bound:
        raise Red(f"PR head 上没有绑定 PR #{number} 与源分支 {branch} 的 {name} 检查")
    latest = max(bound, key=lambda c: c["started_at"])
    if (latest["status"], latest["conclusion"]) != ("completed", "success"):
        raise Red(f"PR head 上绑定本 PR 的最新 {name} 检查不是 success")


def step_envs(text):
    """日志里每个 runner 头（「##[group]Run」到「##[endgroup]」）展开的 env，按出现顺序。
    只读头内的 env 段；头外的正文不算。同一个头里出现两段 env 或重复的键，该头记为 None。"""
    envs, current, state = [], None, "outside"
    for raw in text.splitlines():
        line = raw.split(" ", 1)[1] if " " in raw else ""
        if line.startswith("##[group]Run "):
            current, state = {}, "header"
            envs.append(current)
        elif state == "outside":
            continue
        elif line == "##[endgroup]":
            state = "outside"
        elif line == "env:":
            if state != "header":
                envs[-1] = None
            state = "env" if envs[-1] is not None else "broken"
        elif state == "env" and re.fullmatch(r"  [A-Z_][A-Z0-9_]*: .*", line):
            key, value = line.strip().split(": ", 1)
            if key in current:
                envs[-1], state = None, "broken"
            else:
                current[key] = value.strip()
        elif state == "env":
            state = "after-env"
    return envs


def trusted_release(api, logs, repo_id, number, head):
    """受保护环境 formal-math-trusted-change 里绑定本 PR 与 head 的放行作业。输入不在运行元数据里，
    取自该作业「Validate pinned PR」步骤自己的日志（运行尝试的日志包按「作业名/步骤编号_步骤名.txt」分文件）
    里 runner 展开的 env；该步本身校验 PR 号与 head，步骤与作业都成功即绑定成立。"""
    query = urllib.parse.urlencode({"event": "workflow_dispatch", "branch": "main", "status": "success",
                                    "per_page": TRUSTED_RUNS_SCANNED})
    for run in api(f"actions/workflows/formal-math.yml/runs?{query}")["workflow_runs"]:
        if run["path"] != FORMAL_MATH_WORKFLOW or run["head_repository"]["id"] != repo_id:
            continue
        jobs = api(f"actions/runs/{int(run['id'])}/jobs?filter=latest&per_page=100")["jobs"]
        for job in jobs:
            if job["name"] != TRUSTED_JOB or job["conclusion"] != "success":
                continue
            steps = [step for step in job["steps"] if step["name"] == TRUSTED_STEP and step["conclusion"] == "success"]
            if len(steps) != 1:
                continue
            archive = zipfile.ZipFile(io.BytesIO(logs(int(run["id"]), int(job["run_attempt"]))))
            name = f"{job['name']}/{int(steps[0]['number'])}_{TRUSTED_STEP}.txt"
            if name not in archive.namelist():
                continue
            envs = step_envs(archive.read(name).decode("utf-8-sig"))
            if len(envs) == 1 and envs[0] and envs[0].get("PR_NUMBER") == str(number) and envs[0].get("WANT_SHA") == head:
                return int(run["id"])
    raise Red(f"改动触及形式化受信面：最近 {TRUSTED_RUNS_SCANNED} 次成功的 formal-math 手动运行里，"
              f"没有绑定 PR #{number} 与 head {head} 的 {TRUSTED_JOB} 成功作业")


def can_write(api, login, cache):
    if login not in cache:
        try:
            permission = api(f"collaborators/{urllib.parse.quote(login, safe='')}/permission")["permission"]
        except NotFound:
            permission = "none"
        cache[login] = permission in WRITE_PERMISSIONS
    return cache[login]


def verdict_lines(api, number, head):
    """按评论顺序列出绑定 head 的结论行：（结论, base_sha, patch_id），只取在本仓有 write 或 admin 权限的账号。"""
    lines, writers = [], {}
    for page in range(1, MAX_COMMENT_PAGES + 1):
        comments = api(f"issues/{number}/comments?per_page=100&page={page}")
        for comment in comments:
            matches = [VERDICT.fullmatch(line.strip()) for line in (comment["body"] or "").splitlines()]
            matches = [m for m in matches if m and m.group(2) == head]
            if not matches:
                continue
            if can_write(api, comment["user"]["login"], writers):
                lines.extend((m.group(1), m.group(3), m.group(4)) for m in matches)
        if len(comments) < 100:
            return lines
    raise Red(f"PR 评论超过 {MAX_COMMENT_PAGES * 100} 条，未读全")


def decide(api, logs, repo, event):
    """返回判定依据的行列表；判红时抛 Red。"""
    if not REPO.fullmatch(repo):
        raise Red("仓库名不合形")
    group = event["merge_group"]
    if not BASE_REF.fullmatch(group["base_ref"]):
        raise Red(f"合并组目标不是 main：{group['base_ref']!r}")
    match = HEAD_REF.fullmatch(group["head_ref"])
    if not match:
        raise Red(f"合并组分支名不合形：{group['head_ref']!r}")
    number, named_parent = int(match.group(1)), match.group(2)
    head, parent = rev("HEAD"), rev("HEAD^1")
    if head != sha(group["head_sha"], "merge_group.head_sha"):
        raise Red(f"检出的 HEAD {head} 不是合并组提交 {group['head_sha']}")
    if parent is None or parent != sha(group["base_sha"], "merge_group.base_sha") or parent != named_parent:
        raise Red("合并组提交的父提交与 merge_group.base_sha、分支名不一致")
    if rev("HEAD^2") is not None:
        raise Red("合并组提交有第二父：队列不是 SQUASH")
    check_ruleset(api)

    pull = api(f"pulls/{number}")
    if pull["state"] != "open" or pull["merged"] is not False:
        raise Red(f"PR #{number} 不处于打开且未合入的状态")
    if pull["base"]["ref"] != "main":
        raise Red(f"PR #{number} 的目标分支不是 main")
    repo_id = pull["base"]["repo"]["id"]
    if pull["head"]["repo"] is None or pull["head"]["repo"]["id"] != repo_id:
        raise Red(f"PR #{number} 来自 fork：入队后仍可被推送，不经队列合入")
    pr_head = sha(pull["head"]["sha"], f"PR #{number} head")
    branch = pull["head"]["ref"]
    retried(fetch, f"+refs/pull/{number}/head:{PR_HEAD_REF}")
    if rev(PR_HEAD_REF) != pr_head:
        raise Red(f"refs/pull/{number}/head 与 API 给出的 head {pr_head} 不一致（PR 正在被推送）")
    merge_base = sha(api(f"compare/{parent}...{pr_head}")["merge_base_commit"]["sha"], "merge-base")
    retried(fetch, merge_base)
    lines = [f"PR #{number}：head {pr_head}，merge-base {merge_base}；合并组 {head}，父提交 {parent}"]

    bound = verdict_lines(api, number, pr_head)
    if not bound:
        raise Red(f"有写权限者的评论里没有绑定 head {pr_head} 的结论行"
                  "（verdict: … head_sha=… base_sha=… base_branch=main patch_id=…）")
    verdict, verdict_base, verdict_patch = bound[-1]
    if verdict == "BLOCK":
        raise Red(f"绑定 head {pr_head} 的最后一条结论是 BLOCK")
    if verdict_base != merge_base:
        raise Red(f"结论行的 base_sha {verdict_base} 不是 PR head 与 main 的 merge-base {merge_base}")
    actual_patch = patch_id(merge_base, pr_head)
    if verdict_patch != actual_patch:
        raise Red(f"结论行的 patch_id {verdict_patch} 不是已审改动重算的 {actual_patch}")
    lines.append(f"规则 0 通过：{verdict}，patch_id {actual_patch}")

    landed = raw_diff(parent, head)
    if landed != raw_diff(merge_base, pr_head):
        raise Red("合并组的改动与已审改动（merge-base..PR head）的 raw diff 不同："
                  "main 或前序条目碰过 PR 的路径，或合并组里有 PR 以外的改动；追平后在新 head 上重审")
    paths = raw_paths(landed)
    lines.append(f"规则 1 通过：{len(paths)} 条路径的改动与已审改动逐字节相同")

    for side, pattern, inputs in (("主线形式化", MAIN_RE, MAIN_PATHS), ("研究库", LAB_RE, LAB_PATHS)):
        if not any(pattern.fullmatch(p) for p in paths):
            continue
        for item in inputs:
            if entry(head, item) != entry(pr_head, item):
                raise Red(f"改动触及{side}，但 {item} 在合并组提交上与 PR head 不同（模式或对象）；追平 main 后在新 head 上重验")
        if side == "研究库":
            check_passed(api, pr_head, "formal-lab", "pull_request", ".github/workflows/formal-lab.yml", number, branch)
            for base in sorted(ledger_bases(head) - ledger_bases(parent)):
                status = api(f"compare/{base}...{head}")["status"]
                if status not in ("ahead", "identical"):
                    raise Red(f"{LEDGER} 新引入的 base_commit {base} 不是合并组提交的祖先（{status}）："
                              "入库检查会报 LEDGER_COMPUTED；研究库与主线形式化分开提交")
            lines.append(f"规则 2（{side}）通过：输入与 PR head 相同，formal-lab 在 PR head 上为 success，台账基线可达")
        elif any(TRUSTED_RE.fullmatch(p) for p in paths):
            run_id = trusted_release(api, logs, repo_id, number, pr_head)
            lines.append(f"规则 2（{side}）通过：输入与 PR head 相同；改动触及受信面，放行作业见运行 {run_id}")
        else:
            check_passed(api, pr_head, "formal-math-pr", "pull_request_target", FORMAL_MATH_WORKFLOW, number, branch)
            lines.append(f"规则 2（{side}）通过：输入与 PR head 相同，formal-math-pr 在 PR head 上为 success")

    strict = sorted(p for p in paths if GATE_RE.fullmatch(p) or any(h.search(p) for h in HUMAN))
    if strict:
        if rev(f"{head}^{{tree}}") != rev(f"{pr_head}^{{tree}}"):
            raise Red(f"改动命中严格路径（如 {strict[0]}），合并组的树须等于 PR head 的树：PR 须已追平 main 且队列中没有前序条目")
        lines.append(f"规则 3 通过：命中 {len(strict)} 条严格路径，合并组的树等于 PR head 的树")
    return lines


def request(host, path, headers):
    try:
        with closing(http.client.HTTPSConnection(host, timeout=30)) as connection:
            connection.request("GET", path, headers=headers)
            with connection.getresponse() as response:
                return response.status, response.getheader("Location"), response.read()
    except (OSError, http.client.HTTPException) as error:
        raise Transient(f"{host}{path.split('?')[0]}：{type(error).__name__}") from error


def github(repo, token):
    headers = {
        "Accept": "application/vnd.github+json",
        "Authorization": f"Bearer {token}",
        "User-Agent": "NewChanlun-ci-merge-group-guard",
        "X-GitHub-Api-Version": "2022-11-28",
    }

    def call(path):
        status, _, body = request("api.github.com", f"/repos/{repo}/{path}", headers)
        if status >= 500 or status == 429:
            raise Transient(f"GitHub API {path} 返回 HTTP {status}")
        if status == 404:
            raise NotFound(f"GitHub API {path} 返回 HTTP 404")
        if status != 200:
            raise Red(f"GitHub API {path} 返回 HTTP {status}")
        return json.loads(body)

    def run_logs(run_id, attempt):
        """运行尝试的日志包（zip）。"""
        path = f"/repos/{repo}/actions/runs/{run_id}/attempts/{attempt}/logs"
        status, location, _ = request("api.github.com", path, headers)
        if status >= 500 or status == 429:
            raise Transient(f"运行 {run_id} 的日志返回 HTTP {status}")
        target = urllib.parse.urlsplit(location or "")
        if status != 302 or target.scheme != "https" or not target.hostname:
            raise Red(f"运行 {run_id} 的日志没有给出可下载的地址（HTTP {status}）")
        # 下载地址是带签名的存储链接，不再附带令牌。
        status, _, body = request(target.hostname, urllib.parse.urlunsplit(("", "", target.path, target.query, "")),
                                  {"User-Agent": headers["User-Agent"]})
        if status != 200:
            raise Transient(f"运行 {run_id} 的日志下载返回 HTTP {status}")
        return body

    return (lambda path: retried(call, path)), (lambda run_id, attempt: retried(run_logs, run_id, attempt))


def main():
    try:
        token = os.environ.get("GH_TOKEN")
        repo = os.environ.get("GITHUB_REPOSITORY", "")
        if not token or not os.environ.get("GITHUB_EVENT_PATH"):
            raise Red("缺少 GH_TOKEN 或 GITHUB_EVENT_PATH")
        with open(os.environ["GITHUB_EVENT_PATH"], encoding="utf-8") as handle:
            event = json.load(handle)
        api, logs = github(repo, token)
        lines = decide(api, logs, repo, event)
    except (Red, Transient) as error:
        print(f"判红：{error}")
        print("guard=fail")
        return 1
    except (OSError, subprocess.SubprocessError, zipfile.BadZipFile, AttributeError, KeyError, TypeError, ValueError) as error:
        print(f"判红：守卫执行出错（{type(error).__name__}: {error}）")
        print("guard=fail")
        return 1
    print("\n".join(lines))
    print("guard=pass")
    return 0


if __name__ == "__main__":
    sys.exit(main())
