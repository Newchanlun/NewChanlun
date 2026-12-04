#!/usr/bin/env python3
"""#1875 同 PR 内复用 Rust 作业结果。

PR run 的 Rust 输入（检出树去掉跳过集里的路径）与本 PR 分支上一次全绿 run 完全相同时，本次不再跑 Rust 作业。
典型场景：main 只合入了 .sandcastle 改动，列车把 main 追平进 PR。

凭据是那次 run 里名为 `rust-green <指纹>` 且结论为 success 的作业（ci.yml 的 rust-green 作业）：
  - 作业名由 GitHub 服务端渲染，指纹取自 changes 作业的输出；changes 作业只执行 .github/scripts 下的本脚本，其他作业里的
    PR 代码写不了它的输出，也改不了作业名。artifact 不能当凭据：同一 run 里先于上传执行的 PR 代码（build.rs、conftest.py）
    拿得到运行时令牌，可以替将来的树预先上传（#2027 独审）。
  - rust-green 依赖全部 Rust 作业，任一失败或被跳过它就不会成功。
所以要证明的只剩：那次 run 用的 workflow（含 changes 作业和本脚本）与本次相同。那次 run 检出的是 merge(head, 当时的目标分支)，
GitHub 不给出这个 merge 提交，run 对象的 pull_requests 字段又是查询时现算的；只用 GitHub 记录的历史证明：
  1. 本分支作为 head 的全部 PR（含已关闭）目标分支都是本仓库 main，且都没改过目标分支（没有 base_ref_changed、
     automatic_base_change_succeeded / failed 任一事件；后两者是栈式 PR 的目标分支被合入删除后 GitHub 自动改指）；
  2. 那次 run 的 head 的 .github（去掉跳过集）与本次检出的相同；
  3. 从那个 head 与本次 base 的分叉点到本次 base，base 一侧没有改动 .github 下跳过集以外的文件（compare 的净改动）；
  4. 只认比本次早创建的 run，所以它当时的 base 不晚于本次 base；且只认 7 天内的 run（stable 工具链不在指纹里）。
当时的 base 要么是 head 的祖先，要么落在第 3 条的区间里，所以那次 merge 提交的 .github 就是本次的。只认本仓库分支上的 run。
任何一条查不全（分页上限、截断）都当作不满足；任何查询出错都按全跑处理（rust=true）。
已知局限：第 3 条只看净改动。main 在区间内先改 .github 再改回去时，那次 run 可能用的是中间那版 workflow；那一版同样是
main 上经独审合入的，不是攻击者可控的，最坏是那一次测得不如现在全。

接受的风险（#2027 第五轮独审）：第 1 条按分支「现在的名字」查 PR 历史。有本仓写权限的人可以先让 PR 指向一个改过 ci.yml 的
旁路分支、凭那份 workflow 渲染出 rust-green 作业，再借分支改名之类 API 不留可靠证据的操作，让这次 run 看起来属于一个只指向
main 的分支。前提是攻击者能在本仓推分支、开 PR，而本仓只有用户本人与受控代理有这个权限——同样的人今天已经能用旁路 base 的
PR run 让 push 去重认下一次「全绿」，本复用不比这条基线更宽（#2027 威胁模型独审）。对这样的攻击者，没有 GitHub 在合入后
仍保留的证据能把同一 head 上「指向 main 的 run」与「指向旁路 base 的 run」区分开（合入后 run 的 pull_requests 为空），
所以 push 去重也兜不住，后果与基线相同：一次 PR 与其合入后的 main 都可能没真跑 Rust，直到下一次改 Rust 输入的合入全跑。
push 去重只认 rust-green 作业 success 的 PR run，兜的是复用判定的**非恶意**误判：复用命中的 run 不算，合入后 main 照常全跑。

总时限：整次判定最多 DEADLINE_SECONDS 秒（changes 作业上限 5 分钟）；超时与其他查询错误一样按全跑处理。

用法：ci-rust-reuse.py <仓库> <检出 commit> <PR 分支> <本次 run id> <跳过集正则>
标准输出逐行打印 key=value（rust、rust_key、reuse），调用方追加进 GITHUB_OUTPUT。指纹算不出时 rust_key 为空。
"""
from concurrent.futures import Future
import datetime
import gzip
import hashlib
import http.client
import json
import os
import queue
import re
import ssl
import subprocess
import sys
import threading
import time
import urllib.parse

GREEN_JOB = "rust-green "
BASE_CHANGE_EVENTS = {"base_ref_changed", "automatic_base_change_succeeded", "automatic_base_change_failed"}
DEADLINE_SECONDS = 120
MAX_CANDIDATES = 20
MAX_AGE = datetime.timedelta(days=7)  # stable 工具链不在指纹里：凭据只管 7 天
API_HOST = "api.github.com"
MAX_WORKERS = 6


class _DaemonPool:
    """固定数量的 daemon 工作线程池：限制最大线程数，且总时限到期后 main() 退出不会被阻塞请求拖住。"""

    def __init__(self, max_workers: int):
        self._max_workers = max(1, max_workers)
        self._queue: queue.SimpleQueue[tuple[Future, object, tuple] | None] = queue.SimpleQueue()
        self._cancelled = threading.Event()
        self._workers = 0
        self._lock = threading.Lock()

    def _run_worker(self) -> None:
        while True:
            item = self._queue.get()
            if item is None:
                return
            fut, fn, args = item
            try:
                if self._cancelled.is_set() or not fut.set_running_or_notify_cancel():
                    continue
                fut.set_result(fn(*args))  # type: ignore[operator]
            except BaseException as exc:  # noqa: BLE001
                if not fut.done():
                    fut.set_exception(exc)

    def submit(self, fn, *args) -> Future:
        fut: Future = Future()
        if self._cancelled.is_set():
            fut.set_exception(TimeoutError("reuse lookup cancelled"))
            return fut
        self._queue.put((fut, fn, args))
        with self._lock:
            if self._workers < self._max_workers:
                self._workers += 1
                threading.Thread(target=self._run_worker, daemon=True).start()
        return fut

    def cancel(self) -> None:
        self._cancelled.set()
        with self._lock:
            n = self._workers
        for _ in range(n):
            self._queue.put(None)


class _GitHubHTTPSClient:
    """线程局部复用的 GitHub REST HTTPS 客户端（Keep-Alive + gzip），避免每次查询冷起 gh 进程与重复 TLS 握手。"""

    def __init__(self, token: str, *, conn_factory=None):
        self._headers = {
            "Authorization": f"Bearer {token}",
            "Accept": "application/vnd.github+json",
            "Accept-Encoding": "gzip",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": "NewChanlun-ci-rust-reuse",
            "Connection": "keep-alive",
        }
        self._ssl_ctx = ssl.create_default_context()
        self._conn_factory = conn_factory or (
            lambda timeout: http.client.HTTPSConnection(API_HOST, timeout=timeout, context=self._ssl_ctx)
        )
        self._local = threading.local()

    def _conn(self, timeout: float) -> http.client.HTTPConnection:
        conn = getattr(self._local, "conn", None)
        if conn is None:
            conn = self._conn_factory(timeout)
            self._local.conn = conn
        elif conn.sock is not None:
            conn.sock.settimeout(timeout)
        else:
            conn.timeout = timeout
        return conn

    def _reset(self) -> None:
        conn = getattr(self._local, "conn", None)
        if conn is not None:
            try:
                conn.close()
            except Exception:  # noqa: BLE001
                pass
            self._local.conn = None

    def get_json(self, path: str, end: float, clock):
        req_path = path if path.startswith("/") else "/" + path
        for attempt in range(2):
            left = end - clock()
            if left <= 0:
                raise TimeoutError("reuse lookup deadline exceeded")
            conn = self._conn(min(60.0, left))
            try:
                conn.request("GET", req_path, headers=self._headers)
                left = end - clock()
                if left <= 0:
                    raise TimeoutError("reuse lookup deadline exceeded")
                if conn.sock is not None:
                    conn.sock.settimeout(min(60.0, left))
                resp = conn.getresponse()
                chunks: list[bytes] = []
                while True:
                    left = end - clock()
                    if left <= 0:
                        raise TimeoutError("reuse lookup deadline exceeded")
                    if conn.sock is not None:
                        conn.sock.settimeout(min(60.0, left))
                    chunk = resp.read1(65536)
                    if not chunk:
                        break
                    chunks.append(chunk)
                    if end - clock() <= 0:
                        raise TimeoutError("reuse lookup deadline exceeded")
                body = b"".join(chunks)
                encoding = (resp.getheader("Content-Encoding") or "").lower()
                status = resp.status
                reason = resp.reason
            except (http.client.RemoteDisconnected, http.client.BadStatusLine, BrokenPipeError, ConnectionResetError):
                self._reset()
                if attempt == 0 and end - clock() > 0:
                    continue
                raise
            except Exception:
                self._reset()
                raise
            if status != 200:
                if status >= 500 and attempt == 0 and end - clock() > 0:
                    self._reset()
                    continue
                raise RuntimeError(f"GitHub API HTTP {status} {reason} for {req_path}")
            if encoding == "gzip":
                body = gzip.decompress(body)
            return json.loads(body)
        raise RuntimeError(f"GitHub API retry exhausted for {req_path}")


def _remaining(api) -> float | None:
    rem = getattr(api, "_remaining", None)
    return None if rem is None else rem()


def _await_future(api, fut):
    left = _remaining(api)
    if left is None:
        return fut.result()
    if left <= 0:
        raise TimeoutError("reuse lookup deadline exceeded")
    return fut.result(timeout=left)


def deadline_api(seconds: float = DEADLINE_SECONDS, clock=time.monotonic, call=None):
    """GitHub API 调用，整体超过 seconds 秒即抛错（调用方按全跑处理）。clock / call 供测试注入。"""
    end = clock() + seconds
    has_proxy = bool(os.environ.get("HTTPS_PROXY") or os.environ.get("https_proxy"))
    token = (os.environ.get("GH_TOKEN") or os.environ.get("GITHUB_TOKEN") or "").strip() if (call is None and not has_proxy) else ""
    http_client = _GitHubHTTPSClient(token) if (call is None and token) else None

    def api(path: str):
        left = end - clock()
        if left <= 0:
            raise TimeoutError("reuse lookup deadline exceeded")
        if call is not None:
            return call(path)
        if http_client is not None:
            return http_client.get_json(path, end, clock)
        out = subprocess.run(["gh", "api", path], check=True, capture_output=True, text=True,
                             timeout=min(60, left)).stdout
        return json.loads(out)

    api._concurrent_ok = (call is None)
    api._remaining = lambda: end - clock()
    return api


def _concurrent_ok(api) -> bool:
    return bool(getattr(api, "_concurrent_ok", False))


def tree_entries(api, repo: str, sha: str, skip: re.Pattern) -> list:
    listing = api(f"repos/{repo}/git/trees/{sha}?recursive=1")
    if listing.get("truncated"):
        raise RuntimeError("tree listing truncated")
    fullmatch = skip.fullmatch
    entries = [[e["path"], e["mode"], e["type"], e["sha"]]
               for e in listing["tree"] if e["type"] != "tree" and not fullmatch(e["path"])]
    entries.sort()
    return entries


def digest(entries: list) -> str:
    # 每个条目单独 JSON 编码：路径里可以合法地含换行、制表符，拼接编码会有歧义（#2027 独审）。
    dumps = json.dumps
    return hashlib.sha256("\n".join(dumps(e, ensure_ascii=False) for e in entries).encode()).hexdigest()


def github_part(entries: list) -> str:
    return digest([e for e in entries if e[0].startswith(".github/")])


def base_of(api, repo: str, sha: str) -> str:
    parents = api(f"repos/{repo}/git/commits/{sha}")["parents"]
    if len(parents) != 2:
        raise RuntimeError(f"{sha} is not a PR merge commit")
    return parents[0]["sha"]


def pages(api, path: str, limit: int = 10) -> list:
    """逐页取完；超过 limit 页当作查不全，抛错（调用方按全跑处理）。"""
    out = []
    sep = "&" if "?" in path else "?"
    for page in range(1, limit + 1):
        items = api(f"{path}{sep}per_page=100&page={page}")
        out += items
        if len(items) < 100:
            return out
    raise RuntimeError(f"too many pages: {path}")


def branch_only_targets_main(api, repo: str, branch: str) -> bool:
    owner = repo.split("/")[0]
    prs = pages(api, f"repos/{repo}/pulls?head={owner}:{urllib.parse.quote(branch, safe='')}&state=all")
    if not prs:
        return False
    for pr in prs:
        if pr["base"]["ref"] != "main" or pr["base"]["repo"]["id"] != pr["head"]["repo"]["id"]:
            return False
    if _concurrent_ok(api) and len(prs) > 1:
        pool = _DaemonPool(max_workers=min(MAX_WORKERS, len(prs)))
        try:
            futs = [pool.submit(pages, api, f"repos/{repo}/issues/{pr['number']}/events") for pr in prs]
            for fut in futs:
                if any(e.get("event") in BASE_CHANGE_EVENTS for e in _await_future(api, fut)):
                    return False
        finally:
            pool.cancel()
        return True
    for pr in prs:
        if any(e.get("event") in BASE_CHANGE_EVENTS for e in pages(api, f"repos/{repo}/issues/{pr['number']}/events")):
            return False
    return True


def base_side_touches_github(api, repo: str, head: str, base: str, skip: re.Pattern) -> bool:
    cmp = api(f"repos/{repo}/compare/{head}...{base}?per_page=100")
    files = cmp.get("files")
    if files is None or len(files) >= 300 or cmp.get("total_commits", 0) > 250:
        return True  # 列表可能被截断：当作改过
    names = [n for f in files for n in (f["filename"], f.get("previous_filename")) if n]
    return any(n.startswith(".github/") and not skip.fullmatch(n) for n in names)


def green_job(api, repo: str, run_id: int, key: str) -> bool:
    got = api(f"repos/{repo}/actions/runs/{run_id}/jobs?filter=latest&per_page=100")
    if got.get("total_count", 0) > len(got["jobs"]):
        raise RuntimeError("jobs list truncated")
    return any(j["name"] == GREEN_JOB + key and j["conclusion"] == "success" for j in got["jobs"])


def created(run) -> datetime.datetime:
    return datetime.datetime.fromisoformat(run["created_at"].replace("Z", "+00:00"))


def _verify_candidate(api, repo: str, run: dict, ours_github: str, base: str, skip: re.Pattern) -> bool:
    if _concurrent_ok(api):
        pool = _DaemonPool(max_workers=2)
        try:
            f_tree = pool.submit(tree_entries, api, repo, run["head_sha"], skip)
            f_cmp = pool.submit(base_side_touches_github, api, repo, run["head_sha"], base, skip)
            return github_part(_await_future(api, f_tree)) == ours_github and not _await_future(api, f_cmp)
        finally:
            pool.cancel()
    return (github_part(tree_entries(api, repo, run["head_sha"], skip)) == ours_github
            and not base_side_touches_github(api, repo, run["head_sha"], base, skip))


def find_reuse(api, repo: str, branch: str, run_id: int, key: str, ours_github: str, base: str, skip: re.Pattern,
               now: datetime.datetime | None = None, *, _prefetched=None):
    now = now or datetime.datetime.now(datetime.timezone.utc)
    if _prefetched is not None:
        branch_ok, runs = _prefetched
        if not branch_ok:
            return None
    else:
        if not branch_only_targets_main(api, repo, branch):
            return None
        runs = api(f"repos/{repo}/actions/workflows/ci.yml/runs?event=pull_request&status=success"
                   f"&branch={urllib.parse.quote(branch, safe='')}&per_page=50")["workflow_runs"]
    # 只认比本次早创建的 run（run id 单调递增；重跑沿用原 id），本仓库分支上的。
    older = [r for r in runs if r["id"] < run_id and now - created(r) <= MAX_AGE
             and (r.get("head_repository") or {}).get("id") == r["repository"]["id"]][:MAX_CANDIDATES]
    if _concurrent_ok(api) and len(older) >= 1:
        # 先查最新一次 run（最常命中）；未命中时再并发查其余候选，按原倒序依次核验。
        first = older[0]
        if green_job(api, repo, first["id"], key) and _verify_candidate(api, repo, first, ours_github, base, skip):
            return first["html_url"]
        rest = older[1:]
        if not rest:
            return None
        pool = _DaemonPool(max_workers=min(MAX_WORKERS, len(rest)))
        try:
            green_futs = [pool.submit(green_job, api, repo, run["id"], key) for run in rest]
            for run, fut in zip(rest, green_futs):
                if not _await_future(api, fut):
                    continue
                if _verify_candidate(api, repo, run, ours_github, base, skip):
                    return run["html_url"]
        finally:
            pool.cancel()
        return None
    for run in older:
        if not green_job(api, repo, run["id"], key):
            continue
        if _verify_candidate(api, repo, run, ours_github, base, skip):
            return run["html_url"]
    return None


def decide(api, repo: str, sha: str, branch: str, run_id: int, skip: re.Pattern) -> dict:
    if _concurrent_ok(api):
        pool = _DaemonPool(max_workers=4)
        try:
            f_tree = pool.submit(tree_entries, api, repo, sha, skip)
            f_base = pool.submit(base_of, api, repo, sha)
            f_branch = pool.submit(branch_only_targets_main, api, repo, branch)
            f_runs = pool.submit(
                api,
                f"repos/{repo}/actions/workflows/ci.yml/runs?event=pull_request&status=success"
                f"&branch={urllib.parse.quote(branch, safe='')}&per_page=50",
            )
            try:
                entries = _await_future(api, f_tree)
                if not entries:
                    raise RuntimeError("empty tree")
                key = digest(entries)
            except Exception as e:  # noqa: BLE001 — 算不出指纹就全跑，也不出凭据
                return {"rust": "true", "rust_key": "", "reuse": f"no key: {e}"}
            try:
                base = _await_future(api, f_base)
                branch_ok = _await_future(api, f_branch)
                runs = _await_future(api, f_runs)["workflow_runs"] if branch_ok else []
                url = find_reuse(
                    api, repo, branch, run_id, key, github_part(entries), base, skip,
                    _prefetched=(branch_ok, runs),
                )
            except Exception as e:  # noqa: BLE001 — 查询出错全跑
                return {"rust": "true", "rust_key": key, "reuse": f"lookup failed: {e}"}
        finally:
            pool.cancel()
    else:
        try:
            entries = tree_entries(api, repo, sha, skip)
            if not entries:
                raise RuntimeError("empty tree")
            key = digest(entries)
        except Exception as e:  # noqa: BLE001 — 算不出指纹就全跑，也不出凭据
            return {"rust": "true", "rust_key": "", "reuse": f"no key: {e}"}
        try:
            url = find_reuse(api, repo, branch, run_id, key, github_part(entries), base_of(api, repo, sha), skip)
        except Exception as e:  # noqa: BLE001 — 查询出错全跑
            return {"rust": "true", "rust_key": key, "reuse": f"lookup failed: {e}"}
    if url is None:
        return {"rust": "true", "rust_key": key, "reuse": "none"}
    return {"rust": "false", "rust_key": key, "reuse": url}


def _decide_with_hard_deadline(api, repo: str, sha: str, branch: str, run_id: int, skip: re.Pattern,
                               timeout: float) -> dict:
    """在进程边界对整个 decide() 施加硬截止时间；超时后 daemon 线程不阻塞解释器退出。"""
    box: dict[str, dict] = {}
    done = threading.Event()

    def runner() -> None:
        try:
            box["result"] = decide(api, repo, sha, branch, run_id, skip)
        except Exception as e:  # noqa: BLE001 — 任何未捕获异常按全跑回退
            box["result"] = {"rust": "true", "rust_key": "", "reuse": f"lookup failed: {e}"}
        finally:
            done.set()

    threading.Thread(target=runner, daemon=True).start()
    if done.wait(timeout=max(0.0, timeout)) and "result" in box:
        return box["result"]
    return {"rust": "true", "rust_key": "", "reuse": "lookup failed: reuse lookup deadline exceeded"}


def main(argv: list[str]) -> int:
    if len(argv) != 6:
        print(__doc__, file=sys.stderr)
        return 64
    repo, sha, branch, run_id, skip = argv[1:]
    result = _decide_with_hard_deadline(
        deadline_api(DEADLINE_SECONDS), repo, sha, branch, int(run_id), re.compile(skip), DEADLINE_SECONDS
    )
    for k, v in result.items():
        print(f"{k}={' '.join(str(v).split())}", flush=True)  # 单行，避免写坏 GITHUB_OUTPUT
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
