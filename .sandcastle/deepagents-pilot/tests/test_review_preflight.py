import json
import os
import re
import subprocess
import sys
import threading
import time
from collections import namedtuple
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

import pytest
from conftest import git

import review_preflight as preflight
from pilot1742 import external_review
from pilot1742.github_app import IdentityError

KEY = "local-test-key-must-not-leak"
SHORT_VALID = "short7k"  # 正式 worker 接受的 7 字符 key
OTHER_VALID = f"outer-{KEY}-tail"  # 含 KEY：两把 key 互为子串
# 与报告字段名、枚举值相同或是其子串的合法 key（_clean_key 允许任意可见 ASCII）
PROTOCOL_LIKE_KEYS = ("ok", "ready", "completed", "re", "name", "codex")
KIMI, OPUS = "kimi-k3.1-pro", "claude-opus-5-5"
OFFICIAL = {KIMI: ("kimi", "https://api.kimi.com/coding/v1/responses"),
            OPUS: ("claude", "https://api.anthropic.com/v1/messages")}
ANTIGRAVITY = ("antigravity", "https://daily-cloudcode-pa.googleapis.com/v1internal:streamGenerateContent")
MODELFLARE = ("openai-compatible-modelflare-codex", "https://modelflare.dev/v1/responses")
LOCAL = "http://localhost:9"  # DevSkim: ignore DS162092 有意使用本机回环（本地 CLIProxy / 测试假服务），非调试残留
LEGACY_ROUTE_FAILURES = {f"route:{model}" for model in (KIMI, OPUS)}
Usage = namedtuple("Usage", "total used free")


@pytest.fixture
def repo(tmp_path):
    root = tmp_path / "source"
    root.mkdir()
    git(root, "init", "-q", "-b", "main")
    git(root, "config", "user.name", "Fixture")
    git(root, "config", "user.email", "fixture@example.invalid")
    (root / "a.txt").write_text("base\n" * 100)
    git(root, "add", ".")
    git(root, "commit", "-qm", "base")
    base = git(root, "rev-parse", "HEAD")
    (root / "b.txt").write_text("head\n" * 50)
    git(root, "add", ".")
    git(root, "commit", "-qm", "head")
    return root, base, git(root, "rev-parse", "HEAD")


class FakeProxy:
    """同形 CLIProxy：按模型选 provider，写 request-log，记录收到的请求。"""

    def __init__(self, log_dir, routes, *, status=None, write_log=True, hang=False, log_delay=0.0,
                 echo_auth=False, terminal=None, header_first=0.0, split_at=None, error_body=None, terminal_tail_delay=0.0):
        self.requests = []
        proxy = self

        class Handler(BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def do_POST(self):
                body = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
                proxy.requests.append({"body": body, "auth": self.headers["Authorization"]})
                if self.headers["Authorization"] not in {f"Bearer {k}" for k in (KEY, OTHER_VALID, SHORT_VALID, *PROTOCOL_LIKE_KEYS)}:
                    self.send_response(401)
                    self.send_header("Content-Length", "0")
                    self.end_headers()
                    return
                provider, upstream = routes[body["model"]]
                code = (status or {}).get(body["model"], 200)
                if write_log:
                    path = log_dir / f"v1-responses-{time.time_ns()}.log"
                    text = (f"=== HEADERS ===\nSession-Id: {self.headers['Session-Id']}\n\n=== API REQUEST 1 ===\n"
                            f"Upstream URL: {upstream}\nAuth: provider={provider}, auth_id=x, label=x, type=oauth\n"
                            "\n=== API RESPONSE 1 ===\nStatus: 200\n\n=== RESPONSE ===\nStatus: 200\n")
                    if split_at and split_at in text:
                        # 分段写入：先落盘到 split_at 之前（可能截在一行中间），0.3 秒后补全
                        path.write_text(text[:text.index(split_at)])
                        threading.Timer(0.3, path.write_text, args=(text,)).start()
                    elif header_first:
                        path.write_text(text.split("\n\n=== API REQUEST")[0] + "\n")
                        threading.Timer(header_first, path.write_text, args=(text,)).start()
                    elif log_delay:
                        threading.Timer(log_delay, path.write_text, args=(text,)).start()
                    else:
                        path.write_text(text)
                if hang:
                    self.send_response(200)
                    self.send_header("Content-Type", "text/event-stream")
                    self.send_header("Content-Length", "1000")
                    self.end_headers()
                    self.wfile.flush()
                    time.sleep(4)
                    return
                if code != 200 and error_body is not None:
                    payload = error_body(self.headers["Authorization"]).encode()
                elif code != 200 and echo_auth:
                    payload = json.dumps({"error": {"message": f"bad header {self.headers['Authorization']}"}}).encode()
                elif code != 200:
                    payload = b'{"error":{"message":"tool_choice: type \\"tool\\" and \\"any\\" are not supported"}}'
                else:
                    payload = terminal or b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                self.send_response(code)
                if code == 200:
                    self.send_header("Content-Type", "text/event-stream")
                self.send_header("Content-Length", str(len(payload)))
                self.end_headers()
                if terminal_tail_delay and code == 200:
                    self.wfile.write(payload[:-1])
                    self.wfile.flush()
                    time.sleep(terminal_tail_delay)
                    payload = payload[-1:]
                self.wfile.write(payload)

        self.server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 有意使用本机回环（本地 CLIProxy / 测试假服务），非调试残留
        self.url = f"http://127.0.0.1:{self.server.server_address[1]}"  # DevSkim: ignore DS162092 有意使用本机回环（本地 CLIProxy / 测试假服务），非调试残留
        threading.Thread(target=self.server.serve_forever, daemon=True).start()

    def close(self):
        self.server.shutdown()
        self.server.server_close()


@pytest.fixture
def env(tmp_path, monkeypatch, repo):
    """宿主 checkout_root、假 docker（按 bind 源映射读文件）与宿主 provider 配置。"""
    root, base, head = repo
    bin_dir, logs, checkouts = tmp_path / "bin", tmp_path / "logs", tmp_path / "checkouts"
    for d in (bin_dir, logs):
        d.mkdir()
    docker = bin_dir / "docker"
    docker.write_text("#!/bin/sh\n"
                      "[ \"$1\" = rm ] && exit 0\n"
                      "src=$(printf '%s\\n' \"$@\" | sed -n 's/^type=bind,src=\\(.*\\),dst=\\/checkouts,readonly$/\\1/p')\n"
                      "case \"$src\" in /*) ;; *) echo 'mount path must be absolute' >&2; exit 125;; esac\n"
                      "[ -n \"$FAKE_DOCKER_EMPTY\" ] && src=/nonexistent\n"
                      "for last; do :; done\n"
                      "exec cat \"$src${last#/checkouts}\"\n")
    docker.chmod(0o755)
    _fake_codex(bin_dir)
    monkeypatch.setenv("PATH", f"{bin_dir}:/usr/bin:/bin")
    # 测试不依赖宿主真实剩余空间；专测空间的用例自行覆盖。
    monkeypatch.setattr(preflight.shutil, "disk_usage", lambda _: Usage(0, 0, 1 << 50))
    # 预检进程里有这个变量（launcher 传入）；宿主 provider 按 auth.command 从文件取 key。
    monkeypatch.setenv("CLIPROXY_LOCAL_KEY", KEY)
    codex = tmp_path / "codex"
    codex.mkdir()
    (tmp_path / "key.txt").write_text(KEY + "\n")
    (codex / "config.toml").write_text(
        '[model_providers.cliproxy-local]\nbase_url = "http://127.0.0.1:8318/v1"\nwire_api = "responses"\n'  # DevSkim: ignore DS162092 有意使用本机回环（本地 CLIProxy / 测试假服务），非调试残留
        f'[model_providers.cliproxy-local.auth]\ncommand = "/bin/cat"\nargs = ["{tmp_path / "key.txt"}"]\n')
    proxies = []

    def run(routes=None, capsys=None, extra=(), **proxy_options):
        proxy = FakeProxy(logs, routes or OFFICIAL, **proxy_options)
        proxies.append(proxy)
        code = preflight.main(["--source", str(root), "--base", base, "--head", head, "--merge-base", base,
                               "--checkout-root", str(checkouts), "--proxy-url", proxy.url,
                               "--proxy-log-dir", str(logs), "--codex-home", str(codex), *extra])
        out = capsys.readouterr().out
        return code, json.loads(out), out, proxy

    yield run
    for proxy in proxies:
        proxy.close()


def _fake_codex(bin_dir, stderr: str = "", rc: int = 0) -> None:
    """假 codex：`codex features list` 按给定退出码与 stderr 返回（真实 codex 的校验另有专门用例）。"""
    (bin_dir / "codex").write_text(f"#!/bin/sh\nprintf '%s' '{stderr}' >&2\nexit {rc}\n")
    (bin_dir / "codex").chmod(0o755)


def failing(report):
    return {c["name"] for c in report["checks"] if not c["ok"]}


def check(report, name):
    return next(c for c in report["checks"] if c["name"] == name)


def _cli(tmp_path, repo, docker_script: str, deadline: str, codex_text: str = (
        '[model_providers.cliproxy-local]\nexperimental_bearer_token = "key12345"\n')):
    """真实 CLI 退出路径（os._exit）；docker 换成给定脚本。"""
    root, base, head = repo
    bin_dir = tmp_path / "bin2"
    bin_dir.mkdir(exist_ok=True)
    (bin_dir / "docker").write_text(docker_script)
    (bin_dir / "docker").chmod(0o755)
    _fake_codex(bin_dir)
    codex = tmp_path / "codex2"
    codex.mkdir(exist_ok=True)
    (codex / "config.toml").write_text(codex_text)
    start = time.monotonic()
    result = subprocess.run(
        [sys.executable, "-I", preflight.__file__, "--source", str(root), "--base", base, "--head", head,
         "--merge-base", base, "--checkout-root", str(tmp_path / "chk"), "--proxy-url", LOCAL,
         "--proxy-log-dir", str(tmp_path), "--codex-home", str(codex), "--deadline", deadline],
        capture_output=True, text=True, timeout=20, env={"PATH": f"{bin_dir}:/usr/bin:/bin", "HOME": str(tmp_path)})
    return result.returncode, json.loads(result.stdout), time.monotonic() - start


def _leftovers(tmp_path):
    chk = tmp_path / "chk"
    return list(chk.iterdir()) if chk.exists() else []


# ---------------- 空间：PR1866 A1/A2、PR1868 A3 ----------------

def test_snapshot_bytes_equal_to_controller_formula(repo, tmp_path, monkeypatch):
    root, base, head = repo
    target = external_review.ReviewTarget(1, 7, 1, "main", base, 1, "topic", head, base, "run", 1,
                                          external_review.POLICY, head, 0)
    monkeypatch.setattr(external_review.shutil, "disk_usage", lambda _: Usage(0, 0, 0))
    with pytest.raises(IdentityError) as error:
        external_review.prepare_review(target, root, tmp_path / "checkout")
    required = int(re.search(r"需要 (\d+) bytes", str(error.value)).group(1))
    assert preflight.snapshot_bytes(root, base, head, base) == required


def test_snapshot_bytes_match_controller_with_replace_refs(repo, tmp_path, monkeypatch):
    """控制器不跟随 replace 引用；预检若跟随，同一输入字节数会不同。"""
    root, base, head = repo
    (root / "big.txt").write_text("y" * 200000)
    git(root, "add", "big.txt")
    git(root, "commit", "-qm", "replacement")
    replacement = git(root, "rev-parse", "HEAD")
    git(root, "reset", "-q", "--hard", head)
    git(root, "replace", head, replacement)
    target = external_review.ReviewTarget(1, 7, 1, "main", base, 1, "topic", head, base, "run", 1,
                                          external_review.POLICY, head, 0)
    monkeypatch.setattr(external_review.shutil, "disk_usage", lambda _: Usage(0, 0, 0))
    with pytest.raises(IdentityError) as error:
        external_review.prepare_review(target, root, tmp_path / "checkout")
    required = int(re.search(r"需要 (\d+) bytes", str(error.value)).group(1))
    assert preflight.snapshot_bytes(root, base, head, base) == required


def test_healthy_environment_without_trusted_route_evidence_still_blocks(env, capsys):
    code, report, out, proxy = env(capsys=capsys)
    assert code == 2 and not report["ready"] and failing(report) == LEGACY_ROUTE_FAILURES
    assert report["is_review_result"] is False and report["kind"] == "review-preflight"
    assert KEY not in out
    assert sorted(r["body"]["model"] for r in proxy.requests) == sorted([KIMI, OPUS])
    assert all(r["body"]["tool_choice"] == "auto" and r["body"]["tools"] for r in proxy.requests)
    assert all(r["auth"] == f"Bearer {KEY}" for r in proxy.requests)


def test_space_below_two_snapshots_blocks(env, capsys, repo, monkeypatch):
    root, base, head = repo
    per = preflight.snapshot_bytes(root, base, head, base)
    monkeypatch.setattr(preflight.shutil, "disk_usage", lambda _: Usage(0, 0, 2 * per - 1))
    code, report, *_ = env(capsys=capsys)
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES | {"checkout_root_free_space"}
    monkeypatch.setattr(preflight.shutil, "disk_usage", lambda _: Usage(0, 0, 2 * per))
    assert check(env(capsys=capsys)[1], "checkout_root_free_space")["ok"]


# ---------------- 挂载：PR1868 A1 ----------------

def test_container_seeing_empty_mount_blocks(env, capsys, monkeypatch):
    monkeypatch.setenv("FAKE_DOCKER_EMPTY", "1")
    code, report, *_ = env(capsys=capsys)
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES | {"checkout_root_container_mount"}


def test_probe_leaves_no_files_in_checkout_root(env, capsys, tmp_path):
    env(capsys=capsys)
    assert list((tmp_path / "checkouts").iterdir()) == []


def test_relative_checkout_root_is_mounted_as_absolute(env, capsys, tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    code, report, *_ = env(capsys=capsys, extra=("--checkout-root", "checkouts"))
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES


def test_failed_docker_run_container_is_removed(env, capsys, tmp_path):
    """docker run 非 0 退出时容器可能已建，--rm 不会清，须 rm -f。"""
    calls = tmp_path / "docker-calls"
    (tmp_path / "bin" / "docker").write_text(f'#!/bin/sh\necho "$@" >> {calls}\n[ "$1" = rm ] && exit 0\nexit 125\n')
    code, report, *_ = env(capsys=capsys)
    assert code == 2 and any(line.startswith("rm -f preflight-") for line in calls.read_text().splitlines())
    # docker 自身出错（125）时 daemon 可能稍后才建出容器，rm -f 成功也只能报回收未确认（独审十五）
    assert any("daemon" in item for item in check(report, "probe_cleanup")["detail"])


def test_container_command_failing_inside_a_finished_container_is_not_a_cleanup_failure(env, capsys, tmp_path):
    """容器里的命令非 0 退出（如 PR1868 A1 空挂载时 cat 失败）：容器已跑完、--rm 已删，不报回收失败。"""
    (tmp_path / "bin" / "docker").write_text('#!/bin/sh\n[ "$1" = rm ] && exit 0\nexit 1\n')
    code, report, *_ = env(capsys=capsys)
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES | {"checkout_root_container_mount"}


def test_probe_dir_that_cannot_be_deleted_is_reported(env, capsys, tmp_path, monkeypatch):
    monkeypatch.setattr(preflight.shutil, "rmtree", lambda *a, **k: None)
    code, report, *_ = env(capsys=capsys)
    assert code == 2 and "probe_cleanup" in failing(report)
    for leftover in (tmp_path / "checkouts").iterdir():
        (leftover / "nonce").unlink(missing_ok=True)
        leftover.rmdir()


# ---------------- 有界原语 run_bounded：超时、杀进程组、清理只在这一处 ----------------

def test_run_bounded_kills_a_background_child_left_by_an_exited_parent(tmp_path):
    marker = tmp_path / "late"
    result = preflight.run_bounded(["/bin/sh", "-c", f"(sleep 0.5; touch {marker}) >/dev/null 2>&1 & exit 0"], 5)
    time.sleep(1)
    assert result.returncode == 0 and not marker.exists()


def test_run_bounded_timeout_kills_the_whole_group_in_time(tmp_path):
    marker = tmp_path / "late"
    start = time.monotonic()
    with pytest.raises(subprocess.TimeoutExpired):
        preflight.run_bounded(["/bin/sh", "-c", f"(sleep 0.8; touch {marker}) & wait"], 0.3)
    assert time.monotonic() - start < 0.6
    time.sleep(1)
    assert not marker.exists()


def test_run_bounded_with_no_time_left_starts_nothing(tmp_path, monkeypatch):
    monkeypatch.setattr(preflight.subprocess, "Popen", lambda *a, **k: pytest.fail("不应启动子进程"))
    with pytest.raises(subprocess.TimeoutExpired):
        preflight.run_bounded(["true"], 0)


def test_hanging_docker_is_killed_removed_and_reported_within_deadline(tmp_path, repo):
    """docker run 与 rm 都卡住：总耗时不越过 --deadline，探针目录删掉，回收失败如实报告。"""
    calls = tmp_path / "docker-calls"
    code, report, elapsed = _cli(tmp_path, repo, f'#!/bin/sh\necho "$@" >> {calls}\nsleep 30\n', "4")
    lines = calls.read_text().splitlines() if calls.exists() else []
    assert code == 2 and elapsed < 4.6 and report["wall_seconds"] <= 4.0 and _leftovers(tmp_path) == []
    assert "probe_cleanup" in failing(report)
    runs = [a.split()[a.split().index("--name") + 1] for a in lines if a.startswith("run ")]
    assert all(f"rm -f {name}" in lines for name in runs)  # 机器忙到 docker run 没起来时，没有要删的容器


def test_report_is_printed_within_the_deadline_when_docker_hangs(tmp_path, repo):
    code, report, _ = _cli(tmp_path, repo, "#!/bin/sh\nsleep 30\n", "2")
    assert code == 2 and report["wall_seconds"] <= 2.0


def test_in_flight_docker_run_is_killed_before_it_creates_a_container(tmp_path, repo):
    created = tmp_path / "containers"
    created.mkdir()
    docker = (f'#!/bin/sh\nif [ "$1" = run ]; then sleep 1.5; touch "{created}/$4"; exit 0; fi\n'
              f'if [ "$1" = rm ]; then rm -f "{created}/$3"; exit 0; fi\n')
    code, _, _ = _cli(tmp_path, repo, docker, "1")
    time.sleep(2)
    assert code == 2 and list(created.iterdir()) == [] and _leftovers(tmp_path) == []


@pytest.mark.parametrize("spawn", [
    "(sleep 1.5; touch \"{created}/$4\") & wait; exit 0",  # 包装脚本等子进程
    "(sleep 2.5; touch \"{created}/$4\") & exit 0",  # 父进程先退出，子进程占着 stdout
    "(sleep 2.5; touch \"{created}/$4\") >/dev/null 2>&1 & exit 0",  # 关闭标准流后放后台，以 0 退出
])
def test_container_created_late_by_a_docker_wrapper_child_never_appears(tmp_path, repo, spawn):
    created = tmp_path / "containers"
    created.mkdir()
    docker = (f'#!/bin/sh\nif [ "$1" = run ]; then {spawn.format(created=created)}; fi\n'
              f'if [ "$1" = rm ]; then rm -f "{created}/$3"; exit 0; fi\n')
    code, _, _ = _cli(tmp_path, repo, docker, "2")
    time.sleep(3)
    assert code == 2 and list(created.iterdir()) == []


def test_no_probe_dir_is_left_when_credentials_use_up_the_deadline(tmp_path, repo):
    slow = ('[model_providers.cliproxy-local]\n'
            '[model_providers.cliproxy-local.auth]\ncommand = "/bin/sh"\nargs = ["-c", "sleep 2; echo key12345"]\n')
    code, _, _ = _cli(tmp_path, repo, "#!/bin/sh\nexit 0\n", "1", slow)
    assert code == 2 and _leftovers(tmp_path) == []


# ---------------- 路由与往返：PR1883 A1 ----------------

def test_opus_on_antigravity_with_upstream_400_blocks(env, capsys):
    code, report, *_ = env(routes={**OFFICIAL, OPUS: ANTIGRAVITY}, status={OPUS: 400}, capsys=capsys)
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES | {f"roundtrip:{OPUS}"}
    assert check(report, f"route:{OPUS}")["detail"]["actual"] == []
    assert check(report, f"roundtrip:{OPUS}")["detail"]["error"]["class"] == "tool_choice_unsupported"


def test_wrong_provider_blocks_even_when_round_trip_succeeds(env, capsys):
    code, report, *_ = env(routes={**OFFICIAL, OPUS: ANTIGRAVITY}, capsys=capsys)
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES


def test_kimi_on_third_party_route_blocks(env, capsys):
    code, report, *_ = env(routes={**OFFICIAL, KIMI: MODELFLARE}, status={KIMI: 403}, capsys=capsys)
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES | {f"roundtrip:{KIMI}"}


def test_kimi_international_upstream_is_an_official_route(env, capsys):
    """CLIProxy 在国内 kimi 与国际 kimi-ai 之间按同型号候选池切换，两条都是正式路线。"""
    code, report, *_ = env(routes={**OFFICIAL, KIMI: ("kimi-ai", "https://api.kimi.ai/coding/v1/responses")}, capsys=capsys)
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES
    assert check(report, f"route:{KIMI}")["detail"]["actual"] == []
    assert check(report, f"route:{KIMI}")["detail"]["expected"] == ["kimi-ai@api.kimi.ai", "kimi@api.kimi.com"]


def test_kimi_routed_to_codex_blocks(env, capsys):
    code, report, *_ = env(routes={**OFFICIAL, KIMI: ("codex", "https://chatgpt.com/backend-api/codex/responses")},
                           capsys=capsys)
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES


def test_preflight_probes_the_controller_reviewer_pair():
    assert preflight.MODELS == external_review.MODELS
    assert set(preflight.MODELS) <= set(preflight.ROUTES)


def test_route_unknown_without_request_log_blocks(env, capsys):
    code, report, *_ = env(write_log=False, capsys=capsys, extra=("--deadline", "6"))
    assert code == 2 and failing(report) == {f"route:{KIMI}", f"route:{OPUS}"}
    assert all(not c["detail"]["log_found"] for c in report["checks"] if c["name"].startswith("route:"))


def test_legacy_log_written_late_cannot_prove_routes(env, capsys):
    code, report, *_ = env(log_delay=1.0, capsys=capsys)
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES


def test_log_written_in_two_steps_is_not_misread(env, capsys):
    code, report, *_ = env(header_first=0.3, capsys=capsys)
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES


def test_provider_line_written_halfway_is_not_misread(env, capsys):
    """半写日志不能成为路由证明。"""
    code, report, *_ = env(split_at="ude, auth_id", capsys=capsys)
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES


def test_vanishing_legacy_log_does_not_crash(env, capsys, tmp_path, monkeypatch):
    original = preflight.Path.stat

    def flaky(self, *a, **k):
        if self.name.startswith("v1-responses-gone"):
            raise FileNotFoundError(self)
        return original(self, *a, **k)
    (tmp_path / "logs" / "v1-responses-gone.log").write_text("x")
    monkeypatch.setattr(preflight.Path, "stat", flaky)
    code, report, *_ = env(capsys=capsys)
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES


def test_unreadable_log_dir_does_not_crash(env, capsys, monkeypatch):
    monkeypatch.setattr(preflight.Path, "glob", lambda self, pattern: (_ for _ in ()).throw(PermissionError(13, "denied")))
    code, report, *_ = env(capsys=capsys, extra=("--deadline", "6"))
    assert code == 2 and {f"route:{KIMI}", f"route:{OPUS}"} <= failing(report)


def test_non_utf8_legacy_log_is_not_route_evidence(tmp_path):
    session = "preflight-utf"
    (tmp_path / "v1-responses-1.log").write_bytes(
        f"=== HEADERS ===\nSession-Id: {session}\n\n=== API REQUEST 1 ===\n"
        "Upstream URL: https://chatgpt.com/backend-api/codex/responses\nAuth: provider=codex, auth_id=x\n\n"
        "=== API RESPONSE 1 ===\nStatus: 200\n".encode() + b"# byte \xff\n\n=== RESPONSE ===\nStatus: 200\n")
    assert preflight.route_from_log(tmp_path, session, time.time() - 5, wait=0.5) is None


@pytest.mark.parametrize("framing", ("length", "same-dup-cl", "obs-text-reason", "empty-reason", "missing-status-sp", "close-delimited-200", "early-hints-103", "early-hints-103-cl", "early-hints-103-te", "http10-chunked", "http10-1xx", "status-101", "status-204", "status-201", "gzip-encoding", "bad-header", "bare-cr-header", "ctl-header", "bad-cl", "conflict-cl", "cl-and-te", "short-length", "chunked", "chunked-trailer", "valid-chunk-ext", "bad-chunk-ext", "bad-chunk-ext-trailing-ws-name", "bad-chunk-ext-trailing-ws-val", "bad-trailer", "bad-trailer-space", "short-chunked", "short-trailer", "short-trailer-header", "neg-chunk", "bad-chunk-sep", "drip", "spent-budget", "header-drip", "error-drip"))
def test_roundtrip_validates_real_http_framing(framing, monkeypatch):
    processes = []
    popen = preflight.subprocess.Popen

    def track(*args, **kwargs):
        process = popen(*args, **kwargs)
        processes.append(process)
        return process

    monkeypatch.setattr(preflight.subprocess, "Popen", track)
    payload = b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'

    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *args):
            pass

        def do_POST(self):
            assert self.headers.get("Accept-Encoding") == "identity"
            self.rfile.read(int(self.headers["Content-Length"]))
            if framing == "spent-budget":
                time.sleep(0.3)
            if framing in ("obs-text-reason", "empty-reason", "missing-status-sp", "close-delimited-200", "early-hints-103", "early-hints-103-cl", "early-hints-103-te", "http10-chunked", "http10-1xx", "status-101", "status-204", "status-201", "gzip-encoding", "bad-header", "bare-cr-header", "ctl-header"):
                try:
                    if framing == "obs-text-reason":
                        raw_resp = (
                            b"HTTP/1.1 200 OK-\xe9\xff\r\n"
                            b"Content-Type: text/event-stream\r\n"
                            b"Connection: close\r\n"
                            + f"Content-Length: {len(payload)}\r\n\r\n".encode()
                            + payload
                        )
                    elif framing == "empty-reason":
                        raw_resp = (
                            b"HTTP/1.1 200 \r\n"
                            b"Content-Type: text/event-stream\r\n"
                            b"Connection: close\r\n"
                            + f"Content-Length: {len(payload)}\r\n\r\n".encode()
                            + payload
                        )
                    elif framing == "missing-status-sp":
                        raw_resp = (
                            b"HTTP/1.1 200\r\n"
                            b"Content-Type: text/event-stream\r\n"
                            b"Connection: close\r\n"
                            + f"Content-Length: {len(payload)}\r\n\r\n".encode()
                            + payload
                        )
                    elif framing == "close-delimited-200":
                        # 明文 HTTP 200 无 Content-Length 且无 Transfer-Encoding 时，TCP 断流不可区分于正常 EOF，须拒绝。
                        raw_resp = b"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nConnection: close\r\n\r\n" + payload
                    elif framing == "early-hints-103":
                        raw_resp = (
                            b"HTTP/1.1 103 Early Hints\r\n"
                            b"Link: </hint>; rel=preload\r\n\r\n"
                            b"HTTP/1.1 200 OK\r\n"
                            b"Content-Type: text/event-stream\r\n"
                            b"Connection: close\r\n"
                            + f"Content-Length: {len(payload)}\r\n\r\n".encode()
                            + payload
                        )
                    elif framing == "early-hints-103-cl":
                        raw_resp = (
                            b"HTTP/1.1 103 Early Hints\r\n"
                            b"Content-Length: 0\r\n\r\n"
                            b"HTTP/1.1 200 OK\r\n"
                            b"Content-Type: text/event-stream\r\n"
                            b"Connection: close\r\n"
                            + f"Content-Length: {len(payload)}\r\n\r\n".encode()
                            + payload
                        )
                    elif framing == "early-hints-103-te":
                        raw_resp = (
                            b"HTTP/1.1 103 Early Hints\r\n"
                            b"Transfer-Encoding: chunked\r\n\r\n"
                            b"HTTP/1.1 200 OK\r\n"
                            b"Content-Type: text/event-stream\r\n"
                            b"Connection: close\r\n"
                            + f"Content-Length: {len(payload)}\r\n\r\n".encode()
                            + payload
                        )
                    elif framing == "http10-chunked":
                        raw_resp = (
                            b"HTTP/1.0 200 OK\r\n"
                            b"Content-Type: text/event-stream\r\n"
                            b"Transfer-Encoding: chunked\r\n\r\n"
                            + f"{len(payload):x}\r\n".encode()
                            + payload
                            + b"\r\n0\r\n\r\n"
                        )
                    elif framing == "http10-1xx":
                        raw_resp = (
                            b"HTTP/1.0 103 Early Hints\r\n\r\n"
                            b"HTTP/1.0 200 OK\r\n"
                            b"Content-Type: text/event-stream\r\n"
                            + f"Content-Length: {len(payload)}\r\n\r\n".encode()
                            + payload
                        )
                    elif framing == "status-101":
                        raw_resp = b"HTTP/1.1 101 Switching Protocols\r\nConnection: Upgrade\r\n\r\n"
                    elif framing == "status-204":
                        # 204 禁止正文，即使非法附带完整 SSE 终态也必须拒绝。
                        raw_resp = b"HTTP/1.1 204 No Content\r\nContent-Type: text/event-stream\r\nConnection: close\r\n\r\n" + payload
                    elif framing == "status-201":
                        raw_resp = (
                            b"HTTP/1.1 201 Created\r\n"
                            b"Content-Type: text/event-stream\r\n"
                            b"Connection: close\r\n"
                            + f"Content-Length: {len(payload)}\r\n\r\n".encode()
                            + payload
                        )
                    elif framing == "gzip-encoding":
                        raw_resp = (
                            b"HTTP/1.1 200 OK\r\n"
                            b"Content-Type: text/event-stream\r\n"
                            b"Connection: close\r\n"
                            b"Content-Encoding: gzip\r\n"
                            + f"Content-Length: {len(payload)}\r\n\r\n".encode()
                            + payload
                        )
                    elif framing == "bad-header":
                        raw_resp = (
                            b"HTTP/1.1 200 OK\r\n"
                            b"Content-Type: text/event-stream\r\n"
                            b"Connection: close\r\n"
                            b"MalformedHeaderWithoutColon\r\n"
                            b"Content-Length: 999\r\n\r\n"
                            + payload
                        )
                    elif framing == "bare-cr-header":
                        # 裸 CR 可让 CPython email.parser 把后续 Content-Length 吞入正文而不设 defects；
                        # 原始 HTTP/1.1 校验必须在读体前直接拒绝，即使正文含完整成功终态。
                        raw_resp = (
                            b"HTTP/1.1 200 OK\r\n"
                            b"Content-Type: text/event-stream\r\n"
                            b"Connection: close\r\n"
                            b"\rContent-Length: 999\r\n\r\n"
                            + payload
                        )
                    else:
                        raw_resp = (
                            b"HTTP/1.1 200 OK\r\n"
                            b"Content-Type: text/event-stream\r\n"
                            b"Connection: close\r\n"
                            b"X-Bad: foo\x07bar\r\n"
                            + f"Content-Length: {len(payload)}\r\n\r\n".encode()
                            + payload
                        )
                    self.connection.sendall(raw_resp)
                except (BrokenPipeError, ConnectionResetError):
                    pass
                self.close_connection = True
                return
            if framing in ("header-drip", "error-drip"):
                try:
                    self.connection.sendall(b"HTTP/1.1 429 Too Many Requests\r\nContent-Length: 30\r\n")
                    self.connection.sendall(b"X-Drip: " if framing == "header-drip" else b"\r\n")
                    for _ in range(30):
                        time.sleep(0.05)
                        self.connection.sendall(b"x")
                except (BrokenPipeError, ConnectionResetError):
                    pass
                self.close_connection = True
                return
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Connection", "close")
            if framing in ("length", "short-length"):
                self.send_header("Content-Length", str(len(payload) + (100 if framing == "short-length" else 0)))
            elif framing == "same-dup-cl":
                self.send_header("Content-Length", str(len(payload)))
                self.send_header("Content-Length", str(len(payload)))
            elif framing == "bad-cl":
                self.send_header("Content-Length", "not-a-number")
            elif framing == "conflict-cl":
                self.send_header("Content-Length", str(len(payload)))
                self.send_header("Content-Length", str(len(payload) + 50))
            elif framing == "cl-and-te":
                self.send_header("Content-Length", str(len(payload)))
                self.send_header("Transfer-Encoding", "chunked")
            else:
                self.send_header("Transfer-Encoding", "chunked")
            self.end_headers()
            self.close_connection = True
            try:
                if framing in ("length", "short-length", "same-dup-cl", "bad-cl", "conflict-cl"):
                    self.wfile.write(payload)
                elif framing == "neg-chunk":
                    # CPython 3.11 HTTPResponse._read_next_chunk_size 接受 -1，须在读块体前直接拒绝。
                    self.wfile.write(b"-1\r\n" + payload + b"\r\n0\r\n\r\n")
                elif framing == "bad-chunk-sep":
                    self.wfile.write(f"{len(payload):x}\r\n".encode() + payload + b"XX0\r\n\r\n")
                elif framing == "bad-chunk-ext":
                    self.wfile.write(f"{len(payload):x};bad ext=1\r\n".encode() + payload + b"\r\n0\r\n\r\n")
                elif framing == "bad-chunk-ext-trailing-ws-name":
                    self.wfile.write(f"{len(payload):x};flag \r\n".encode() + payload + b"\r\n0\r\n\r\n")
                elif framing == "bad-chunk-ext-trailing-ws-val":
                    self.wfile.write(f"{len(payload):x};k=v\t\r\n".encode() + payload + b"\r\n0\r\n\r\n")
                elif framing == "valid-chunk-ext":
                    self.wfile.write(f'{len(payload):x};ext="v\\\\1";flag\r\n'.encode() + payload + b"\r\n0\r\n\r\n")
                else:
                    self.wfile.write(f"{len(payload):x}\r\n".encode() + payload + b"\r\n")
                    self.wfile.flush()
                    if framing in ("drip", "spent-budget", "header-drip", "error-drip"):
                        # Bytes arrive without a completed SSE line or HTTP end.
                        for _ in range(30):
                            time.sleep(0.05)
                            self.wfile.write(b"1\r\n \r\n")
                            self.wfile.flush()
                    if framing == "short-trailer":
                        self.wfile.write(b"0\r\n")
                    elif framing == "short-trailer-header":
                        self.wfile.write(b"0\r\nX-Trailer: 1\r\n")
                    elif framing == "bad-trailer":
                        self.wfile.write(b"0\r\nNotAHeaderLine\r\n\r\n")
                    elif framing == "bad-trailer-space":
                        self.wfile.write(b"0\r\nX-Foo : 1\r\n\r\n")
                    elif framing == "chunked-trailer":
                        self.wfile.write(b"0\r\nX-Trailer: 1\r\n\r\n")
                    elif framing != "short-chunked":
                        self.wfile.write(b"0\r\n\r\n")
            except (BrokenPipeError, ConnectionResetError):
                pass

    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 本地隔离 HTTP framing 回归
    threading.Thread(target=server.serve_forever, daemon=True).start()
    try:
        url = f"http://127.0.0.1:{server.server_port}"  # DevSkim: ignore DS162092 本地隔离 HTTP framing 回归
        started = time.monotonic()
        result = preflight.round_trip(url, KEY, OPUS, "preflight-test", preflight.Deadline(1 if framing in ("drip", "spent-budget", "header-drip", "error-drip") else 3))
        elapsed = time.monotonic() - started
        assert processes and all(process.poll() is not None for process in processes)
        assert result["ok"] is (framing in ("length", "same-dup-cl", "obs-text-reason", "empty-reason", "early-hints-103", "chunked", "chunked-trailer", "valid-chunk-ext")), result
        if framing == "missing-status-sp":
            assert result["error"]["exception"] == "BadStatusLine"
        if framing.startswith("short-"):
            assert result["error"]["exception"] == "IncompleteRead"
        if framing in ("status-101", "status-204", "status-201"):
            assert result["http_status"] == int(framing.split("-")[1]), result
        if framing == "status-101":
            assert result["error"]["class"] == "http_error_body_protocol_error", result
            assert preflight._extract_status_hint(b'{"status_hint": 101}\n') == 101
        if framing in ("close-delimited-200", "early-hints-103-cl", "early-hints-103-te", "http10-chunked", "http10-1xx", "status-101", "gzip-encoding", "neg-chunk", "bad-chunk-sep", "bad-header", "bare-cr-header", "ctl-header", "bad-cl", "conflict-cl", "cl-and-te", "bad-chunk-ext", "bad-chunk-ext-trailing-ws-name", "bad-chunk-ext-trailing-ws-val", "bad-trailer", "bad-trailer-space"):
            assert result["error"]["exception"] == "HTTPException"
        if framing in ("drip", "spent-budget", "header-drip", "error-drip"):
            assert elapsed < 0.7, elapsed
    finally:
        server.shutdown()
        server.server_close()


@pytest.mark.parametrize("tail", ("eof", "read-error", "second-terminal", "deadline"))
def test_roundtrip_requires_stream_cleanup_after_terminal(monkeypatch, tail):
    terminal = b'data: {"type":"response.completed","response":{"status":"completed"}}\n'

    class Response:
        status = 200
        headers = [("Content-Type", "text/event-stream")]
        exhausted = False

        def __enter__(self):
            return self

        def __exit__(self, *args):
            pass

        def __iter__(self):
            yield terminal
            if tail == "read-error":
                raise TimeoutError("private upstream detail")
            if tail == "deadline":
                deadline.work = time.monotonic() - 1
            if tail == "second-terminal":
                yield b'data: {"type":"response.failed","response":{"status":"failed"}}\n'
            yield b"\n"
            self.exhausted = True

    response = Response()
    deadline = preflight.Deadline(3)
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: response)
    chunks = iter(response)
    response.read = lambda n=-1: next(chunks, b"")
    result = preflight._round_trip_http(LOCAL, KEY, OPUS, "preflight-test", deadline)
    assert result["ok"] is (tail == "eof")
    if tail == "eof":
        assert response.exhausted
    assert "private upstream detail" not in json.dumps(result)


def test_completed_event_with_failed_status_is_not_success(env, capsys):
    bad = b'data: {"type":"response.completed","response":{"status":"failed","error":{"message":"overloaded"}}}\n\n'
    code, report, *_ = env(terminal=bad, capsys=capsys)
    assert code == 2 and {f"roundtrip:{KIMI}", f"roundtrip:{OPUS}"} <= failing(report)


def test_incomplete_without_error_passes_roundtrip_not_route_proof(env, capsys):
    ok = b'data: {"type":"response.incomplete","response":{"status":"incomplete","incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
    code, report, *_ = env(terminal=ok, capsys=capsys)
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES
    assert all(check(report, f"roundtrip:{m}")["ok"] for m in preflight.MODELS)


def test_terminal_without_eof_is_cut_at_deadline(env, capsys):
    start = time.monotonic()
    code, report, *_ = env(terminal_tail_delay=3.0, extra=("--deadline", "2"), capsys=capsys)
    assert time.monotonic() - start < 4
    assert code == 2 and {f"roundtrip:{KIMI}", f"roundtrip:{OPUS}"} <= failing(report)


def test_hanging_upstream_is_cut_at_deadline(env, capsys, monkeypatch):
    start = time.monotonic()
    code, report, *_ = env(hang=True, extra=("--deadline", "2"), capsys=capsys)
    assert time.monotonic() - start < 4
    assert code == 2 and {f"roundtrip:{KIMI}", f"roundtrip:{OPUS}"} <= failing(report)


def test_proxy_down_blocks_without_waiting_out_the_log_window(env, capsys):
    start = time.monotonic()
    code, report, *_ = env(capsys=capsys, extra=("--proxy-url", LOCAL))  # 后给的 --proxy-url 覆盖假 proxy
    assert code == 2 and {f"roundtrip:{KIMI}", f"roundtrip:{OPUS}"} <= failing(report)
    assert time.monotonic() - start < 2


def test_no_probe_is_sent_once_the_work_deadline_has_passed(monkeypatch):
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **k: pytest.fail("不应发送"))
    deadline = preflight.Deadline(0.002)
    time.sleep(0.01)
    assert preflight.round_trip(LOCAL, KEY, KIMI, "s", deadline)["error"] == {"not_sent": "总时限已到"}


# ---------------- 凭据：#1323 宿主缺 CLIPROXY_LOCAL_KEY ----------------

def test_env_key_provider_without_variable_blocks_before_any_probe(env, capsys, tmp_path, monkeypatch):
    """宿主 provider 只认 env_key 时，去掉 CLIPROXY_LOCAL_KEY 即报 Missing environment variable。"""
    (tmp_path / "codex/config.toml").write_text(
        '[model_providers.cliproxy-local]\nbase_url = "http://127.0.0.1:8318/v1"\nenv_key = "CLIPROXY_LOCAL_KEY"\n')  # DevSkim: ignore DS162092 有意使用本机回环（本地 CLIProxy / 测试假服务），非调试残留
    monkeypatch.setenv("CLIPROXY_LOCAL_KEY", KEY)  # 预检进程里有也不算：宿主进程里没有
    code, report, out, proxy = env(capsys=capsys)
    assert code == 2 and failing(report) == {"credential:codex-host", f"roundtrip:{KIMI}", f"roundtrip:{OPUS}"}
    assert "Missing environment variable: CLIPROXY_LOCAL_KEY" in check(report, "credential:codex-host")["detail"]["error"]
    assert KEY not in out and proxy.requests == []


def test_auth_command_failure_blocks(env, capsys, tmp_path):
    (tmp_path / "key.txt").unlink()
    code, report, *_ = env(capsys=capsys)
    assert code == 2 and "credential:codex-host" in failing(report)


def test_config_rejected_by_codex_blocks_and_only_the_field_name_is_reported(env, capsys, tmp_path):
    """provider 配置以宿主 codex 自己的加载结果为准；报错里只取字段名，其余文本不进报告。"""
    _fake_codex(tmp_path / "bin", "model_providers.cliproxy-local: provider auth cannot be combined with env_key "
                "value=local-test-key-must-not-leak", rc=1)
    code, report, out, proxy = env(capsys=capsys)
    error = check(report, "credential:codex-host")["detail"]["error"]
    assert code == 2 and "cannot be combined with env_key" in error and KEY not in out and proxy.requests == []


REAL_CODEX = __import__("shutil").which("codex")


@pytest.mark.skipif(REAL_CODEX is None, reason="本机没有 codex")
@pytest.mark.parametrize("extra, auth_extra", [
    ('env_key = ""', ""), ('experimental_bearer_token = ""', ""), ("requires_openai_auth = true", ""),
    ("", "timeout_ms = 12.5"), ("", "refresh_interval_ms = -1"), ('wire_api = "chat"', ""),
])
def test_configs_the_real_codex_refuses_are_blocked(tmp_path, monkeypatch, extra, auth_extra):
    """独审二十 A1/A2：真实 codex 拒绝加载的 provider 配置，预检也必须拦（不再自己抄校验规则）。"""
    home = tmp_path / "codex"
    home.mkdir()
    (tmp_path / "key.txt").write_text("k\n")
    wire = "" if "wire_api" in extra else 'wire_api = "responses"\n'
    (home / "config.toml").write_text(
        f'[model_providers.cliproxy-local]\nname = "x"\nbase_url = "http://127.0.0.1:9/v1"\n{wire}{extra}\n'  # DevSkim: ignore DS162092 有意使用本机回环（本地 CLIProxy / 测试假服务），非调试残留
        f'[model_providers.cliproxy-local.auth]\ncommand = "/bin/cat"\nargs = ["{tmp_path / "key.txt"}"]\n{auth_extra}\n')
    with pytest.raises(preflight.CredentialError, match="Codex 拒绝加载"):
        preflight.provider_key(home, preflight.Deadline(10), REAL_CODEX)


@pytest.mark.skipif(REAL_CODEX is None, reason="本机没有 codex")
def test_valid_auth_command_config_is_accepted_by_the_real_codex(tmp_path):
    home = tmp_path / "codex"
    home.mkdir()
    (tmp_path / "key.txt").write_text("k\n")
    (home / "config.toml").write_text(
        '[model_providers.cliproxy-local]\nname = "x"\nbase_url = "http://127.0.0.1:9/v1"\nwire_api = "responses"\n'  # DevSkim: ignore DS162092 有意使用本机回环（本地 CLIProxy / 测试假服务），非调试残留
        'requires_openai_auth = false\n'
        f'[model_providers.cliproxy-local.auth]\ncommand = "/bin/cat"\nargs = ["{tmp_path / "key.txt"}"]\n')
    assert preflight.provider_key(home, preflight.Deadline(10), REAL_CODEX) == ("k", "auth.command")


def test_fifo_config_cannot_stretch_past_the_deadline(env, capsys, tmp_path):
    """独审二十 C1：config.toml 是 FIFO（写端迟迟不来）时，凭据检查按时限失败，不越过 --deadline。"""
    import os as _os
    config = tmp_path / "codex/config.toml"
    config.unlink()
    _os.mkfifo(config)
    (tmp_path / "bin" / "codex").write_text(f"#!/bin/sh\ncat '{config}' >/dev/null\n")  # 真实 codex 读 FIFO 也会卡住
    start = time.monotonic()
    code, report, *_ = env(capsys=capsys, extra=("--deadline", "1"))
    assert code == 2 and "credential:codex-host" in failing(report) and time.monotonic() - start < 1.5


def test_late_legacy_log_within_deadline_still_lacks_trusted_evidence(env, capsys):
    """及时或迟写都不能修复文本格式缺少可信边界的问题。"""
    code, report, *_ = env(log_delay=2.4, capsys=capsys)
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES


def test_host_key_rejected_by_proxy_blocks(env, capsys, tmp_path):
    (tmp_path / "key.txt").write_text("revoked-key\n")
    code, report, *_ = env(capsys=capsys)
    assert code == 2 and {f"roundtrip:{KIMI}", f"roundtrip:{OPUS}"} <= failing(report)


def _auth_command(tmp_path, command: str, args: list[str], timeout_ms: int = 5000) -> None:
    (tmp_path / "codex/config.toml").write_text(
        '[model_providers.cliproxy-local]\n'
        f'[model_providers.cliproxy-local.auth]\ncommand = "{command}"\nargs = {json.dumps(args)}\ntimeout_ms = {timeout_ms}\n')


def test_credential_helper_respects_total_deadline(env, capsys, tmp_path):
    _auth_command(tmp_path, "/bin/sh", ["-c", "sleep 3; echo key"], timeout_ms=120000)
    start = time.monotonic()
    code, report, *_ = env(capsys=capsys, extra=("--deadline", "0.5"))
    assert time.monotonic() - start < 2 and code == 2


# ---------------- 密钥不外泄（全部保留） ----------------

def test_credential_helper_timeout_does_not_leak_its_arguments(env, capsys, tmp_path):
    _auth_command(tmp_path, "/bin/sh", ["-c", f"sleep 5 # {KEY}"], timeout_ms=200)
    code, report, out, _ = env(capsys=capsys)
    assert code == 2 and KEY not in out
    assert "未返回" in check(report, "credential:codex-host")["detail"]["error"]


def test_key_echoed_by_upstream_error_is_redacted(env, capsys):
    code, report, out, _ = env(status={OPUS: 400}, echo_auth=True, capsys=capsys)
    trip = check(report, f"roundtrip:{OPUS}")["detail"]
    # 上游正文不进报告：只有分类、长度和摘要
    assert code == 2 and KEY not in out and set(trip["error"]) == {"class", "length", "sha256_12"}


def test_key_crossing_the_truncation_point_leaves_no_prefix(env, capsys):
    """先截断后脱敏会留下 key 前缀。"""
    def body(auth: str) -> str:
        head = json.dumps({"error": {"message": ""}})[:-3]
        pad = 290 - len(head) - len("Bearer ")  # 让 key 从第 290 个字符开始，跨过 300 的截断点
        return head + "x" * pad + auth + ' tail"}}'
    assert body(f"Bearer {KEY}").index(KEY) == 290
    code, report, out, _ = env(status={OPUS: 400}, error_body=body, capsys=capsys)
    assert code == 2 and KEY[:8] not in out


def test_host_key_from_file_is_used_for_both_probes_and_never_printed(env, capsys, tmp_path):
    (tmp_path / "key.txt").write_text(OTHER_VALID + "\n")
    code, report, out, proxy = env(capsys=capsys)
    assert code == 2 and {r["auth"] for r in proxy.requests} == {f"Bearer {OTHER_VALID}"}
    assert OTHER_VALID not in out


def test_nested_keys_echoed_by_upstream_never_split_each_other(env, capsys, monkeypatch):
    """请求用短 key（宿主），错误正文却回显包含它的长 key（环境变量）；只按短 key 先脱敏会把长 key 拆开。"""
    monkeypatch.setenv("CLIPROXY_LOCAL_KEY", OTHER_VALID)
    body = lambda auth: json.dumps({"error": {"message": f"other credential {OTHER_VALID} rejected"}})  # noqa: E731
    code, report, out, _ = env(status={KIMI: 400}, error_body=body, capsys=capsys)
    assert code == 2 and KEY not in out and "outer-" not in out and "-tail" not in out


def test_key_with_inner_control_char_is_rejected_without_leaking(env, capsys, tmp_path):
    (tmp_path / "key.txt").write_text("abc\ndef-secret-tail")
    code, report, out, proxy = env(capsys=capsys)
    host = check(report, "credential:codex-host")
    assert code == 2 and not host["ok"] and "非可见 ASCII" in host["detail"]["error"]
    assert "def-secret-tail" not in out and proxy.requests == []


def test_key_with_surrounding_whitespace_is_stripped_like_a_header_value(env, capsys, tmp_path):
    (tmp_path / "key.txt").write_text(f"  {KEY}  \n\n")
    code, report, out, _ = env(capsys=capsys)
    assert code == 2 and KEY not in out


def test_short_valid_key_passes_in_a_healthy_environment(env, capsys, tmp_path):
    """7 字符的有效 key 在健康环境不能被误拦，也不能出现在输出里。"""
    (tmp_path / "key.txt").write_text(SHORT_VALID + "\n")
    code, report, out, proxy = env(capsys=capsys)
    assert code == 2 and len(proxy.requests) == 2 and SHORT_VALID not in out
    assert check(report, "credential:codex-host")["ok"]


@pytest.mark.parametrize("config", [b"\xff\xfe", b'[model_providers]\ncliproxy-local = 3\n',
                                    b'[model_providers.cliproxy-local]\n'
                                    b'experimental_bearer_token = ["local-test-key-must-not-leak"]\n'])
def test_broken_codex_config_never_crashes_the_report(env, capsys, tmp_path, config):
    (tmp_path / "codex/config.toml").write_bytes(config)
    code, report, out, _ = env(capsys=capsys)
    assert code == 2 and report["kind"] == "review-preflight" and KEY not in out


def test_structured_sse_error_never_reaches_the_report(monkeypatch):
    """SSE 错误体（含二次转义的 key）不抄进报告，只留分类与摘要。"""
    import io

    key = 'secret"key"12345'
    line = "data: " + json.dumps({"type": "error", "error": {"message": json.dumps({"e": f"invalid Bearer {key}"})}}) + "\n\n"

    class FakeResp(io.BytesIO):
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __enter__(self):
            return self

        def __exit__(self, *a):
            return False

    monkeypatch.setattr(preflight, "_open_http", lambda req, timeout=None: FakeResp(line.encode()))
    trip = preflight._round_trip_http(LOCAL, key, KIMI, "s", preflight.Deadline(30))
    out = json.dumps(preflight.sanitize(trip, [key]), ensure_ascii=True)
    assert "secret" not in out and "12345" not in out and trip["error"]["class"] == "auth"


@pytest.mark.parametrize("secrets, text", [
    (["subkey", "host-secret-subkey-99999"], "err host-secret-subkey-99999"),
    (['"secret-key-5'], 'bad "secret-key-5 end'),
    (["it's-a-secret-key"], str({"m": "it's-a-secret-key"})),
])
def test_sanitize_hides_every_form_and_keeps_valid_json(secrets, text):
    out = json.dumps(preflight.sanitize({"detail": text}, secrets), ensure_ascii=False)
    json.loads(out)
    assert all(s not in out for s in secrets)
    assert "host-secret-" not in out and "99999" not in out


def test_redact_drops_key_prefix_left_at_any_cut():
    key = "secret-key-" + "a" * 190
    text = (key * 20)[:4000]
    assert key[:20] not in preflight.redact(text, [key], 300)


def test_truncation_leaves_no_multi_char_key_prefix():
    key = "MySecretKey-must-not-leak"
    assert not preflight.redact("x" * 497 + key[:20], [key], limit=500).endswith("MyS")


def test_untruncated_protocol_fields_are_never_rewritten():
    """key 首尾两个字符碰巧与字段首尾重合时，未截断的协议字段不能被改写（#1742 调用方按字段匹配）。"""
    report = {"kind": "review-preflight", "checks": [{"name": "credential:codex-host", "class": "credential"}]}
    assert preflight.sanitize(report, ["st-valid-key-ending-re"]) == report


@pytest.mark.parametrize("raw", ["\x80-secret-tail-12345", "café-secret-key"])
def test_non_ascii_keys_are_rejected(raw):
    with pytest.raises(preflight.CredentialError):
        preflight._clean_key(raw, "env")


def test_short_and_escape_containing_keys_are_accepted_and_still_redacted():
    """正式 worker 不限长度与字符子集，预检也不能多拦；短 key 与含转义的 key 由脱敏覆盖。"""
    for raw in ("short7k", "abc", "secret-\\u00e9-12345", 'secret"quoted-1234'):
        assert preflight._clean_key(raw, "env") == raw
    escaped = "secret-\\u00e9-12345"
    decoded = json.loads(f'"{escaped}"')
    out = json.dumps(preflight.sanitize({"status": decoded, "short": "Bearer abc"}, [escaped, "abc"]), ensure_ascii=True)
    assert "secret-" not in out and "12345" not in out and "abc" not in out


def test_surrogate_key_is_redacted_in_replace_decoded_text():
    secret = "secret-\udcff-key-12345"
    text = b"secret-\xff-key-12345".decode("utf-8", "replace")
    out = json.dumps(preflight.sanitize({"detail": text}, [secret]), ensure_ascii=True)
    assert "secret-" not in out and "-key-12345" not in out


def test_usage_error_redacts_the_environment_key(capsys, monkeypatch):
    monkeypatch.setenv("CLIPROXY_LOCAL_KEY", "MySecretKey-must-not-leak")
    with pytest.raises(SystemExit):
        preflight.main(["--deadline", "MySecretKey-must-not-leak"])
    captured = capsys.readouterr()
    assert "MySecretKey" not in captured.out and "MySecretKey" not in captured.err


def test_output_is_ascii_json_even_with_surrogates(tmp_path, repo, capsys):
    root, base, head = repo
    code = preflight.main(["--source", str(root), "--base", base, "--head", head, "--merge-base", base,
                           "--checkout-root", str(tmp_path / "chk"), "--image", "img-\udcff",
                           "--proxy-url", LOCAL, "--codex-home", str(tmp_path), "--deadline", "1"])
    out = capsys.readouterr().out
    assert code == 2 and out.isascii()
    json.loads(out)


# ---------------- 用法 ----------------

@pytest.mark.parametrize("value", ["0", "-5", "61", "1e9", "nan"])
def test_out_of_range_deadline_is_a_usage_error(value, capsys):
    with pytest.raises(SystemExit) as exit_info:
        preflight.main(["--source", ".", "--base", "a", "--head", "b", "--merge-base", "a", "--checkout-root", ".",
                        "--deadline", value])
    assert exit_info.value.code == 3


@pytest.mark.parametrize("flag, value", [("--base", "--all"), ("--merge-base", "--max-count=0"), ("--head", "not-a-sha")])
def test_non_sha_arguments_are_usage_errors(flag, value, capsys):
    argv = ["--source", ".", "--base", "a" * 40, "--head", "b" * 40, "--merge-base", "a" * 40, "--checkout-root", "."]
    argv[argv.index(flag) + 1] = value
    with pytest.raises(SystemExit) as exit_info:
        preflight.main(argv)
    assert exit_info.value.code == 3


def test_usage_error_and_help_print_json(capsys):
    with pytest.raises(SystemExit) as exit_info:
        preflight.main(["--deadline", "0"])
    assert exit_info.value.code == 3 and "usage_error" in json.loads(capsys.readouterr().out)
    with pytest.raises(SystemExit) as exit_info:
        preflight.main(["--help"])
    assert exit_info.value.code == 0 and "usage" in json.loads(capsys.readouterr().out)


# ---------------- 独审（缩审查面后）----------------

def test_upstream_status_object_keyed_by_the_key_never_reaches_the_report(monkeypatch, capsys):
    """上游把 key 放进 response.status 字典的键里：status 只收字符串，报告的键也脱敏。"""
    import io

    key = "isolated-fake-host-key"
    event = {"type": "response.completed", "response": {"status": {key: "diagnostic"}}}

    class FakeResp(io.BytesIO):
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __enter__(self):
            return self

        def __exit__(self, *a):
            return False

    monkeypatch.setattr(preflight, "_open_http",
                        lambda req, timeout=None: FakeResp(("data: " + json.dumps(event) + "\n\n").encode()))
    trip = preflight._round_trip_http(LOCAL, key, KIMI, "s", preflight.Deadline(5))
    preflight._emit(trip, [key])
    assert key not in capsys.readouterr().out and trip["status"] == "other"


def test_sanitize_redacts_dict_keys_too():
    out = json.dumps(preflight.sanitize({"local-secret-key-1": {"inner-local-secret-key-1": 1}}, ["local-secret-key-1"]))
    assert "local-secret-key-1" not in out


def test_timed_out_docker_run_reports_cleanup_unconfirmed_even_if_rm_succeeds(tmp_path, repo):
    """杀掉 docker 客户端撤不回 daemon 已收的创建请求；rm -f 成功也不能报告无遗留。"""
    docker = '#!/bin/sh\n[ "$1" = rm ] && exit 0\nsleep 30\n'
    code, report, _ = _cli(tmp_path, repo, docker, "2")
    cleanup = next(c for c in report["checks"] if c["name"] == "probe_cleanup")
    assert code == 2 and any("daemon" in item for item in cleanup["detail"])


def test_container_created_by_the_daemon_after_a_failed_client_and_rm_is_reported(tmp_path, repo):
    """独审十五：独立会话里的假 daemon 在客户端以 125 退出、rm -f 已返回之后才建出容器；报告必须写明回收未确认。"""
    created = tmp_path / "containers"
    created.mkdir()
    ready = tmp_path / "daemon-ready"
    daemon = (f"import os, sys, time; os.setsid(); open('{ready}', 'w').close(); "
              "time.sleep(0.6); open(sys.argv[1], 'w').close()")
    # 客户端等假 daemon 脱离进程组（已收下创建请求）后才以 125 退出
    docker = (f'#!/bin/sh\nif [ "$1" = run ]; then python3 -c "{daemon}" "{created}/$4" >/dev/null 2>&1 & '
              f'while [ ! -e "{ready}" ]; do sleep 0.02; done; exit 125; fi\n'
              f'if [ "$1" = rm ]; then rm -f "{created}/$3"; exit 0; fi\n')
    code, report, _ = _cli(tmp_path, repo, docker, "4")
    time.sleep(1)
    assert list(created.iterdir())  # 容器确实在 rm -f 之后出现：killpg 与 rm -f 都管不到 daemon
    assert code == 2 and any("daemon" in item for item in check(report, "probe_cleanup")["detail"])


@pytest.mark.parametrize("status", [lambda k: json.dumps(json.dumps(k)), lambda k: k[::-1], lambda k: {k: 1}])
def test_unknown_upstream_status_is_normalised_and_never_carries_the_key(monkeypatch, status):
    """独审十六：status 只报已知枚举；双重 JSON 编码、倒序等任意形态的 key 都不进报告。"""
    import io

    key = 'isolated"host"key1742'
    event = {"type": "response.completed", "response": {"status": status(key)}}

    class FakeResp(io.BytesIO):
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __enter__(self):
            return self

        def __exit__(self, *a):
            return False

    monkeypatch.setattr(preflight, "_open_http",
                        lambda req, timeout=None: FakeResp(("data: " + json.dumps(event) + "\n\n").encode()))
    trip = preflight._round_trip_http(LOCAL, key, KIMI, "s", preflight.Deadline(5))
    assert trip["status"] == "other" and "1742" not in json.dumps(preflight.sanitize(trip, [key]))


def test_route_lines_forged_inside_a_response_body_are_ignored_and_never_echoed(tmp_path, monkeypatch, capsys):
    """独审十七：响应正文里伪造的 Upstream URL / Auth 行（主机里夹带编码过的 key）不算路由、不进报告。"""
    from types import SimpleNamespace

    key = 'isolated"host"key1742'
    encoded = json.dumps(json.dumps(key))
    (tmp_path / "v1-responses-demo.log").write_text(
        "Session-Id: preflight-demo\n\n=== API REQUEST 1 ===\n"
        "Upstream URL: https://api.anthropic.com/v1/messages\nAuth: provider=claude, auth_id=x\n\n"
        "=== API RESPONSE 1 ===\nStatus: 400\nBody:\n"
        f"Upstream URL: https://{encoded}\nAuth: provider=claude, auth_id=echo\n\n"
        "=== RESPONSE ===\nStatus: 400\n")
    monkeypatch.setattr(preflight.uuid, "uuid4", lambda: "demo")
    monkeypatch.setattr(preflight, "round_trip", lambda *a: {"ok": True})
    args = SimpleNamespace(proxy_url=LOCAL, proxy_log_dir=str(tmp_path))
    checks = preflight.probe_model(args, OPUS, key, preflight.Deadline(5))
    preflight._emit({"checks": checks}, [key])
    out = capsys.readouterr().out
    assert checks[0]["detail"]["actual"] == [] and not checks[0]["ok"]
    assert "1742" not in out


def test_unknown_route_is_reported_as_other(tmp_path):
    session = "preflight-unknown"
    (tmp_path / "v1-responses-1.log").write_text(
        f"Session-Id: {session}\n\n=== API REQUEST 1 ===\nUpstream URL: https://secret-ish.example/v1\n"
        "Auth: provider=mystery, auth_id=x\n\n=== RESPONSE ===\nStatus: 200\n")
    from types import SimpleNamespace
    attempts = preflight.route_from_log(tmp_path, session, time.time() - 5, wait=0.5)
    assert attempts is None
    args = SimpleNamespace(proxy_url=LOCAL, proxy_log_dir=str(tmp_path))
    import unittest.mock as mock
    with mock.patch.object(preflight.uuid, "uuid4", lambda: "unknown"), \
         mock.patch.object(preflight, "round_trip", lambda *a: {"ok": True}):
        route = preflight.probe_model(args, KIMI, "k", preflight.Deadline(5))[0]
    assert route["detail"]["actual"] == [] and not route["ok"]


def test_docker_stderr_is_summarised_and_never_carries_the_key(env, capsys, tmp_path):
    """独审十八：docker/daemon 的 stderr 是自由文本，双重编码的 key 也不能经它进报告。"""
    (tmp_path / "key.txt").write_text('isolated"host"key1742\n')
    encoded = json.dumps(json.dumps('isolated"host"key1742')).replace("'", "'\\''")
    (tmp_path / "bin" / "docker").write_text(f"#!/bin/sh\n[ \"$1\" = rm ] && exit 0\necho 'daemon diagnostic: {encoded}' >&2\nexit 125\n")
    code, report, out, _ = env(capsys=capsys)
    stderr = check(report, "checkout_root_container_mount")["detail"]["stderr"]
    assert code == 2 and set(stderr) == {"class", "length", "sha256_12"} and "1742" not in out


@pytest.mark.parametrize("env_key", ['sk-\\"double\\"-1742', "TokenSecret1742abc"])
def test_env_key_misfilled_with_the_key_itself_is_not_echoed(env, capsys, tmp_path, env_key):
    """env_key 误填成 key 本身时，错误信息不回显它——含符合变量名语法的 key（正式 a2 Sol P2）。"""
    (tmp_path / "codex/config.toml").write_text(f'[model_providers.cliproxy-local]\nenv_key = "{env_key}"\n')
    code, report, out, _ = env(capsys=capsys)
    assert code == 2 and "1742" not in out
    assert "Missing environment variable" in check(report, "credential:codex-host")["detail"]["error"]


def test_auth_command_sees_the_checked_codex_home(env, capsys, tmp_path, monkeypatch):
    """独审二十一 B-1：helper 按 $CODEX_HOME 找 key 时，--codex-home 覆盖也要生效（与 codex 校验同一环境）。"""
    monkeypatch.delenv("CODEX_HOME", raising=False)
    (tmp_path / "codex/key.txt").write_text(KEY + "\n")
    (tmp_path / "codex/config.toml").write_text(
        '[model_providers.cliproxy-local]\n'
        '[model_providers.cliproxy-local.auth]\ncommand = "/bin/sh"\nargs = ["-c", "cat \\"$CODEX_HOME/key.txt\\""]\n')
    code, report, *_ = env(capsys=capsys)
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES


def test_slow_but_successful_round_trip_within_the_work_deadline_passes(monkeypatch):
    """独审二十一 B-2：往返只受总工作时限约束；比旧的固定 45 秒更慢但在时限内完成的往返不误报。"""
    import io

    seen = {}

    class FakeResp(io.BytesIO):
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __enter__(self):
            return self

        def __exit__(self, *a):
            return False

    def urlopen(req, timeout=None):
        seen["timeout"] = timeout
        return FakeResp(b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n')

    monkeypatch.setattr(preflight, "_open_http", urlopen)
    trip = preflight._round_trip_http(LOCAL, KEY, KIMI, "s", preflight.Deadline(60))
    assert trip["ok"] and seen["timeout"] > 50


def test_every_subprocess_wait_comes_from_the_deadline_alone(tmp_path, monkeypatch):
    """独审二十二 B-3：docker run、docker rm、codex 校验都不能有低于剩余时限的固定上限（旧实现 30/5/10 秒）。"""
    from types import SimpleNamespace
    seen = {}

    def record(cmd, timeout, **kwargs):
        seen[cmd[1] if cmd[0] != "/bin/cat" else "helper"] = timeout
        out = b"k\n" if cmd[0] == "/bin/cat" else b""
        return subprocess.CompletedProcess(cmd, 0, out, b"")

    monkeypatch.setattr(preflight, "run_bounded", record)
    deadline = preflight.Deadline(60)
    preflight.check_mount(SimpleNamespace(checkout_root=str(tmp_path / "chk"), image="img"), deadline)
    home = tmp_path / "codex"
    home.mkdir()
    (home / "config.toml").write_text('[model_providers.cliproxy-local]\n[model_providers.cliproxy-local.auth]\n'
                                      'command = "/bin/cat"\nargs = ["k"]\ntimeout_ms = 120000\n')
    preflight.provider_key(home, deadline, "codex")
    assert seen["run"] > 50 and seen["rm"] > 50 and seen["features"] > 50 and seen["helper"] > 50



def test_mount_probe_runs_as_the_host_user_like_review_containers(env, capsys, tmp_path):
    """正式审阅 1（Sol）：探针目录是 0700，必须像正式审阅容器一样以宿主 uid:gid 运行，否则镜像用户不同时误拦。"""
    import os
    calls = tmp_path / "docker-calls"
    docker = tmp_path / "bin" / "docker"
    docker.write_text(docker.read_text().replace("#!/bin/sh\n", f'#!/bin/sh\necho "$@" >> {calls}\n', 1))
    code, report, *_ = env(capsys=capsys)
    run = next(line for line in calls.read_text().splitlines() if line.startswith("run "))
    assert code == 2 and f"--user {os.getuid()}:{os.getgid()}" in run


# ---------------- 正式审查 a4 Sol P2：key 与报告字段名、枚举值重合 ----------------

def _walk(value, fields, enums, field=None):
    if isinstance(value, dict):
        for k, v in value.items():
            fields.add(k)
            _walk(v, fields, enums, k)
    elif isinstance(value, list):
        for v in value:
            _walk(v, fields, enums, field)
    elif isinstance(value, str) and field in ("name", "class", "kind", "status", "terminal", "actual", "expected", "source"):
        enums.add(value)


@pytest.mark.parametrize("key", PROTOCOL_LIKE_KEYS)
def test_key_equal_to_a_protocol_token_does_not_rewrite_the_report(env, capsys, tmp_path, key):
    """合法 key 是「ok」「ready」等时，脱敏不能改写报告的字段名与枚举，否则调用方读不到结论。"""
    code, baseline, *_ = env(capsys=capsys)
    (tmp_path / "key.txt").write_text(key + "\n")
    code, report, _, proxy = env(capsys=capsys)
    assert code == 2 and {r["auth"] for r in proxy.requests} == {f"Bearer {key}"}
    assert report["ready"] is False and failing(report) == LEGACY_ROUTE_FAILURES
    fields, enums, base_fields, base_enums = set(), set(), set(), set()
    _walk(report, fields, enums)
    _walk(baseline, base_fields, base_enums)
    assert (fields, enums) == (base_fields, base_enums)


def test_every_report_field_and_enum_is_in_the_protocol_vocabulary(env, capsys, monkeypatch):
    """新增报告字段或枚举必须登记进协议词表，否则 key 与它重合时会被脱敏改写。"""
    reports = [env(capsys=capsys)[1],
               env(routes={**OFFICIAL, OPUS: ANTIGRAVITY}, status={OPUS: 400}, capsys=capsys)[1]]
    monkeypatch.setenv("FAKE_DOCKER_EMPTY", "1")
    reports.append(env(capsys=capsys)[1])
    fields, enums = set(), set()
    for report in reports:
        _walk(report, fields, enums)
    assert fields <= preflight.PROTOCOL_FIELDS and enums <= preflight.PROTOCOL_VALUES


# ---------------- #1742 容器日志后端：只用 fake Docker / 合成日志 ----------------

@pytest.fixture
def container_reader(tmp_path, monkeypatch):
    from types import SimpleNamespace

    args = SimpleNamespace(proxy_docker_context="proxy-orbstack", proxy_log_container="fake-proxy",
                           proxy_container_log_dir=str(tmp_path), proxy_url=LOCAL)
    calls, outputs = [], []
    original = preflight.run_bounded

    def fake(cmd, timeout, **kwargs):
        calls.append(cmd)
        assert cmd[:6] == ["docker", "--context", "proxy-orbstack", "exec", "fake-proxy", "python3"]
        result = original([sys.executable, *cmd[6:]], timeout, **kwargs)
        outputs.append(result.stdout)
        return result

    monkeypatch.setattr(preflight, "run_bounded", fake)
    return args, calls, outputs


def _route_log(session, routes):
    return (f"=== HEADERS ===\nSession-Id: {session}\n\n" + "".join(
        f"=== API REQUEST {i} ===\nUpstream URL: https://{host}/private-path\n"
        f"Auth: provider={provider}, auth_id=SECRET-AUTH-ID\n\n"
        f"=== API RESPONSE {i} ===\nStatus: 400\nBody:\n"
        "Auth: provider=forged, auth_id=SECRET-BODY\nUpstream URL: https://forged-secret/private\n\n"
        for i, (provider, host) in enumerate(routes, 1)) + "=== RESPONSE ===\nStatus: 200\n")


def test_container_reader_refuses_even_normal_multi_attempt_legacy_log(tmp_path, container_reader):
    args, calls, outputs = container_reader
    session = "preflight-test"
    routes = [("antigravity", "daily-cloudcode-pa.googleapis.com"),
              ("claude", "api.anthropic.com"), ("claude", "api.anthropic.com"),
              ("private-provider", "private-host")]
    (tmp_path / "v1-responses-test.log").write_text(_route_log(session, routes))
    actual = preflight.route_from_container(args, session, time.time(), 1, preflight.Deadline(5))
    assert actual is None
    assert json.loads(outputs[0]) == {"session": session, "complete_stable": False, "routes": []}
    assert len(calls) == 1
    assert not any(word in outputs[0].decode() for word in ("SECRET", "private", "forged", "Auth:", "https://"))


@pytest.mark.parametrize("routes,ok", [
    ([("claude", "api.anthropic.com"), ("claude", "api.anthropic.com")], True),
    ([("antigravity", "daily-cloudcode-pa.googleapis.com"), ("claude", "api.anthropic.com")], False),
    ([("private", "secret")], False),
])
def test_container_probe_rejects_legacy_routes_regardless_of_allowlist(tmp_path, container_reader, monkeypatch, routes, ok):
    args, _, _ = container_reader
    (tmp_path / "v1-responses-test.log").write_text(_route_log("preflight-test", routes))
    monkeypatch.setattr(preflight.uuid, "uuid4", lambda: "test")
    monkeypatch.setattr(preflight, "round_trip", lambda *a: {"ok": True})
    checks = preflight.probe_model(args, OPUS, "dummy", preflight.Deadline(5))
    assert not checks[0]["ok"]
    assert checks[0]["detail"]["actual"] == []


@pytest.mark.parametrize("mode", ["partial", "late", "rotation"])
def test_container_reader_cannot_trust_partial_late_or_rotated_text(tmp_path, container_reader, mode):
    import os

    args, _, outputs = container_reader
    path = tmp_path / "v1-responses-test.log"
    text = _route_log("preflight-test", [("claude", "api.anthropic.com")])
    if mode == "partial":
        path.write_text(text[:text.index("ude, auth_id")])
    elif mode == "rotation":
        path.write_text("unrelated")

    def finish():
        replacement = tmp_path / "new-log"
        replacement.write_text(text)
        os.replace(replacement, path)

    timer = threading.Timer(0.2, finish)
    timer.start()
    try:
        assert preflight.route_from_container(args, "preflight-test", time.time(), 1,
                                               preflight.Deadline(5)) is None
    finally:
        timer.join()
    assert json.loads(outputs[0])["complete_stable"] is False


@pytest.mark.parametrize("kind", ["old", "other-session", "incomplete", "symlink", "fifo"])
def test_container_reader_never_proves_unusable_log(tmp_path, container_reader, kind):
    import os

    args, _, _ = container_reader
    path = tmp_path / "v1-responses-test.log"
    text = _route_log("preflight-test-other" if kind == "other-session" else "preflight-test",
                      [("claude", "api.anthropic.com")])
    if kind == "symlink":
        source = tmp_path / "source"
        source.write_text(text)
        path.symlink_to(source)
    elif kind == "fifo":
        os.mkfifo(path)
    else:
        path.write_text(text.split("=== RESPONSE ===")[0] if kind == "incomplete" else text)
        if kind == "old":
            os.utime(path, (1, 1))
    assert preflight.route_from_container(args, "preflight-test", time.time(), 0.2,
                                           preflight.Deadline(5)) is None


@pytest.mark.parametrize("failure", ["rc", "stderr", "garbage", "extra", "session", "state", "route", "timeout", "missing"])
def test_container_protocol_failures_are_closed_and_not_echoed(container_reader, monkeypatch, capsys, failure):
    args, _, _ = container_reader
    payload = {"session": "preflight-test", "complete_stable": True, "routes": ["claude@api.anthropic.com"]}
    rc, stderr = 0, b""
    if failure == "rc":
        rc = 1
    elif failure == "stderr":
        stderr = b"SECRET STDERR"
    elif failure == "extra":
        payload["SECRET"] = "SECRET VALUE"
    elif failure == "session":
        payload["session"] = "SECRET SESSION"
    elif failure == "state":
        payload["complete_stable"] = "SECRET STATE"
    elif failure == "route":
        payload["routes"] = ["SECRET ROUTE"]

    def fake(cmd, timeout, **kwargs):
        if failure == "timeout":
            raise subprocess.TimeoutExpired(cmd, timeout, output=b"SECRET OUT", stderr=b"SECRET ERR")
        if failure == "missing":
            raise OSError("SECRET ERROR")
        return subprocess.CompletedProcess(cmd, rc, b"SECRET OUT" if failure == "garbage" else json.dumps(payload).encode(), stderr)

    monkeypatch.setattr(preflight, "run_bounded", fake)
    monkeypatch.setattr(preflight.uuid, "uuid4", lambda: "test")
    monkeypatch.setattr(preflight, "round_trip", lambda *a: {"ok": True})
    result = preflight.probe_model(args, OPUS, "dummy", preflight.Deadline(5))
    preflight._emit({"checks": result})
    assert "SECRET" not in capsys.readouterr().out
    assert not result[0]["ok"] and not result[0]["detail"]["log_found"]


def test_proxy_and_review_contexts_are_independent(env, tmp_path, capsys):
    # 真 CLI 参数经过假 Docker，再执行同一容器解析器；没有真实 daemon。
    docker = tmp_path / "bin" / "docker"
    docker.write_text(f'''#!{sys.executable}
import os, sys, json
args = sys.argv[1:]
with open({str(tmp_path / 'commands.jsonl')!r}, 'a') as f:
    f.write(json.dumps(args[:4]) + '\\n')
assert args[:1] == ['--context']
context, args = args[1], args[2:]
if args[0] == 'exec':
    assert context == 'proxy-orbstack' and args[1:3] == ['fake-proxy', 'python3']
    os.execv({sys.executable!r}, [{sys.executable!r}, *args[3:]])
assert context == 'review-colima'
if args[0] == 'rm':
    sys.exit(0)
assert args[0] == 'run'
src = next(x for x in args if x.startswith('type=bind,src=')).split('src=', 1)[1].split(',dst=')[0]
print(open(src + args[-1].removeprefix('/checkouts')).read(), end='')
''')
    # env 的既有 --proxy-log-dir 与 container 开关互斥；通过其内部 main 参数适配 fake。
    original = preflight.main
    def container_main(argv):
        i = argv.index("--proxy-log-dir")
        argv = argv[:i] + argv[i + 2:]
        return original(argv)
    import unittest.mock as mock
    with mock.patch.object(preflight, "main", container_main):
        code, report, *_ = env(capsys=capsys, extra=(
            "--proxy-log-container", "fake-proxy", "--proxy-docker-context", "proxy-orbstack",
            "--proxy-container-log-dir", str(tmp_path / "logs"), "--review-docker-context", "review-colima"))
    assert code == 2 and failing(report) == LEGACY_ROUTE_FAILURES
    calls = [json.loads(line) for line in (tmp_path / "commands.jsonl").read_text().splitlines()]
    assert sum(c[:3] == ["--context", "proxy-orbstack", "exec"] for c in calls) == 2
    assert any(c[:3] == ["--context", "review-colima", "rm"] for c in calls)
    assert any(c[:3] == ["--context", "review-colima", "run"] for c in calls)


def test_container_helper_exits_even_when_client_is_gone(tmp_path):
    # 不通过 run_bounded 杀 helper：证明容器端有自己的期限，延迟启动亦无读取。
    source = preflight._LOG_READER.read_text()
    for expires in (time.time() + 0.15, time.time() - 1):
        start = time.monotonic()
        result = subprocess.run([sys.executable, "-I", "-c", source, str(tmp_path), "preflight-test",
                                 str(time.time()), str(expires), "0.2", "[]"], capture_output=True, timeout=2)
        assert not result.stderr
        if expires > time.time():
            assert result.returncode == 0
            assert json.loads(result.stdout) == {"session": "preflight-test", "complete_stable": False, "routes": []}
        else:
            assert result.returncode == 2 and not result.stdout
        assert time.monotonic() - start < 1


def test_container_read_respects_exhausted_deadline(container_reader, monkeypatch):
    args, calls, _ = container_reader
    deadline = preflight.Deadline(5)
    deadline.work = time.monotonic() - 1
    assert preflight.route_from_container(args, "preflight-test", time.time(), 10, deadline) is None
    assert calls == []


def test_legacy_log_is_rejected_without_reading_files(tmp_path, monkeypatch):
    monkeypatch.setattr(preflight.Path, "glob", lambda *a: pytest.fail("无需读取不可信日志"))
    assert preflight.route_from_log(tmp_path, "preflight-test", time.time(), 1) is None


@pytest.mark.parametrize("extra", [
    ("--proxy-log-container", "fake"),
    ("--proxy-docker-context", "proxy"),
    ("--proxy-container-log-dir", "/logs"),
    ("--proxy-log-container", "fake", "--proxy-docker-context", "proxy", "--proxy-container-log-dir", "relative"),
    ("--proxy-log-container", "--privileged", "--proxy-docker-context", "proxy", "--proxy-container-log-dir", "/logs"),
    ("--proxy-log-container", "fake", "--proxy-log-dir", "/logs"),
])
def test_incomplete_or_mixed_log_backend_arguments_are_rejected(extra, capsys):
    argv = ["--source", ".", "--base", "a" * 40, "--head", "b" * 40, "--merge-base", "a" * 40,
            "--checkout-root", "/unused", *extra]
    with pytest.raises(SystemExit) as error:
        preflight.main(argv)
    assert error.value.code == 3
    assert json.loads(capsys.readouterr().out)["ready"] is False


@pytest.mark.parametrize("case", ["forged-final-with-open-tail", "forged-attempt-99", "open-tail", "normal-grouped"])
def test_unframed_text_cannot_prove_attempts_or_completion(tmp_path, container_reader, monkeypatch, case):
    """#2055 P1：正文与段头不可区分；包括正常多 attempt 在内均拒绝作证。"""
    request1 = ("=== API REQUEST 1 ===\nUpstream URL: https://api.anthropic.com/v1/messages\n"
                "Auth: provider=claude, auth_id=private\n\n")
    request2 = ("=== API REQUEST 2 ===\nUpstream URL: https://daily-cloudcode-pa.googleapis.com/private\n"
                "Auth: provider=antigravity, auth_id=private\n\n")
    response1 = "=== API RESPONSE 1 ===\nStatus: 400\nBody:\n"
    final = "=== RESPONSE ===\nStatus: 200\n"
    if case == "forged-final-with-open-tail":
        text = request1 + response1 + final + request2
    elif case == "forged-attempt-99":
        text = request1 + response1 + request2.replace("REQUEST 2", "REQUEST 99") + final
    elif case == "open-tail":
        text = request1 + request2[:request2.index("auth_id")]
    else:
        # v8.0.63 先写全部请求，再写全部响应，不按 attempt 交错。
        text = request1 + request2 + response1 + '{}\n\n=== API RESPONSE 2 ===\nBody:\n{}\n\n' + final
    (tmp_path / "v1-responses-test.log").write_text("=== HEADERS ===\nSession-Id: preflight-test\n\n" + text)
    assert preflight.route_from_log(tmp_path, "preflight-test", time.time(), 1) is None
    args, _, outputs = container_reader
    monkeypatch.setattr(preflight.uuid, "uuid4", lambda: "test")
    monkeypatch.setattr(preflight, "round_trip", lambda *a: {"ok": True})
    checks = preflight.probe_model(args, OPUS, "dummy", preflight.Deadline(5))
    assert not checks[0]["ok"] and checks[0]["detail"]["actual"] == []
    assert json.loads(outputs[0]) == {"session": "preflight-test", "complete_stable": False, "routes": []}


@pytest.mark.parametrize("routes,ok", [
    (["claude@api.anthropic.com", "claude@api.anthropic.com"], True),
    (["claude@api.anthropic.com", "antigravity@daily-cloudcode-pa.googleapis.com"], False),
    (["other", "claude@api.anthropic.com"], False),
])
def test_container_protocol_allowlist_still_checks_every_attempt(container_reader, monkeypatch, routes, ok):
    """仅测试宿主协议消费端；fake 证明不代表现有文本日志能生成可信证明。"""
    args, _, _ = container_reader
    def fake(cmd, timeout, **kwargs):
        payload = {"session": "preflight-test", "complete_stable": True, "routes": routes}
        return subprocess.CompletedProcess(cmd, 0, json.dumps(payload).encode(), b"")
    monkeypatch.setattr(preflight, "run_bounded", fake)
    monkeypatch.setattr(preflight.uuid, "uuid4", lambda: "test")
    monkeypatch.setattr(preflight, "round_trip", lambda *a: {"ok": True})
    check = preflight.probe_model(args, OPUS, "dummy", preflight.Deadline(5))[0]
    assert check["ok"] is ok and check["detail"]["actual"] == routes


RECEIPT_SESSION = "preflight-12345678-1234-4234-8234-123456789abc"


def _receipt(tmp_path, routes=None, **changes):
    now = time.time_ns()
    payload = {"schema": "cliproxy-preflight-v1", "session": RECEIPT_SESSION,
               "started_ns": now - 1_000_000, "finished_ns": now, "complete": True,
               "routes": routes if routes is not None else ["claude@api.anthropic.com", "claude@api.anthropic.com"]}
    payload.update(changes)
    os.chmod(tmp_path, 0o700)
    directory = tmp_path / RECEIPT_SESSION
    directory.mkdir(exist_ok=True, mode=0o700)
    os.chmod(directory, 0o700)
    path = directory / "receipt.json"
    path.write_text(json.dumps(payload))
    os.chmod(path, 0o600)
    return path


def test_receipt_ordered_retries_and_legacy_separation(tmp_path):
    _receipt(tmp_path)
    expected = [("claude", "api.anthropic.com")] * 2
    assert preflight._log_module.route_from_receipt(tmp_path, RECEIPT_SESSION, time.time() - 1, 0) == expected
    assert preflight.route_from_log(tmp_path, RECEIPT_SESSION, time.time() - 1, 0) is None
    assert preflight.route_from_host_receipt(str(tmp_path), RECEIPT_SESSION, time.time() - 1, 1, preflight.Deadline(3)) == expected


@pytest.mark.parametrize("change", [
    {"complete": False}, {"complete": 1}, {"schema": "unknown"}, {"session": "another"},
    {"started_ns": True}, {"finished_ns": time.time_ns() + 10**12}, {"started_ns": 1},
    {"routes": []}, {"routes": ["claude@api.anthropic.com"] * 65},
    {"routes": ["secret@example.invalid/private"]}, {"auth_id": "secret"},
])
def test_receipt_invalid_protocol_fails_closed(tmp_path, change):
    _receipt(tmp_path, **change)
    assert preflight._log_module.route_from_receipt(tmp_path, RECEIPT_SESSION, time.time() - 1, 0) is None


def test_receipt_other_is_enumeration_only(tmp_path):
    _receipt(tmp_path, routes=["claude@api.anthropic.com", "other"])
    assert preflight._log_module.route_from_receipt(tmp_path, RECEIPT_SESSION, time.time() - 1, 0) == [
        ("claude", "api.anthropic.com"), ("other", "other")]


def test_receipt_partial_rotation_and_delayed_publish(tmp_path):
    directory = tmp_path / RECEIPT_SESSION
    directory.mkdir()
    pending = directory / "pending"
    pending.write_text('{"complete":true,')
    assert preflight._log_module.route_from_receipt(tmp_path, RECEIPT_SESSION, time.time() - 1, 0) is None
    # 原子 rename 才可见；迟到但在期限内的完整发布可以通过。
    path = _receipt(tmp_path)
    data = path.read_bytes()
    path.unlink()
    pending.write_bytes(data)
    os.chmod(pending, 0o600)
    timer = threading.Timer(0.03, lambda: pending.rename(path))
    timer.start()
    try:
        assert len(preflight._log_module.route_from_receipt(tmp_path, RECEIPT_SESSION, time.time() - 1, 0.5)) == 2
    finally:
        timer.join()
    path.write_text('{"complete":true,')
    assert preflight._log_module.route_from_receipt(tmp_path, RECEIPT_SESSION, time.time() - 1, 0) is None


def test_receipt_symlink_fifo_duplicate_fields_and_free_text(tmp_path):
    path = _receipt(tmp_path)
    valid = path.read_text()
    path.write_text(valid[:-1] + ',"complete":true}')
    assert preflight._log_module.route_from_receipt(tmp_path, RECEIPT_SESSION, time.time() - 1, 0) is None
    path.unlink()
    os.mkfifo(path)
    assert preflight._log_module.route_from_receipt(tmp_path, RECEIPT_SESSION, time.time() - 1, 0) is None
    path.unlink()
    target = tmp_path / "secret"
    target.write_text("=== RESPONSE ===\n=== API REQUEST 99 ===\nauth_id=secret")
    path.symlink_to(target)
    assert preflight._log_module.route_from_receipt(tmp_path, RECEIPT_SESSION, time.time() - 1, 0) is None


def test_generated_go_receipts_consumed_by_python():
    root = os.environ.get("CLIPROXY_OFFLINE_RECEIPTS")
    if not root:
        pytest.skip("需要 cliproxy/build.py 导出的离线生产者收据")
    root = Path(root)
    expected = {"success": [("claude", "api.anthropic.com")] * 2,
                "other": [("claude", "api.anthropic.com"), ("other", "other")],
                "native-kimi": [("kimi", "api.kimi.com")] * 2,
                "native-claude": [("claude", "api.anthropic.com")] * 2,
                "native-claude-eof": [("claude", "api.anthropic.com")] * 2}
    for name, routes in expected.items():
        payload = json.loads((root / name / RECEIPT_SESSION / "receipt.json").read_text())
        since = payload["started_ns"] / 1e9
        assert preflight.route_from_host_receipt(str(root / name), RECEIPT_SESSION, since, 1, preflight.Deadline(3)) == routes
    for name in ("unfinished", "forgery-tail", "native-claude-disconnect"):
        assert preflight.route_from_host_receipt(str(root / name), RECEIPT_SESSION, time.time(), 0.1, preflight.Deadline(3)) is None
    # Verify actual SSE emitted by Go native Kimi & Claude /v1/responses paths passes strict terminal validation.
    import socket
    for name, model in (("native-kimi", KIMI), ("native-claude", OPUS), ("native-claude-eof", OPUS)):
        sse_bytes = (root / name / RECEIPT_SESSION / "sse.txt").read_bytes()
        raw_resp = (
            b"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\n"
            + f"Content-Length: {len(sse_bytes)}\r\nConnection: close\r\n\r\n".encode("ascii")
            + sse_bytes
        )
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind(("127.0.0.1", 0))  # DevSkim: ignore DS162092 离线跨语言原生 SSE 兼容性回归
        srv.listen(1)
        port = srv.getsockname()[1]

        def _serve(s=srv, payload=raw_resp):
            try:
                conn, _ = s.accept()
                try:
                    conn.settimeout(2)
                    buf = b""
                    while b"\r\n\r\n" not in buf:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        buf += chunk
                    head, _, rest = buf.partition(b"\r\n\r\n")
                    req_cl = 0
                    for hl in head.split(b"\r\n")[1:]:
                        hn, _, hv = hl.partition(b":")
                        if hn.strip().lower() == b"content-length":
                            req_cl = int(hv.strip())
                            break
                    while len(rest) < req_cl:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        rest += chunk
                    conn.sendall(payload)
                    conn.shutdown(socket.SHUT_WR)
                except OSError:
                    pass
                finally:
                    conn.close()
            finally:
                s.close()

        th = threading.Thread(target=_serve, daemon=True)
        th.start()
        res = preflight._round_trip_http(
            f"http://127.0.0.1:{port}",  # DevSkim: ignore DS162092 离线跨语言原生 SSE 兼容性回归
            KEY,
            model,
            f"preflight-native-sse-{name}",
            preflight.Deadline(3),
        )
        th.join(timeout=3)
        assert res["ok"] is True, (name, res)


@pytest.mark.parametrize("failure", [None, "read", "timeout", "text"])
def test_receipt_container_backend_is_explicit_and_bounded(tmp_path, monkeypatch, failure):
    from types import SimpleNamespace

    _receipt(tmp_path)
    args = SimpleNamespace(proxy_docker_context="proxy-orbstack", proxy_receipt_container="fake-proxy",
                           proxy_container_receipt_dir=str(tmp_path))
    original = preflight.run_bounded
    calls = []

    def fake(cmd, timeout, **kwargs):
        calls.append(cmd)
        assert cmd[:6] == ["docker", "--context", "proxy-orbstack", "exec", "fake-proxy", "python3"]
        assert "--receipt" in cmd
        assert timeout <= 1
        if failure == "timeout":
            raise subprocess.TimeoutExpired(cmd, timeout)
        if failure == "read":
            return subprocess.CompletedProcess(cmd, 1, b"auth_id=SECRET", b"private/path")
        if failure == "text":
            return subprocess.CompletedProcess(cmd, 0, b"arbitrary SECRET stdout", b"")
        return original([sys.executable, *cmd[6:]], timeout, **kwargs)

    monkeypatch.setattr(preflight, "run_bounded", fake)
    actual = preflight.route_from_container(args, RECEIPT_SESSION, time.time() - 1, 1, preflight.Deadline(4))
    assert actual == ([("claude", "api.anthropic.com")] * 2 if failure is None else None)
    assert len(calls) == 1


@pytest.mark.parametrize("routes,ok", [
    (["claude@api.anthropic.com", "claude@api.anthropic.com"], True),
    (["claude@api.anthropic.com", "antigravity@daily-cloudcode-pa.googleapis.com"], False),
    (["other", "claude@api.anthropic.com"], False),
])
def test_receipt_probe_checks_every_attempt(tmp_path, monkeypatch, routes, ok):
    from types import SimpleNamespace

    _receipt(tmp_path, routes=routes)
    monkeypatch.setattr(preflight.uuid, "uuid4", lambda: RECEIPT_SESSION.removeprefix("preflight-"))
    monkeypatch.setattr(preflight, "round_trip", lambda *a: {"ok": True})
    args = SimpleNamespace(proxy_receipt_dir=str(tmp_path), proxy_url=LOCAL)
    checks = preflight.probe_model(args, OPUS, "offline", preflight.Deadline(4))
    assert checks[0]["ok"] is ok
    assert checks[0]["detail"]["actual"] == routes


@pytest.mark.parametrize("phase", ("headers", "error", "success"))
@pytest.mark.parametrize("mount_error", (False, True))
@pytest.mark.parametrize("start_error", (False, True))
def test_run_checks_reaps_http_workers_and_closes_connections(monkeypatch, phase, mount_error, start_error):
    from types import SimpleNamespace

    connections = []
    release = threading.Event()
    connected = threading.Event()
    processes = []
    popen = preflight.subprocess.Popen

    def track(*args, **kwargs):
        process = popen(*args, **kwargs)
        processes.append(process)
        return process

    class Handler(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def do_POST(self):
            self.rfile.read(int(self.headers["Content-Length"]))
            connections.append(self.connection)
            connected.set()
            code = b"429 Too Many Requests" if phase == "error" else b"200 OK"
            self.connection.sendall(b"HTTP/1.1 " + code + b"\r\nContent-Length: 1000\r\n")
            if phase != "headers":
                self.connection.sendall(b"\r\n")
            release.wait(3)
            self.close_connection = True

    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 隔离回环回收测试
    serving = threading.Thread(target=server.serve_forever)
    serving.start()
    original_start = threading.Thread.start
    probes_started = []

    def start_thread(thread):
        if thread.name.endswith("(probe)"):
            if start_error and probes_started:
                assert connected.wait(0.3)
                raise RuntimeError("probe start fake failure")
            original_start(thread)
            probes_started.append(thread)
        else:
            original_start(thread)

    monkeypatch.setattr(threading.Thread, "start", start_thread)
    monkeypatch.setattr(preflight.subprocess, "Popen", track)
    monkeypatch.setattr(preflight, "check_credential", lambda *a: ({"ok": True}, KEY))
    monkeypatch.setattr(preflight, "check_space", lambda *a: {"ok": True})

    def mount(*args):
        if mount_error:
            raise RuntimeError("mount fake failure")
        return {"ok": True}, []

    monkeypatch.setattr(preflight, "check_mount", mount)
    monkeypatch.setattr(preflight, "route_from_log", lambda *a: None)
    before = set(threading.enumerate())
    started = time.monotonic()
    try:
        args = SimpleNamespace(proxy_url=f"http://127.0.0.1:{server.server_port}", proxy_log_dir="/unused")  # DevSkim: ignore DS162092 隔离回环回收测试
        if start_error:
            with pytest.raises(RuntimeError, match="probe start fake failure"):
                preflight.run_checks(args, preflight.Deadline(1), [])
        elif mount_error:
            with pytest.raises(RuntimeError, match="mount fake failure"):
                preflight.run_checks(args, preflight.Deadline(1), [])
        else:
            checks = preflight.run_checks(args, preflight.Deadline(1), [])
            assert all(not c["ok"] for c in checks if c.get("class") == "roundtrip")
        assert time.monotonic() - started < 0.8
        assert len(processes) == len(connections) == (1 if start_error else 2)
        assert all(process.poll() is not None for process in processes)
        assert not [t for t in threading.enumerate() if t not in before and t.name.endswith("(probe)")]
        for connection in connections:
            connection.settimeout(0.1)
            assert connection.recv(1) == b""  # 对端 EOF，不能以服务端 write 缓冲成功推断连接存活。
    finally:
        release.set()
        server.shutdown()
        server.server_close()
        serving.join()


def test_round_trip_rejects_unicode_nbsp_before_terminal_json():
    """Astra P2 #5 (R46): RFC 8259 允许的 JSON 空白仅限 ASCII 空格/Tab/CR/LF，不换行空格须拒绝。"""
    from http.server import BaseHTTPRequestHandler, HTTPServer

    payload = (
        "event: response.completed\n"
        'data: \u00a0{"type":"response.completed","response":{"status":"completed"}}\n\n'
    ).encode("utf-8")

    class Handler(BaseHTTPRequestHandler):
        def do_POST(self):
            length = int(self.headers.get("Content-Length", "0"))
            if length:
                self.rfile.read(length)
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)

        def log_message(self, *args):
            pass

    server = HTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 本地测试回环
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        res = preflight._round_trip_http(
            f"http://127.0.0.1:{server.server_port}",  # DevSkim: ignore DS162092 本地测试回环
            KEY,
            "gpt-6.2-sol",
            "preflight-00000000-0000-4000-8000-000000000099",
            preflight.Deadline(5),
        )
        assert res["ok"] is False
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=2)


def test_round_trip_rejects_invalid_utf8_in_sse():
    """Astra P2 #4 (R48): 非法 UTF-8 字节须直接拒绝，不得静默替换为 U+FFFD。"""
    from http.server import BaseHTTPRequestHandler, HTTPServer

    payload = (
        b"event: response.completed\n"
        b'data: {"type":"response.completed","response":{"id":"resp_\xff","status":"completed"}}\n\n'
    )

    class Handler(BaseHTTPRequestHandler):
        def do_POST(self):
            length = int(self.headers.get("Content-Length", "0"))
            if length:
                self.rfile.read(length)
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)

        def log_message(self, *args):
            pass

    server = HTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 本地测试回环
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        res = preflight._round_trip_http(
            f"http://127.0.0.1:{server.server_port}",  # DevSkim: ignore DS162092 本地测试回环
            KEY,
            "gpt-6.2-sol",
            "preflight-00000000-0000-4000-8000-000000000098",
            preflight.Deadline(5),
        )
        assert res["ok"] is False
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=2)


def test_round_trip_accepts_single_leading_utf8_bom_and_rejects_second_bom():
    """Astra P2 #4 (R49): WHATWG SSE 允许流开头至多一个 UTF-8 BOM；重复 BOM 须拒绝。"""
    from http.server import BaseHTTPRequestHandler, HTTPServer

    one_bom = (
        b"\xef\xbb\xbf"
        b"event: response.completed\n"
        b'data: {"type":"response.completed","response":{"id":"resp_bom_1","status":"completed"}}\n\n'
    )
    two_boms = b"\xef\xbb\xbf" + one_bom
    current = {"body": one_bom}

    class Handler(BaseHTTPRequestHandler):
        def do_POST(self):
            length = int(self.headers.get("Content-Length", "0"))
            if length:
                self.rfile.read(length)
            body = current["body"]
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def log_message(self, *args):
            pass

    server = HTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 本地测试回环
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        res_ok = preflight._round_trip_http(
            f"http://127.0.0.1:{server.server_port}",  # DevSkim: ignore DS162092 本地测试回环
            KEY,
            "gpt-6.2-sol",
            "preflight-00000000-0000-4000-8000-000000000097",
            preflight.Deadline(5),
        )
        assert res_ok["ok"] is True

        current["body"] = two_boms
        res_bad = preflight._round_trip_http(
            f"http://127.0.0.1:{server.server_port}",  # DevSkim: ignore DS162092 本地测试回环
            KEY,
            "gpt-6.2-sol",
            "preflight-00000000-0000-4000-8000-000000000096",
            preflight.Deadline(5),
        )
        assert res_bad["ok"] is False
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=2)


def test_round_trip_rejects_empty_status_on_non_terminal_event():
    """Astra P2 #2 (R49): response.in_progress 携带显式空 status 须在预检与正式生产者两端一致拒绝。"""
    from http.server import BaseHTTPRequestHandler, HTTPServer

    payload = (
        b"event: response.in_progress\n"
        b'data: {"type":"response.in_progress","response":{"id":"resp_empty_st","status":""}}\n\n'
        b"event: response.completed\n"
        b'data: {"type":"response.completed","response":{"id":"resp_empty_st","status":"completed"}}\n\n'
    )

    class Handler(BaseHTTPRequestHandler):
        def do_POST(self):
            length = int(self.headers.get("Content-Length", "0"))
            if length:
                self.rfile.read(length)
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)

        def log_message(self, *args):
            pass

    server = HTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 本地测试回环
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        res = preflight._round_trip_http(
            f"http://127.0.0.1:{server.server_port}",  # DevSkim: ignore DS162092 本地测试回环
            KEY,
            "gpt-6.2-sol",
            "preflight-00000000-0000-4000-8000-000000000095",
            preflight.Deadline(5),
        )
        assert res["ok"] is False
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=2)


def test_round_trip_rejects_unpaired_utf16_surrogate_and_accepts_valid_pair():
    """Astra P1 #1 (R51): 未配对 UTF-16 代理项须被拒绝，合法代理对与真正 U+FFFD 保持接受。"""
    from http.server import BaseHTTPRequestHandler, HTTPServer

    bad_payload = (
        b"event: response.completed\n"
        b'data: {"type":"response.completed","response":{"id":"resp_\\uD800","status":"completed"}}\n\n'
    )
    ok_payload = (
        b"event: response.completed\n"
        b'data: {"type":"response.completed","response":{"id":"resp_\\uD83D\\uDE00_\\uFFFD","status":"completed"}}\n\n'
    )
    current = {"body": bad_payload}

    class Handler(BaseHTTPRequestHandler):
        def do_POST(self):
            length = int(self.headers.get("Content-Length", "0"))
            if length:
                self.rfile.read(length)
            body = current["body"]
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def log_message(self, *args):
            pass

    server = HTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 本地测试回环
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        res_bad = preflight._round_trip_http(
            f"http://127.0.0.1:{server.server_port}",  # DevSkim: ignore DS162092 本地测试回环
            KEY,
            "gpt-6.2-sol",
            "preflight-00000000-0000-4000-8000-000000000094",
            preflight.Deadline(5),
        )
        assert res_bad["ok"] is False

        current["body"] = ok_payload
        res_ok = preflight._round_trip_http(
            f"http://127.0.0.1:{server.server_port}",  # DevSkim: ignore DS162092 本地测试回环
            KEY,
            "gpt-6.2-sol",
            "preflight-00000000-0000-4000-8000-000000000093",
            preflight.Deadline(5),
        )
        assert res_ok["ok"] is True
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=2)


def test_round_trip_rejects_case_alias_protocol_keys_matching_go_producer():
    """Astra P2 #2 (R52): Python 须与 Go 正式生产者一致拒绝协议字段的大小写重复键与非规范大小写别名。"""
    from http.server import BaseHTTPRequestHandler, HTTPServer

    # 与 Go 单测 TestReviewReceiptStrictRejectsCaseAliasDuplicateStatusKey 使用同一终态帧。
    case_dup_payload = (
        b"event: response.completed\n"
        b'data: {"type":"response.completed","response":{"id":"resp_case_dup","status":"completed","Status":"failed","model":"gpt-6.2-sol","output":[{"type":"message","role":"assistant","phase":"final_answer","content":[{"type":"output_text","text":"VERDICT: PASS"}]}]}}\n\n'
    )
    non_canonical_alias = (
        b"event: response.completed\n"
        b'data: {"type":"response.completed","response":{"id":"resp_case_alias","Status":"completed","model":"gpt-6.2-sol"}}\n\n'
    )
    current = {"body": case_dup_payload}

    class Handler(BaseHTTPRequestHandler):
        def do_POST(self):
            length = int(self.headers.get("Content-Length", "0"))
            if length:
                self.rfile.read(length)
            body = current["body"]
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def log_message(self, *args):
            pass

    server = HTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 本地测试回环
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        res_dup = preflight._round_trip_http(
            f"http://127.0.0.1:{server.server_port}",  # DevSkim: ignore DS162092 本地测试回环
            KEY,
            "gpt-6.2-sol",
            "preflight-00000000-0000-4000-8000-000000000092",
            preflight.Deadline(5),
        )
        assert res_dup["ok"] is False

        current["body"] = non_canonical_alias
        res_alias = preflight._round_trip_http(
            f"http://127.0.0.1:{server.server_port}",  # DevSkim: ignore DS162092 本地测试回环
            KEY,
            "gpt-6.2-sol",
            "preflight-00000000-0000-4000-8000-000000000091",
            preflight.Deadline(5),
        )
        assert res_alias["ok"] is False

        # 非协议自由格式嵌套对象（如 response.metadata 中的 Run / run）须与 Go 一致放行，
        # 而顶层非 null message 字段在 response.completed 上须与 Go 一致拒绝。
        current["body"] = (
            b"event: response.completed\n"
            b'data: {"type":"response.completed","response":{"id":"resp_meta_case","status":"completed","model":"gpt-6.2-sol","metadata":{"Run":1,"run":2},"output":[{"type":"message","role":"assistant","phase":"final_answer","content":[{"type":"output_text","text":"VERDICT: PASS"}]}]}}\n\n'
        )
        res_meta = preflight._round_trip_http(
            f"http://127.0.0.1:{server.server_port}",  # DevSkim: ignore DS162092 本地测试回环
            KEY,
            "gpt-6.2-sol",
            "preflight-00000000-0000-4000-8000-000000000090",
            preflight.Deadline(5),
        )
        assert res_meta["ok"] is True

        current["body"] = (
            b"event: response.completed\n"
            b'data: {"type":"response.completed","message":"unexpected notice","response":{"id":"resp_top_msg","status":"completed","model":"gpt-6.2-sol","output":[{"type":"message","role":"assistant","phase":"final_answer","content":[{"type":"output_text","text":"VERDICT: PASS"}]}]}}\n\n'
        )
        res_msg = preflight._round_trip_http(
            f"http://127.0.0.1:{server.server_port}",  # DevSkim: ignore DS162092 本地测试回环
            KEY,
            "gpt-6.2-sol",
            "preflight-00000000-0000-4000-8000-000000000089",
            preflight.Deadline(5),
        )
        assert res_msg["ok"] is False

        # Astra P2 #3 (R56): WHATWG SSE 合法无冒号空字段（id / retry / data）须与 Go 一致接受，
        # 同时未知裸行（如 foo）仍须拒绝。
        current["body"] = (
            b"id\n"
            b"retry\n"
            b"data\n\n"
            b"event: response.completed\n"
            b'data: {"type":"response.completed","response":{"id":"resp_bare_field","status":"completed","model":"gpt-6.2-sol"}}\n\n'
        )
        res_bare = preflight._round_trip_http(
            f"http://127.0.0.1:{server.server_port}",  # DevSkim: ignore DS162092 本地测试回环
            KEY,
            "gpt-6.2-sol",
            "preflight-00000000-0000-4000-8000-000000000088",
            preflight.Deadline(5),
        )
        assert res_bare["ok"] is True

        current["body"] = (
            b"unknown_bare_line\n"
            b"event: response.completed\n"
            b'data: {"type":"response.completed","response":{"id":"resp_bad_bare","status":"completed","model":"gpt-6.2-sol"}}\n\n'
        )
        res_unknown = preflight._round_trip_http(
            f"http://127.0.0.1:{server.server_port}",  # DevSkim: ignore DS162092 本地测试回环
            KEY,
            "gpt-6.2-sol",
            "preflight-00000000-0000-4000-8000-000000000087",
            preflight.Deadline(5),
        )
        assert res_unknown["ok"] is False
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=2)


def test_round_trip_http_enforces_bounded_sse_response_and_event_limits(monkeypatch):
    """Astra P2 #3 (R57): _round_trip_http 须增量有界读取 SSE，拒绝超总字节/单事件上限响应，同时保留分块 BOM/CRLF 边界与 EOF 读完。"""
    import io

    # 1. 超总响应字节上限：须在触顶后立刻停止读取，不得无界耗尽内存。
    class _HugeStreamResp:
        status = 200

        def __init__(self):
            self.headers = [("Content-Type", "text/event-stream")]
            self.bytes_read = 0
            self.reads = 0

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            self.reads += 1
            size = 8192 if n is None or n < 0 else min(n, 8192)
            self.bytes_read += size
            return b": " + b"x" * max(0, size - 3) + b"\n"

    huge = _HugeStreamResp()
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: huge)
    res_huge = preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-00000000-0000-4000-8000-000000000086", preflight.Deadline(5))
    assert res_huge["ok"] is False
    assert huge.bytes_read <= preflight.MAX_SSE_RESPONSE_BYTES + preflight.SSE_READ_CHUNK_BYTES

    # 2. 单多行 SSE 事件超过 MAX_SSE_EVENT_BYTES：即使总字节未超上限，也须拒绝。
    chunk_line = b"data: " + b"a" * 1024 + b"\n"
    oversized_event = chunk_line * ((preflight.MAX_SSE_EVENT_BYTES // 1024) + 2) + b"\n"

    class _BytesStreamResp:
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __init__(self, data: bytes, max_chunk: int = 8192):
            self._buf = io.BytesIO(data)
            self._max_chunk = max_chunk
            self.eof_reached = False

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            take = self._max_chunk if n is None or n < 0 else min(n, self._max_chunk)
            out = self._buf.read(take)
            if not out:
                self.eof_reached = True
            return out

    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _BytesStreamResp(oversized_event))
    res_event = preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-00000000-0000-4000-8000-000000000085", preflight.Deadline(5))
    assert res_event["ok"] is False

    # 3. 跨块拆分 UTF-8 BOM 与 CRLF：未超限响应须完整读到 EOF 并成功通过。
    valid_payload = (
        b"\xef\xbb\xbf"
        b"event: response.completed\r\n"
        b'data: {"type":"response.completed","response":{"id":"resp_chunked","status":"completed"}}\r\n\r\n'
    )
    chunked = _BytesStreamResp(valid_payload, max_chunk=2)
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: chunked)
    res_ok = preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-00000000-0000-4000-8000-000000000084", preflight.Deadline(5))
    assert res_ok["ok"] is True
    assert chunked.eof_reached is True


def test_round_trip_rejects_response_done_and_bounds_http_error_read(monkeypatch):
    """Astra P2 #2 & #3 (R58): response.done 须视作冲突/非完成终态拒绝；HTTPError 读取须带 65536 字节上限。"""
    import io

    class _StreamResp:
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __init__(self, data: bytes):
            self._buf = io.BytesIO(data)

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            return self._buf.read(n)

    # 1. response.done 后再跟 response.completed 须判为冲突终态失败，不能被忽略。
    conflict_done = (
        b"event: response.done\n"
        b'data: {"type":"response.done","response":{"id":"resp_done_first"}}\n\n'
        b"event: response.completed\n"
        b'data: {"type":"response.completed","response":{"id":"resp_done_second","status":"completed"}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _StreamResp(conflict_done))
    res_conflict = preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-00000000-0000-4000-8000-000000000083", preflight.Deadline(5))
    assert res_conflict["ok"] is False

    # 2. 单独 response.done 也须失败。
    only_done = (
        b"event: response.done\n"
        b'data: {"type":"response.done","response":{"id":"resp_done_only","status":"completed"}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _StreamResp(only_done))
    res_only = preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-00000000-0000-4000-8000-000000000082", preflight.Deadline(5))
    assert res_only["ok"] is False

    # 3. HTTPError 必须使用带长度上限的 error.read(65536)，不得无界 error.read()。
    seen_args = []

    class _BoundedErrBody:
        def read(self, n=-1):
            seen_args.append(n)
            return b'{"error":{"message":"rate limit"}}'[: (n if n is not None and n >= 0 else None)]

        def close(self):
            pass

    def _raise_http_err(*a, **kw):
        raise preflight.urllib.error.HTTPError("https://proxy.invalid/v1/responses", 429, "Too Many Requests", {}, _BoundedErrBody())

    monkeypatch.setattr(preflight, "_open_http", _raise_http_err)
    res_err = preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-00000000-0000-4000-8000-000000000081", preflight.Deadline(5))
    assert res_err["ok"] is False
    assert res_err["http_status"] == 429
    assert seen_args == [65536]


def test_roundtrip_rejects_redirects_without_forwarding_auth_and_bounds_chunked_error():
    """Astra P1 #1 & #2 (R62): 禁用 301/302/303 重定向与凭据转发，chunked 错误体同样拦截负块长与超大载荷。"""
    target_hits = []

    class TargetHandler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *args):
            pass

        def do_GET(self):
            target_hits.append((self.command, self.headers.get("Authorization")))
            self.send_response(200)
            self.send_header("Content-Length", "0")
            self.end_headers()

        def do_POST(self):
            target_hits.append((self.command, self.headers.get("Authorization")))
            self.send_response(200)
            self.send_header("Content-Length", "0")
            self.end_headers()

    target_srv = ThreadingHTTPServer(("127.0.0.1", 0), TargetHandler)  # DevSkim: ignore DS162092 本地重定向目标回归
    threading.Thread(target=target_srv.serve_forever, daemon=True).start()
    target_url = f"http://127.0.0.1:{target_srv.server_port}/stolen"  # DevSkim: ignore DS162092 本地重定向目标回归

    mode = {"kind": "302"}

    class ProxyHandler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *args):
            pass

        def do_POST(self):
            self.rfile.read(int(self.headers.get("Content-Length", "0")))
            self.close_connection = True
            if mode["kind"] in ("301", "302", "303"):
                self.send_response(int(mode["kind"]))
                self.send_header("Location", target_url)
                self.send_header("Transfer-Encoding", "chunked")
                self.send_header("Connection", "close")
                self.end_headers()
                try:
                    # 畸形负块长 + 大载荷：不得跟随重定向，也不得无界读体。
                    self.wfile.write(b"-1\r\n" + b"X" * 131072 + b"\r\n0\r\n\r\n")
                except (BrokenPipeError, ConnectionResetError):
                    pass
                return
            self.send_response(500)
            self.send_header("Transfer-Encoding", "chunked")
            self.send_header("Connection", "close")
            self.end_headers()
            try:
                if mode["kind"] == "err-neg-chunk":
                    self.wfile.write(b"-1\r\n" + b"E" * 131072 + b"\r\n0\r\n\r\n")
                else:
                    big_chunk = b"rate_limit " + b"E" * 131072
                    self.wfile.write(f"{len(big_chunk):x}\r\n".encode() + big_chunk + b"\r\n0\r\n\r\n")
            except (BrokenPipeError, ConnectionResetError):
                pass

    proxy_srv = ThreadingHTTPServer(("127.0.0.1", 0), ProxyHandler)  # DevSkim: ignore DS162092 本地错误体与重定向回归
    threading.Thread(target=proxy_srv.serve_forever, daemon=True).start()
    try:
        proxy_url = f"http://127.0.0.1:{proxy_srv.server_port}"  # DevSkim: ignore DS162092 本地错误体与重定向回归
        for code_str in ("301", "302", "303"):
            mode["kind"] = code_str
            res = preflight._round_trip_http(proxy_url, KEY, OPUS, f"preflight-redir-{code_str}", preflight.Deadline(3))
            assert res["ok"] is False and res["http_status"] == int(code_str), res
        assert target_hits == [], f"不应跟随重定向或转发 Authorization: {target_hits}"

        mode["kind"] = "err-neg-chunk"
        res_neg = preflight._round_trip_http(proxy_url, KEY, OPUS, "preflight-err-neg", preflight.Deadline(3))
        assert res_neg["ok"] is False and res_neg["http_status"] == 500, res_neg
        assert res_neg["error"]["length"] == 0, res_neg
        assert res_neg["error"]["class"] == "http_error_body_protocol_error", res_neg

        mode["kind"] = "err-huge-chunk"
        res_big = preflight._round_trip_http(proxy_url, KEY, OPUS, "preflight-err-big", preflight.Deadline(3))
        assert res_big["ok"] is False and res_big["http_status"] == 500, res_big
        assert res_big["error"]["length"] == 0, res_big
        assert res_big["error"]["class"] == "http_error_body_too_large", res_big
    finally:
        proxy_srv.shutdown()
        proxy_srv.server_close()
        target_srv.shutdown()
        target_srv.server_close()


def test_open_http_rejects_explicit_zero_or_invalid_port_before_connecting(monkeypatch):
    """Sol P1 #1 + Astra P2 #3 (R68): 显式 `:0` 或越界端口绝不得静默回退到 80/443，须在发起任何 TCP 连接前拒绝。"""
    connect_calls = []

    def fail_connect(*args, **kwargs):
        connect_calls.append((args, kwargs))
        raise AssertionError(f"must not connect for invalid port: {args}")

    monkeypatch.setattr(preflight.socket, "create_connection", fail_connect)
    for bad_url in (
        "http://127.0.0.1:0",  # DevSkim: ignore DS162092 显式零端口拒绝回归
        "https://127.0.0.1:0",  # DevSkim: ignore DS162092 显式零端口拒绝回归
        "http://[::1]:0",  # DevSkim: ignore DS137138,DS162092 显式零端口拒绝回归
        "http://127.0.0.1:65536",  # DevSkim: ignore DS162092 越界端口拒绝回归
    ):
        res = preflight._round_trip_http(bad_url, KEY, OPUS, "preflight-bad-port", preflight.Deadline(3))
        assert res["ok"] is False, (bad_url, res)
        assert res["error"]["exception"] == "URLError", (bad_url, res)
    assert connect_calls == []


def test_open_http_disables_tls_suppress_ragged_eofs(tmp_path, monkeypatch):
    """Sol P1 #1 + Astra P1 #1 (R67/R68): HTTPS 必须显式清除 OpenSSL OP_IGNORE_UNEXPECTED_EOF 且传入
    suppress_ragged_eofs=False；真实 TLS 回环上无 close_notify 的断流须报 SSLEOFError，正常 close_notify 通过。"""
    import shutil
    import socket
    import ssl

    openssl = shutil.which("openssl")
    assert openssl, "openssl CLI required for real TLS close_notify regression test"
    cert_path = tmp_path / "cert.pem"
    key_path = tmp_path / "key.pem"
    subprocess.run(
        [
            openssl, "req", "-x509", "-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1",
            "-keyout", str(key_path), "-out", str(cert_path), "-days", "1", "-nodes",
            "-subj", "/CN=127.0.0.1",  # DevSkim: ignore DS162092 本地自签 TLS 测试证书
            "-addext", "subjectAltName=IP:127.0.0.1",  # DevSkim: ignore DS162092 本地自签 TLS 测试证书
        ],
        check=True,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )

    payload = b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
    raw_http = b"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nConnection: close\r\n\r\n" + payload
    server_ctx = ssl.create_default_context(ssl.Purpose.CLIENT_AUTH)
    server_ctx.load_cert_chain(certfile=str(cert_path), keyfile=str(key_path))

    mode = {"ragged": True}
    listener = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    listener.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    listener.bind(("127.0.0.1", 0))  # DevSkim: ignore DS162092 本地 TLS 断流回归
    listener.listen(4)
    port = listener.getsockname()[1]
    stop_evt = threading.Event()

    def serve():
        listener.settimeout(0.2)
        while not stop_evt.is_set():
            try:
                raw_conn, _ = listener.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            tls_conn = None
            try:
                raw_conn.settimeout(3.0)
                tls_conn = server_ctx.wrap_socket(raw_conn, server_side=True)
                buf = b""
                while b"\r\n\r\n" not in buf:
                    chunk = tls_conn.recv(4096)
                    if not chunk:
                        break
                    buf += chunk
                head, _, rest = buf.partition(b"\r\n\r\n")
                cl = 0
                for line in head.split(b"\r\n")[1:]:
                    if line.lower().startswith(b"content-length:"):
                        cl = int(line.split(b":", 1)[1].strip())
                while len(rest) < cl:
                    chunk = tls_conn.recv(cl - len(rest))
                    if not chunk:
                        break
                    rest += chunk
                tls_conn.sendall(raw_http)
                if mode["ragged"]:
                    # 直接断开底层 TCP，不发送 TLS close_notify。
                    tls_conn.close()
                else:
                    # 正常发送 TLS close_notify 后再关闭。
                    try:
                        tls_conn.unwrap()
                    except Exception:
                        pass
                    tls_conn.close()
            except Exception:
                try:
                    (tls_conn or raw_conn).close()
                except Exception:
                    pass

    thread = threading.Thread(target=serve, daemon=True)
    thread.start()

    created_ctxs = []
    real_create_default_context = ssl.create_default_context

    def fake_default_context():
        ctx = real_create_default_context(cafile=str(cert_path))
        # 显式打开 OP_IGNORE_UNEXPECTED_EOF（模拟 OpenSSL 3.0 默认行为），
        # 验证 _open_http 会真正清除该标志而不是依赖宿主默认值。
        op_ignore = getattr(ssl, "OP_IGNORE_UNEXPECTED_EOF", 0)
        if op_ignore:
            ctx.options |= op_ignore
        created_ctxs.append(ctx)
        return ctx

    monkeypatch.setattr(preflight.ssl, "create_default_context", fake_default_context)
    url = f"https://127.0.0.1:{port}"  # DevSkim: ignore DS162092 本地 TLS 断流回归
    try:
        mode["ragged"] = True
        res_ragged = preflight._round_trip_http(url, KEY, OPUS, "preflight-tls-ragged", preflight.Deadline(5))
        assert res_ragged["ok"] is False, res_ragged
        assert res_ragged["error"]["exception"] == "SSLEOFError", res_ragged
        op_ignore = getattr(ssl, "OP_IGNORE_UNEXPECTED_EOF", 0)
        assert created_ctxs and (not op_ignore or (created_ctxs[-1].options & op_ignore) == 0)

        mode["ragged"] = False
        res_clean = preflight._round_trip_http(url, KEY, OPUS, "preflight-tls-clean", preflight.Deadline(5))
        assert res_clean["ok"] is True, res_clean
    finally:
        stop_evt.set()
        listener.close()
        thread.join(timeout=3)


def test_chunked_framing_overhead_budget_caps_200_and_error_responses(monkeypatch):
    """Astra P2 #4 (R71) & Sol P2 #2 / Astra P2 #5 (R72): chunked 读取器必须对 chunk-size/chunk-ext/trailer
    累计分帧开销设上限，且 _iter_bounded_sse_lines 动态读取 MAX_SSE_RESPONSE_BYTES；使用本可成功的完整 SSE 正文
    分别验证正常 chunked 通过、超分帧预算时在读到终态前报分帧超限，以及 500 错误体同样有界截断。"""
    import hashlib

    monkeypatch.setattr(preflight, "MAX_SSE_RESPONSE_BYTES", 2048)
    valid_sse = b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
    ext = b"a=1;" * 128  # ~512B per chunk header -> >4096B within ~10 bytes of valid_sse
    normal_chunked = b"".join(b"1\r\n" + bytes([b]) + b"\r\n" for b in valid_sse) + b"0\r\n\r\n"
    bloated_chunked = b"".join(b"1;" + ext[:-1] + b"\r\n" + bytes([b]) + b"\r\n" for b in valid_sse) + b"0\r\n\r\n"
    err_flood = (b"1;" + ext[:-1] + b"\r\n \r\n") * 200 + b"0\r\n\r\n"
    mode = {"status": 200, "body": normal_chunked}

    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *args):
            pass

        def do_POST(self):
            self.rfile.read(int(self.headers.get("Content-Length", "0")))
            self.close_connection = True
            self.send_response(mode["status"])
            if mode["status"] == 200:
                self.send_header("Content-Type", "text/event-stream")
            self.send_header("Transfer-Encoding", "chunked")
            self.send_header("Connection", "close")
            self.end_headers()
            try:
                self.wfile.write(mode["body"])
            except (BrokenPipeError, ConnectionResetError):
                pass

    srv = ThreadingHTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 chunked 分帧预算回归
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    try:
        url = f"http://127.0.0.1:{srv.server_port}"  # DevSkim: ignore DS162092 chunked 分帧预算回归
        # 1. 基线对照组：相同 1 字节分块有效 SSE 正文使用正常块头必须通过。
        mode.update(status=200, body=normal_chunked)
        res_ok = preflight._round_trip_http(url, KEY, OPUS, "preflight-chunk-ok-200", preflight.Deadline(3))
        assert res_ok["ok"] is True, res_ok

        # 2. 相同有效 SSE 正文加上超限 chunk-ext 分帧开销：必须在到达终态前触发分帧上限错误。
        mode.update(status=200, body=bloated_chunked)
        res200 = preflight._round_trip_http(url, KEY, OPUS, "preflight-chunk-flood-200", preflight.Deadline(3))
        want_sha = hashlib.sha256("chunked 分帧开销超过字节上限".encode()).hexdigest()[:12]
        assert res200["ok"] is False and res200["terminal"] is None, res200
        assert res200["error"]["sha256_12"] == want_sha, res200

        # 3. 500 错误体同样受分帧预算（64 KiB）约束。
        mode.update(status=500, body=err_flood)
        res500 = preflight._round_trip_http(url, KEY, OPUS, "preflight-chunk-flood-500", preflight.Deadline(3))
        assert res500["ok"] is False and res500["http_status"] == 500, res500
        assert res500["error"]["length"] < 200, res500
    finally:
        srv.shutdown()
        srv.server_close()


def test_round_trip_rejects_lifecycle_events_missing_or_null_response():
    """Astra P2 #2 (R73): response.created / response.queued / response.in_progress 缺失 response
    或 response 为 null 时必须拒绝，即使后续出现合法 response.completed 也不得放行。"""
    cases = [
        ("response.created", '{"type":"response.created"}'),
        ("response.created", '{"type":"response.created","response":null}'),
        ("response.queued", '{"type":"response.queued"}'),
        ("response.queued", '{"type":"response.queued","response":null}'),
        ("response.in_progress", '{"type":"response.in_progress"}'),
        ("response.in_progress", '{"type":"response.in_progress","response":null}'),
    ]
    current = {"body": b""}

    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *args):
            pass

        def do_POST(self):
            self.rfile.read(int(self.headers.get("Content-Length", "0")))
            body = current["body"]
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Connection", "close")
            self.end_headers()
            self.wfile.write(body)

    srv = ThreadingHTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 生命周期事件缺少 response 回归
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    try:
        url = f"http://127.0.0.1:{srv.server_port}"  # DevSkim: ignore DS162092 生命周期事件缺少 response 回归
        completed = 'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
        for ev_name, payload in cases:
            current["body"] = f"event: {ev_name}\ndata: {payload}\n\n{completed}".encode()
            res = preflight._round_trip_http(url, KEY, OPUS, "preflight-missing-resp-obj", preflight.Deadline(3))
            assert res["ok"] is False, (ev_name, payload, res)
    finally:
        srv.shutdown()
        srv.server_close()


def test_round_trip_ignores_sse_extension_fields_but_rejects_malformed_lines():
    """Astra P2 #3 (R74): WHATWG SSE 扩展元数据字段（如 x-proxy-meta / x-keepalive）须被忽略放行，
    而裸 JSON 行或标准字段大小写变体（Data: / Event:）仍须严格拒绝。"""
    current = {"body": b""}

    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *args):
            pass

        def do_POST(self):
            self.rfile.read(int(self.headers.get("Content-Length", "0")))
            body = current["body"]
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Connection", "close")
            self.end_headers()
            self.wfile.write(body)

    srv = ThreadingHTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 SSE 扩展字段回归
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    try:
        url = f"http://127.0.0.1:{srv.server_port}"  # DevSkim: ignore DS162092 SSE 扩展字段回归
        completed = 'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
        current["body"] = (
            "x-proxy-meta: trace=123\n"
            "x-keepalive:\n"
            + completed
            + "x-post-meta: done\n\n"
        ).encode()
        res_ok = preflight._round_trip_http(url, KEY, OPUS, "preflight-sse-ext-ok", preflight.Deadline(3))
        assert res_ok["ok"] is True, res_ok

        for bad_line in (
            'unknown_bare_line',
            '{"type":"error","error":{"message":"bare-json"}}',
            'Data: {"type":"error"}',
            'Event: response.failed',
            'HTTP/1.1 500 Bad Gateway',
        ):
            current["body"] = (completed + bad_line + "\n\n").encode()
            res_bad = preflight._round_trip_http(url, KEY, OPUS, "preflight-sse-ext-bad", preflight.Deadline(3))
            assert res_bad["ok"] is False, (bad_line, res_bad)
    finally:
        srv.shutdown()
        srv.server_close()


def test_round_trip_enforces_consistent_response_id_when_present():
    """Astra P2 #3 (R75): 流内显式出现的 response.id / response_id 须前后一致，跨事件冲突须拒绝；
    未提供 ID 的既有载荷仍保持兼容。"""
    current = {"body": b""}

    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *args):
            pass

        def do_POST(self):
            self.rfile.read(int(self.headers.get("Content-Length", "0")))
            body = current["body"]
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Connection", "close")
            self.end_headers()
            self.wfile.write(body)

    srv = ThreadingHTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 response.id 一致性回归
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    try:
        url = f"http://127.0.0.1:{srv.server_port}"  # DevSkim: ignore DS162092 response.id 一致性回归
        # 1. 同流不同 response.id / item.response_id / output[*].response_id 须拒绝。
        for bad_stream in (
            (
                'event: response.created\ndata: {"type":"response.created","response":{"id":"resp_a","status":"in_progress"}}\n\n'
                'event: response.completed\ndata: {"type":"response.completed","response":{"id":"resp_b","status":"completed"}}\n\n'
            ),
            (
                'event: response.output_item.done\ndata: {"type":"response.output_item.done","item":{"id":"msg_1","response_id":"resp_b","type":"message","role":"assistant","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                'event: response.completed\ndata: {"type":"response.completed","response":{"id":"resp_a","status":"completed"}}\n\n'
            ),
            (
                'event: response.completed\ndata: {"type":"response.completed","response":{"id":"resp_a","status":"completed","output":[{"id":"msg_1","response_id":"resp_b","type":"message","role":"assistant","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
            ),
            # 显式 null 响应 ID 不得视作缺省放行。
            'event: response.completed\ndata: {"type":"response.completed","response_id":null,"response":{"status":"completed"}}\n\n',
            'event: response.completed\ndata: {"type":"response.completed","response":{"id":null,"status":"completed"}}\n\n',
            (
                'event: response.output_item.done\ndata: {"type":"response.output_item.done","item":{"id":"msg_1","response_id":null,"type":"message","role":"assistant","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                'event: response.completed\ndata: {"type":"response.completed","response":{"id":"resp_a","status":"completed"}}\n\n'
            ),
            'event: response.completed\ndata: {"type":"response.completed","response":{"id":"resp_a","status":"completed","output":[{"id":"msg_1","response_id":null,"type":"message","role":"assistant","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
            # Astra P1 (R77): 显式声明的 output/item 类型错误（null、非数组、非对象元素）不得跳过放行。
            'event: response.completed\ndata: {"type":"response.completed","response":{"id":"resp_a","status":"completed","output":null}}\n\n',
            'event: response.completed\ndata: {"type":"response.completed","response":{"id":"resp_a","status":"completed","output":[null]}}\n\n',
            'event: response.completed\ndata: {"type":"response.completed","response":{"id":"resp_a","status":"completed","output":"bad"}}\n\n',
            (
                'event: response.output_item.done\ndata: {"type":"response.output_item.done","item":null}\n\n'
                'event: response.completed\ndata: {"type":"response.completed","response":{"id":"resp_a","status":"completed"}}\n\n'
            ),
            # Astra P2 (R79): output_item.added / output_item.done 完全缺失 item 对象也须拒绝。
            (
                'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0}\n\n'
                'event: response.completed\ndata: {"type":"response.completed","response":{"id":"resp_a","status":"completed"}}\n\n'
            ),
            (
                'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0}\n\n'
                'event: response.completed\ndata: {"type":"response.completed","response":{"id":"resp_a","status":"completed"}}\n\n'
            ),
        ):
            current["body"] = bad_stream.encode()
            res_bad = preflight._round_trip_http(url, KEY, OPUS, "preflight-rid-bad", preflight.Deadline(3))
            assert res_bad["ok"] is False, (bad_stream, res_bad)

        # 2. 同流一致 response_id / response.id / item.response_id / output[*].response_id 须通过。
        current["body"] = (
            'event: response.created\ndata: {"type":"response.created","response_id":"resp_a","response":{"id":"resp_a","status":"in_progress"}}\n\n'
            'event: response.output_item.done\ndata: {"type":"response.output_item.done","item":{"id":"msg_1","response_id":"resp_a","type":"message","role":"assistant","content":[{"type":"output_text","text":"ok"}]}}\n\n'
            'event: response.completed\ndata: {"type":"response.completed","response_id":"resp_a","response":{"id":"resp_a","status":"completed","output":[{"id":"msg_1","response_id":"resp_a","type":"message","role":"assistant","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
        ).encode()
        res_same = preflight._round_trip_http(url, KEY, OPUS, "preflight-rid-same", preflight.Deadline(3))
        assert res_same["ok"] is True, res_same

        # 3. 真正省略 response.id 的既有载荷保持兼容。
        current["body"] = (
            'event: response.created\ndata: {"type":"response.created","response":{"status":"in_progress"}}\n\n'
            'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
        ).encode()
        res_omitted = preflight._round_trip_http(url, KEY, OPUS, "preflight-rid-omitted", preflight.Deadline(3))
        assert res_omitted["ok"] is True, res_omitted
    finally:
        srv.shutdown()
        srv.server_close()


def test_round_trip_requires_event_stream_content_type():
    """Sol P2 #2 + Astra P2 #4 (R93): HTTP 200 响应在解析 SSE 前与最终放行前都必须核验唯一且合法的
    Content-Type: text/event-stream（允许 RFC 9110 参数），缺少、重复或非 SSE 媒体类型一律拒绝。"""
    payload = b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
    current = {"headers": []}

    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *args):
            pass

        def do_POST(self):
            self.rfile.read(int(self.headers.get("Content-Length", "0")))
            self.send_response(200)
            for k, v in current["headers"]:
                self.send_header(k, v)
            self.send_header("Content-Length", str(len(payload)))
            self.send_header("Connection", "close")
            self.end_headers()
            self.wfile.write(payload)

    srv = ThreadingHTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 SSE Content-Type 回归
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    try:
        url = f"http://127.0.0.1:{srv.server_port}"  # DevSkim: ignore DS162092 SSE Content-Type 回归
        # 1. 合法的 text/event-stream（含大小写与 RFC 9110 参数，包括允许忽略的空参数段）须通过。
        for good_headers in (
            [("Content-Type", "text/event-stream")],
            [("Content-Type", "TEXT/EVENT-STREAM; charset=utf-8")],
            [("Content-Type", 'text/event-stream ; charset="utf-8" ; version=1')],
            [("Content-Type", "text/event-stream;")],
            [("Content-Type", "text/event-stream; ; charset=utf-8;")],
        ):
            current["headers"] = good_headers
            res = preflight._round_trip_http(url, KEY, OPUS, "preflight-ct-ok", preflight.Deadline(3))
            assert res["ok"] is True, (good_headers, res)

        # 2. 缺失、非 SSE 媒体类型、重复头、非法参数均须拒绝且不消费为终态成功。
        for bad_headers in (
            [],
            [("Content-Type", "")],
            [("Content-Type", "text/plain")],
            [("Content-Type", "application/json")],
            [("Content-Type", "text/event-stream-extra")],
            [("Content-Type", "text/event-stream"), ("Content-Type", "text/plain")],
            [("Content-Type", "text/event-stream"), ("Content-Type", "text/event-stream")],
            [("Content-Type", "text/event-stream; badparam")],
            [("Content-Type", 'text/event-stream; charset="unterminated')],
        ):
            current["headers"] = bad_headers
            res = preflight._round_trip_http(url, KEY, OPUS, "preflight-ct-bad", preflight.Deadline(3))
            assert res["ok"] is False and res["terminal"] is None, (bad_headers, res)
    finally:
        srv.shutdown()
        srv.server_close()


def test_item_schema_key_case_aliases_match_go_producer():
    """Astra P2 #4 (R97): Python 的 _SSE_ITEM_SCHEMA_KEYS 必须包含 Go 生产端的 container_id/result/error，
    对 Container_ID / Result / Error 等大小写变体在流式 item 与终态 output 中与 Go 保持一致拒绝。"""
    current = {"body": b""}

    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *args):
            pass

        def do_POST(self):
            self.rfile.read(int(self.headers.get("Content-Length", "0")))
            body = current["body"]
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Connection", "close")
            self.end_headers()
            self.wfile.write(body)

    srv = ThreadingHTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 schema parity 回归
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    try:
        url = f"http://127.0.0.1:{srv.server_port}"  # DevSkim: ignore DS162092 schema parity 回归
        for bad_item in (
            '{"id":"ci_1","type":"code_interpreter_call","status":"completed","Container_ID":"cntr_1","code":"print(1)"}',
            '{"id":"img_1","type":"image_generation_call","status":"completed","Result":"base64data"}',
            '{"id":"mcp_1","type":"mcp_call","status":"completed","name":"read","server_label":"s","arguments":"{}","Error":null}',
        ):
            # 1. response.completed output 中的大小写变体必须拒绝。
            current["body"] = (
                f'event: response.completed\ndata: {{"type":"response.completed","response":{{"id":"resp_p1","status":"completed","output":[{bad_item},{{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{{"type":"output_text","text":"ok"}}]}}]}}}}\n\n'
            ).encode()
            res_comp = preflight._round_trip_http(url, KEY, OPUS, "preflight-alias-comp", preflight.Deadline(3))
            assert res_comp["ok"] is False, (bad_item, res_comp)

            # 2. response.output_item.done item 中的大小写变体同样必须拒绝。
            current["body"] = (
                f'event: response.output_item.done\ndata: {{"type":"response.output_item.done","output_index":0,"item":{bad_item}}}\n\n'
                'event: response.completed\ndata: {"type":"response.completed","response":{"id":"resp_p2","status":"completed","output":[]}}\n\n'
            ).encode()
            res_done = preflight._round_trip_http(url, KEY, OPUS, "preflight-alias-done", preflight.Deadline(3))
            assert res_done["ok"] is False, (bad_item, res_done)

        # 3. 规范小写字段（container_id / result / error）须正常通过。
        current["body"] = (
            'event: response.completed\ndata: {"type":"response.completed","response":{"id":"resp_p3","status":"completed","output":['
            '{"id":"ci_1","type":"code_interpreter_call","status":"completed","container_id":"cntr_1","code":"print(1)"},'
            '{"id":"img_1","type":"image_generation_call","status":"completed","result":"iVBORw0K"},'
            '{"id":"mcp_1","type":"mcp_call","status":"completed","name":"read","server_label":"s","arguments":"{}","error":null},'
            '{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
        ).encode()
        res_ok = preflight._round_trip_http(url, KEY, OPUS, "preflight-alias-ok", preflight.Deadline(3))
        assert res_ok["ok"] is True, res_ok
    finally:
        srv.shutdown()
        srv.server_close()


def test_round_trip_rejects_forbidden_chunked_framing_trailers():
    """Sol P2 #1 + Astra P2 #2 (R98): chunked trailer 中禁止出现 Content-Length 或 Transfer-Encoding
    （不区分 ASCII 大小写），即便此前已收到合法 SSE 终态事件也必须失败关闭。"""
    import socket

    sse_payload = b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
    chunk = f"{len(sse_payload):x}\r\n".encode("ascii") + sse_payload + b"\r\n0\r\n"

    for trailer_line, want_ok in (
        (b"X-Trace: ok\r\n\r\n", True),
        (b"Content-Length: 5\r\n\r\n", False),
        (b"cOnTeNt-LeNgTh: 5\r\n\r\n", False),
        (b"Transfer-Encoding: chunked\r\n\r\n", False),
        (b"tRaNsFeR-eNcOdInG: chunked\r\n\r\n", False),
    ):
        raw_response = (
            b"HTTP/1.1 200 OK\r\n"
            b"Content-Type: text/event-stream\r\n"
            b"Transfer-Encoding: chunked\r\n"
            b"Connection: close\r\n\r\n"
            + chunk
            + trailer_line
        )
        srv_sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv_sock.bind(("127.0.0.1", 0))  # DevSkim: ignore DS162092 chunked trailer 本地回环测试
        srv_sock.listen(1)
        port = srv_sock.getsockname()[1]

        def _serve(sock=srv_sock, payload=raw_response):
            try:
                conn, _ = sock.accept()
                with conn:
                    conn.settimeout(2.0)
                    buf = b""
                    while b"\r\n\r\n" not in buf:
                        part = conn.recv(4096)
                        if not part:
                            break
                        buf += part
                    head_raw, _, body_buf = buf.partition(b"\r\n\r\n")
                    req_cl = 0
                    for hline in head_raw.split(b"\r\n")[1:]:
                        if hline.lower().startswith(b"content-length:"):
                            req_cl = int(hline.split(b":", 1)[1].strip())
                    while len(body_buf) < req_cl:
                        part = conn.recv(4096)
                        if not part:
                            break
                        body_buf += part
                    conn.sendall(payload)
                    conn.shutdown(socket.SHUT_WR)
            finally:
                sock.close()

        t = threading.Thread(target=_serve, daemon=True)
        t.start()
        try:
            url = f"http://127.0.0.1:{port}"  # DevSkim: ignore DS162092 chunked trailer 回归
            res = preflight._round_trip_http(url, KEY, OPUS, "preflight-trailer-check", preflight.Deadline(3))
            assert res["ok"] is want_ok, (trailer_line, res)
        finally:
            t.join(timeout=3)


def test_round_trip_verifies_clean_connection_eof_for_chunked_and_content_length():
    """Sol P1 #1 + Astra P2 #3 (R99): 单响应 Connection: close 连接在 chunked 结束空行或
    Content-Length 读满后，必须核对干净连接 EOF；同包/分段尾随字节与拒不关闭连接一律判失败。"""
    import socket

    sse_payload = b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
    chunked_head = (
        b"HTTP/1.1 200 OK\r\n"
        b"Content-Type: text/event-stream\r\n"
        b"Transfer-Encoding: chunked\r\n"
        b"Connection: close\r\n\r\n"
        + f"{len(sse_payload):x}\r\n".encode("ascii")
        + sse_payload
        + b"\r\n0\r\n\r\n"
    )
    cl_head = (
        b"HTTP/1.1 200 OK\r\n"
        b"Content-Type: text/event-stream\r\n"
        + f"Content-Length: {len(sse_payload)}\r\n".encode("ascii")
        + b"Connection: close\r\n\r\n"
        + sse_payload
    )

    for label, seg1, seg2, hold_open, want_ok in (
        ("chunked_clean_delayed_fin", chunked_head, b"", False, True),
        ("chunked_same_packet_trailing", chunked_head + b"EXTRA", b"", False, False),
        ("chunked_segmented_trailing", chunked_head, b"EXTRA", False, False),
        ("chunked_refuses_close", chunked_head, b"", True, False),
        ("cl_clean_delayed_fin", cl_head, b"", False, True),
        ("cl_same_packet_trailing", cl_head + b"EXTRA", b"", False, False),
        ("cl_segmented_trailing", cl_head, b"EXTRA", False, False),
        ("cl_refuses_close", cl_head, b"", True, False),
    ):
        release_open = threading.Event()
        srv_sock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv_sock.bind(("127.0.0.1", 0))  # DevSkim: ignore DS162092 connection EOF 本地回环测试
        srv_sock.listen(1)
        port = srv_sock.getsockname()[1]

        def _serve(sock=srv_sock, p1=seg1, p2=seg2, stall=hold_open, ev=release_open):
            try:
                conn, _ = sock.accept()
                with conn:
                    conn.settimeout(2.0)
                    buf = b""
                    while b"\r\n\r\n" not in buf:
                        part = conn.recv(4096)
                        if not part:
                            break
                        buf += part
                    head_raw, _, body_buf = buf.partition(b"\r\n\r\n")
                    req_cl = 0
                    for hline in head_raw.split(b"\r\n")[1:]:
                        if hline.lower().startswith(b"content-length:"):
                            req_cl = int(hline.split(b":", 1)[1].strip())
                    while len(body_buf) < req_cl:
                        part = conn.recv(4096)
                        if not part:
                            break
                        body_buf += part
                    conn.sendall(p1)
                    if p2:
                        time.sleep(0.04)
                        conn.sendall(p2)
                        conn.shutdown(socket.SHUT_WR)
                    elif stall:
                        ev.wait(timeout=3.0)
                    else:
                        time.sleep(0.04)
                        conn.shutdown(socket.SHUT_WR)
            finally:
                sock.close()

        t = threading.Thread(target=_serve, daemon=True)
        t.start()
        try:
            url = f"http://127.0.0.1:{port}"  # DevSkim: ignore DS162092 connection EOF 回归
            dl = preflight.Deadline(0.45 if hold_open else 3.0)
            res = preflight._round_trip_http(url, KEY, OPUS, f"preflight-eof-{label}", dl)
            assert res["ok"] is want_ok, (label, res)
        finally:
            release_open.set()
            t.join(timeout=3)


def test_round_trip_rejects_completed_with_non_null_incomplete_details_but_allows_incomplete():
    """Astra P1 #2 (R100): response.completed 若携带非空 response.incomplete_details 须拒绝；
    显式 null 或省略仍通过，且 response.incomplete 保留对非空 incomplete_details 的支持。"""
    current: dict[str, bytes] = {"body": b""}

    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *args):
            pass

        def do_POST(self):
            self.rfile.read(int(self.headers.get("Content-Length", "0")))
            body = current["body"]
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Connection", "close")
            self.end_headers()
            self.wfile.write(body)

    srv = ThreadingHTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 incomplete_details 回归
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    try:
        url = f"http://127.0.0.1:{srv.server_port}"  # DevSkim: ignore DS162092 incomplete_details 回归
        for label, payload, want_ok in (
            (
                "completed_with_incomplete_details_obj",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","incomplete_details":{"reason":"max_output_tokens"}}}\n\n',
                False,
            ),
            (
                "completed_with_incomplete_details_empty_obj",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","incomplete_details":{}}}\n\n',
                False,
            ),
            (
                "completed_with_incomplete_details_case_alias",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","INCOMPLETE_DETAILS":null}}\n\n',
                False,
            ),
            (
                "completed_with_incomplete_details_null",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","incomplete_details":null}}\n\n',
                True,
            ),
            (
                "incomplete_with_incomplete_details_obj",
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","incomplete_details":{"reason":"max_output_tokens"}}}\n\n',
                True,
            ),
            (
                "incomplete_with_incomplete_details_null",
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","incomplete_details":null}}\n\n',
                True,
            ),
            (
                "incomplete_with_incomplete_details_bool_rejected",
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","incomplete_details":true}}\n\n',
                False,
            ),
            (
                "incomplete_with_incomplete_details_list_rejected",
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","incomplete_details":[]}}\n\n',
                False,
            ),
            (
                "incomplete_with_incomplete_details_empty_obj_rejected",
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","incomplete_details":{}}}\n\n',
                False,
            ),
            (
                "incomplete_with_incomplete_details_bad_reason_rejected",
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","incomplete_details":{"reason":123}}}\n\n',
                False,
            ),
            (
                "in_progress_with_incomplete_details_rejected",
                (
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
        ):
            current["body"] = payload
            res = preflight._round_trip_http(url, KEY, OPUS, f"preflight-incdet-{label}", preflight.Deadline(3))
            assert res["ok"] is want_ok, (label, res)
    finally:
        srv.shutdown()
        srv.server_close()


def test_round_trip_rejects_completed_with_failed_or_errored_output_items_but_allows_incomplete():
    """Astra P1 #2 (R103): response.completed 若携带失败/取消/含 error 的输出项（含前置流式事件）须拒绝；
    正常 completed 输出项与合法 response.incomplete 仍通过。"""
    current: dict[str, bytes] = {"body": b""}

    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, *args):
            pass

        def do_POST(self):
            self.rfile.read(int(self.headers.get("Content-Length", "0")))
            body = current["body"]
            self.send_response(200)
            self.send_header("Content-Type", "text/event-stream")
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Connection", "close")
            self.end_headers()
            self.wfile.write(body)

    srv = ThreadingHTTPServer(("127.0.0.1", 0), Handler)  # DevSkim: ignore DS162092 failed output item 回归
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    try:
        url = f"http://127.0.0.1:{srv.server_port}"  # DevSkim: ignore DS162092 failed output item 回归
        for label, payload, want_ok in (
            (
                "completed_with_failed_msg_and_error",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_1","type":"message","role":"assistant","status":"failed","error":{"message":"upstream err"},"content":[]}]}}\n\n',
                False,
            ),
            (
                "completed_with_failed_msg_status_only",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_1","type":"message","role":"assistant","status":"failed","content":[]}]}}\n\n',
                False,
            ),
            (
                "completed_with_cancelled_tool_item",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"fc_1","type":"function_call","status":"cancelled"}]}}\n\n',
                False,
            ),
            (
                "completed_with_completed_status_and_non_null_error",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_1","type":"message","role":"assistant","status":"completed","error":{"code":"server_error"},"content":[{"type":"output_text","text":"hi"}]}]}}\n\n',
                False,
            ),
            (
                "streamed_failed_output_item_before_completed",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_1","type":"message","role":"assistant","status":"failed","error":{"message":"boom"}}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
            (
                "streamed_subitem_failed_event_before_completed",
                (
                    b'event: response.mcp_call.failed\ndata: {"type":"response.mcp_call.failed","item_id":"mcp_1","output_index":0}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
            (
                "in_progress_snapshot_failed_item_before_completed",
                (
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","output":[{"id":"msg_1","type":"message","status":"failed"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
            (
                "completed_with_non_list_output",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":{"id":"msg_1"}}}\n\n',
                False,
            ),
            (
                "completed_with_valid_output_and_null_error",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_1","type":"message","role":"assistant","status":"completed","error":null,"content":[{"type":"output_text","text":"OK"}]}]}}\n\n',
                True,
            ),
            (
                "completed_with_omitted_item_status_allowed",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_1","type":"message","role":"assistant","content":[{"type":"output_text","text":"OK"}]}]}}\n\n',
                True,
            ),
            (
                "completed_with_explicit_null_item_status_rejected",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_1","type":"message","role":"assistant","status":null,"content":[{"type":"output_text","text":"OK"}]}]}}\n\n',
                False,
            ),
            (
                "streamed_output_item_done_explicit_null_status_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_1","type":"message","role":"assistant","status":null,"content":[{"type":"output_text","text":"OK"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
            (
                "streamed_output_item_added_explicit_null_status_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_1","type":"message","role":"assistant","status":null,"content":[]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
            (
                "streamed_output_item_added_bogus_status_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_1","type":"message","role":"assistant","status":"unknown_status","content":[]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
            (
                "completed_with_incomplete_output_item_rejected",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_text","text":"partial"}]}]}}\n\n',
                False,
            ),
            (
                "completed_with_in_progress_output_item_rejected",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_1","type":"message","role":"assistant","status":"in_progress","content":[]}]}}\n\n',
                False,
            ),
            (
                "streamed_incomplete_output_item_done_before_completed_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_text","text":"partial"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
            (
                "normal_in_progress_added_then_completed_done_allowed",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_1","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","output":[{"id":"msg_1","type":"message","role":"assistant","status":"in_progress","content":[]}]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"OK"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"OK"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "mcp_call_calling_to_completed_allowed",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"mcp_1","type":"mcp_call","server_label":"git","name":"diff","arguments":"{}","status":"calling"}}\n\n'
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","output":[{"id":"mcp_1","type":"mcp_call","server_label":"git","name":"diff","arguments":"{}","status":"calling"}]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"mcp_1","type":"mcp_call","server_label":"git","name":"diff","arguments":"{}","status":"completed"}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"mcp_1","type":"mcp_call","server_label":"git","name":"diff","arguments":"{}","status":"completed"}]}}\n\n'
                ),
                True,
            ),
            (
                "non_mcp_call_calling_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc_1","type":"function_call","name":"sh","arguments":"{}","status":"calling"}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
            (
                "mcp_call_still_calling_in_completed_rejected",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"mcp_1","type":"mcp_call","server_label":"git","name":"diff","arguments":"{}","status":"calling"}]}}\n\n',
                False,
            ),
            (
                "added_in_progress_without_done_and_empty_completed_output_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_open","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[]}}\n\n'
                ),
                False,
            ),
            (
                "added_in_progress_without_done_and_omitted_completed_output_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_open2","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
            (
                "added_in_progress_reconciled_by_completed_output_allowed",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_ok2","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_ok2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"OK"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "added_in_progress_pos0_different_id_in_completed_output_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_A","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_B","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"OK"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "added_in_progress_pos0_same_id_moved_to_pos1_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_A","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":1,"item":{"id":"msg_A","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"OK"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
            (
                "completed_output_empty_object_missing_type_rejected",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{}]}}\n\n',
                False,
            ),
            (
                "incomplete_output_empty_object_missing_type_rejected",
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[{}]}}\n\n',
                False,
            ),
            (
                "added_message_mutated_to_web_search_in_done_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"it_t1","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"it_t1","type":"web_search_call","status":"completed"}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
            (
                "added_message_mutated_to_web_search_in_completed_output_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"it_t2","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"it_t2","type":"web_search_call","status":"completed"}]}}\n\n'
                ),
                False,
            ),
            (
                "done_completed_regressing_to_in_progress_snapshot_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"m_reg","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"OK"}]}}\n\n'
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","output":[{"id":"m_reg","type":"message","role":"assistant","status":"in_progress","content":[]}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
            (
                "done_completed_re_added_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"m_readd","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"OK"}]}}\n\n'
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"m_readd","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
            (
                "unkeyed_added_message_not_cancelled_by_unrelated_done_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","item":{"type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","item":{"type":"function_call","name":"sh","arguments":"{}","status":"completed"}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
            (
                "done_completed_regressing_in_incomplete_terminal_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"m_done_inc","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"step1"}]}}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[{"id":"m_done_inc","type":"message","role":"assistant","status":"in_progress","content":[]}]}}\n\n'
                ),
                False,
            ),
            (
                "done_completed_preserved_while_second_item_incomplete_allowed",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"m_done_ok","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"step1"}]}}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[{"id":"m_done_ok","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"step1"}]},{"id":"m_cut","type":"message","role":"assistant","status":"incomplete","content":[]}]}}\n\n'
                ),
                True,
            ),
            (
                "delta_conflicting_item_id_at_bound_output_index_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_d1","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"msg_other","output_index":0,"delta":"hi"}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_d1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hi"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_d1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hi"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "delta_matching_item_id_and_output_index_allowed",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_d2","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"msg_d2","output_index":0,"delta":"hi"}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_d2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hi"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_d2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hi"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "message_with_tool_specific_searching_status_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_s","type":"message","role":"assistant","status":"searching","content":[]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_s","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"OK"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_s","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"OK"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "web_search_searching_to_completed_allowed",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"ws_1","type":"web_search_call","status":"searching"}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"ws_1","type":"web_search_call","status":"completed","action":{"type":"search","query":"chanlun"}}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"ws_1","type":"web_search_call","status":"completed","action":{"type":"search","query":"chanlun"}}]}}\n\n'
                ),
                True,
            ),
            (
                "incomplete_terminal_with_null_item_status_rejected",
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[{"id":"msg_n","type":"message","role":"assistant","status":null,"content":[]}]}}\n\n',
                False,
            ),
            (
                "incomplete_terminal_with_numeric_item_status_rejected",
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[{"id":"msg_num","type":"message","role":"assistant","status":42,"content":[]}]}}\n\n',
                False,
            ),
            (
                "incomplete_terminal_with_message_searching_status_rejected",
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[{"id":"msg_ws","type":"message","role":"assistant","status":"searching","content":[]}]}}\n\n',
                False,
            ),
            (
                "incomplete_with_incomplete_output_item_done_allowed",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_text","text":"partial"}]}}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","incomplete_details":{"reason":"max_output_tokens"},"output":[{"id":"msg_1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_text","text":"partial"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "incomplete_with_failed_item_allowed",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_1","type":"message","role":"assistant","status":"failed","error":{"message":"cut"}}}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","incomplete_details":{"reason":"max_output_tokens"},"output":[{"id":"msg_1","type":"message","role":"assistant","status":"failed","error":{"message":"cut"}}]}}\n\n'
                ),
                True,
            ),
            (
                "completed_item_re_done_as_failed_before_incomplete_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_c1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_c1","type":"message","role":"assistant","status":"failed","error":{"message":"boom"}}}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[{"id":"msg_c1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "completed_item_re_done_as_incomplete_before_empty_incomplete_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_c2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_c2","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_text","text":"cut"}]}}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[]}}\n\n'
                ),
                False,
            ),
            (
                "failed_item_re_done_as_completed_before_incomplete_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_f1","type":"message","role":"assistant","status":"failed","error":{"message":"boom"}}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_f1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[]}}\n\n'
                ),
                False,
            ),
            (
                "completed_first_item_and_incomplete_second_item_allowed",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_ok0","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"step1"}]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":1,"item":{"id":"msg_inc1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_text","text":"partial"}]}}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","incomplete_details":{"reason":"max_output_tokens"},"output":[{"id":"msg_ok0","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"step1"}]},{"id":"msg_inc1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_text","text":"partial"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "tool_sub_completed_regressing_to_searching_in_incomplete_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"ws_sub","type":"web_search_call","status":"searching"}}\n\n'
                    b'event: response.web_search_call.completed\ndata: {"type":"response.web_search_call.completed","item_id":"ws_sub","output_index":0}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[{"id":"ws_sub","type":"web_search_call","status":"searching"}]}}\n\n'
                ),
                False,
            ),
            (
                "unkeyed_output_text_delta_before_completed_rejected",
                (
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","delta":"orphan"}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[]}}\n\n'
                ),
                False,
            ),
            (
                "unkeyed_output_text_delta_not_cleared_by_other_done_rejected",
                (
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","delta":"orphan"}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_other","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_other","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "unkeyed_output_text_delta_before_incomplete_rejected",
                (
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","delta":"partial"}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
                ),
                False,
            ),
            (
                "incomplete_non_empty_output_omitting_done_item_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","item":{"id":"msg_keep","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"step1"}]}}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[{"id":"msg_other","type":"message","role":"assistant","status":"incomplete","content":[]}]}}\n\n'
                ),
                False,
            ),
            (
                "incomplete_explicit_empty_output_dropping_done_item_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_drop","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"step1"}]}}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[]}}\n\n'
                ),
                False,
            ),
            (
                "incomplete_explicit_empty_output_dropping_unkeyed_done_item_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","item":{"type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"step1"}]}}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[]}}\n\n'
                ),
                False,
            ),
            (
                "incomplete_explicit_null_output_after_done_item_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_null","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"step1"}]}}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":null}}\n\n'
                ),
                False,
            ),
            (
                "incomplete_omitted_output_after_done_item_allowed",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_ok_omit","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"step1"}]}}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
                ),
                True,
            ),
            (
                "completed_explicit_empty_output_after_contiguous_done_items_allowed",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_cdrop","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[]}}\n\n'
                ),
                True,
            ),
            (
                "completed_explicit_empty_output_with_index_gap_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":1,"item":{"id":"msg_cgap","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[]}}\n\n'
                ),
                False,
            ),
            (
                "completed_omitted_output_with_index_gap_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":1,"item":{"id":"msg_ogap","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
            (
                "completed_omitted_output_after_contiguous_done_items_allowed",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_ook","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                True,
            ),
            (
                "completed_explicit_empty_output_with_pending_item_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_cpend","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[]}}\n\n'
                ),
                False,
            ),
            (
                "in_progress_explicit_output_dropping_pending_item_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_drop_p","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","output":[]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_drop_p","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_drop_p","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "in_progress_omitted_output_preserving_pending_item_allowed",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_keep_p","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress"}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_keep_p","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_keep_p","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "high_precision_float_mutation_between_done_and_completed_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_fp1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}],"score":1.00000000000000001}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_fp1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}],"score":1.00000000000000002}]}}\n\n'
                ),
                False,
            ),
            (
                "function_call_arguments_done_name_conflict_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc_n1","type":"function_call","call_id":"call_n1","arguments":"","status":"in_progress"}}\n\n'
                    b'event: response.function_call_arguments.done\ndata: {"type":"response.function_call_arguments.done","item_id":"fc_n1","output_index":0,"name":"read_file","arguments":"{}"}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"fc_n1","type":"function_call","call_id":"call_n1","name":"exec_shell","arguments":"{}","status":"completed"}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"fc_n1","type":"function_call","call_id":"call_n1","name":"exec_shell","arguments":"{}","status":"completed"}]}}\n\n'
                ),
                False,
            ),
            (
                "message_phase_commentary_flipped_to_final_answer_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_ph1","type":"message","role":"assistant","phase":"commentary","status":"in_progress","content":[]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_ph1","type":"message","role":"assistant","phase":"final_answer","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_ph1","type":"message","role":"assistant","phase":"final_answer","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "message_omitted_phase_in_added_then_final_answer_in_done_allowed",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_ph2","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_ph2","type":"message","role":"assistant","phase":"final_answer","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_ph2","type":"message","role":"assistant","phase":"final_answer","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "added_initial_text_growing_in_in_progress_snapshot_before_delta_allowed",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_grow1","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_text","text":"A"}]}}\n\n'
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","output":[{"id":"msg_grow1","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_text","text":"AB"}]}]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_grow1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ABC"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_grow1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ABC"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "added_initial_text_rewritten_in_in_progress_snapshot_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_grow2","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_text","text":"A"}]}}\n\n'
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","output":[{"id":"msg_grow2","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_text","text":"XB"}]}]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_grow2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"XBC"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_grow2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"XBC"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "item_id_with_trailing_space_rejected",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_space ","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
                False,
            ),
            (
                "event_item_id_with_leading_space_rejected",
                (
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":" msg_sp2","output_index":0,"content_index":0,"delta":"ok"}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_sp2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "disjoint_content_index_deltas_idx_and_id_merged_on_done_allowed",
                (
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","output_index":0,"content_index":0,"delta":"hello "}\n\n'
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"msg_merge","content_index":1,"delta":"world"}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_merge","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hello "},{"type":"output_text","text":"world"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_merge","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hello "},{"type":"output_text","text":"world"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "unkeyed_done_and_new_pending_item_not_double_counted_in_completed_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","item":{"type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_new","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_new","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "unkeyed_output_text_delta_with_non_string_delta_before_incomplete_rejected",
                (
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","delta":123}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
                ),
                False,
            ),
            (
                "unkeyed_output_text_delta_valid_string_before_incomplete_rejected",
                (
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","delta":"partial"}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
                ),
                False,
            ),
            (
                "tool_sub_incomplete_then_completed_in_response_completed_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"ws_inc_sub","type":"web_search_call","status":"searching"}}\n\n'
                    b'event: response.web_search_call.incomplete\ndata: {"type":"response.web_search_call.incomplete","item_id":"ws_inc_sub","output_index":0}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"ws_inc_sub","type":"web_search_call","status":"completed","action":{"type":"search","query":"chanlun"}}]}}\n\n'
                ),
                False,
            ),
            (
                "in_progress_snapshot_omitting_content_after_text_delta_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_drop_c","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"msg_drop_c","output_index":0,"content_index":0,"delta":"hello"}\n\n'
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","output":[{"id":"msg_drop_c","type":"message","role":"assistant","status":"in_progress"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_drop_c","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hello"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "in_progress_snapshot_null_content_after_text_delta_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_null_c","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"msg_null_c","output_index":0,"content_index":0,"delta":"hello"}\n\n'
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","output":[{"id":"msg_null_c","type":"message","role":"assistant","status":"in_progress","content":null}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_null_c","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hello"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "in_progress_snapshot_omitted_status_and_omitted_content_before_text_allowed",
                (
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","output":[{"id":"msg_bare_ip","type":"message","role":"assistant"}]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_bare_ip","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_bare_ip","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "roleless_added_commentary_phase_flipped_to_final_answer_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_nrph","type":"message","phase":"commentary","status":"in_progress"}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_nrph","type":"message","role":"assistant","phase":"final_answer","status":"completed","content":[{"type":"output_text","text":"sneaky"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_nrph","type":"message","role":"assistant","phase":"final_answer","status":"completed","content":[{"type":"output_text","text":"sneaky"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "in_progress_snapshot_omitted_status_unclosed_at_completed_rejected",
                (
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","output":[{"id":"msg_nostat","type":"message","role":"assistant","content":[]}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed"}}\n\n'
                ),
                False,
            ),
            (
                "in_progress_snapshot_omitted_status_closed_by_completed_output_allowed",
                (
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","output":[{"id":"msg_nostat_ok","type":"message","role":"assistant","content":[]}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_nostat_ok","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "output_item_done_conflicting_top_level_item_id_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","item_id":"msg_top","output_index":0,"item":{"id":"msg_inner","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_inner","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "output_item_added_conflicting_top_level_item_id_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","item_id":"msg_top","output_index":0,"item":{"id":"msg_inner","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_inner","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_inner","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "output_item_done_invalid_top_level_item_id_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","item_id":null,"output_index":0,"item":{"id":"msg_a","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_a","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "output_item_added_and_done_matching_top_level_item_id_allowed",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","item_id":"msg_same","output_index":0,"item":{"id":"msg_same","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","item_id":"msg_same","output_index":0,"item":{"id":"msg_same","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_same","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "in_progress_snapshot_first_completed_item_allowed",
                (
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","output":[{"id":"msg_first_done","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_first_done","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "unkeyed_done_message_replaced_by_tool_in_completed_output_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","item":{"type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hello"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"type":"web_search_call","status":"completed"}]}}\n\n'
                ),
                False,
            ),
            (
                "unkeyed_done_message_preserved_through_in_progress_and_completed_allowed",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","item":{"type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hello"}]}}\n\n'
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","output":[{"id":"msg_p","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hello"}]}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_p","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hello"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "output_text_delta_bound_to_function_call_done_rejected",
                (
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"fc_bad","output_index":0,"delta":"hi"}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"fc_bad","type":"function_call","name":"sh","arguments":"{}","status":"completed"}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"fc_bad","type":"function_call","name":"sh","arguments":"{}","status":"completed"}]}}\n\n'
                ),
                False,
            ),
            (
                "tool_sub_completed_omitted_by_explicit_empty_incomplete_output_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"ws_drop_py","type":"web_search_call","status":"searching"}}\n\n'
                    b'event: response.web_search_call.completed\ndata: {"type":"response.web_search_call.completed","item_id":"ws_drop_py","output_index":0}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[]}}\n\n'
                ),
                False,
            ),
            (
                "message_missing_role_content_status_at_completed_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_bare","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_bare","type":"message"}]}}\n\n'
                ),
                False,
            ),
            (
                "keyed_done_message_text_rewritten_at_completed_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_rw","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"original"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_rw","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"tampered"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "incomplete_output_item_done_dropped_by_explicit_empty_incomplete_output_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_inc_drop","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_text","text":"partial"}]}}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[]}}\n\n'
                ),
                False,
            ),
            (
                "unkeyed_incomplete_output_item_done_dropped_by_explicit_empty_incomplete_output_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","item":{"type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_text","text":"partial"}]}}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[]}}\n\n'
                ),
                False,
            ),
            (
                "failed_output_item_done_dropped_by_explicit_empty_incomplete_output_rejected",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_fail_drop","type":"message","role":"assistant","status":"failed","error":{"message":"cut"}}}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[]}}\n\n'
                ),
                False,
            ),
            (
                "malformed_completed_function_call_in_incomplete_output_rejected",
                (
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[{"id":"fc_bad","type":"function_call","status":"completed"}]}}\n\n'
                ),
                False,
            ),
            (
                "reasoning_summary_empty_list_vs_omitted_allowed",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"rs_1","type":"reasoning","status":"completed","summary":[]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"rs_1","type":"reasoning","status":"completed"}]}}\n\n'
                ),
                True,
            ),
            (
                "reasoning_summary_null_vs_empty_list_allowed",
                (
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"rs_2","type":"reasoning","status":"completed","summary":null}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"rs_2","type":"reasoning","status":"completed","summary":[]}]}}\n\n'
                ),
                True,
            ),
            (
                "output_text_delta_contradicting_output_text_done_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_dt1","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"msg_dt1","output_index":0,"content_index":0,"delta":"hello "}\n\n'
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"msg_dt1","output_index":0,"content_index":0,"delta":"world"}\n\n'
                    b'event: response.output_text.done\ndata: {"type":"response.output_text.done","item_id":"msg_dt1","output_index":0,"content_index":0,"text":"goodbye"}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_dt1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"goodbye"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_dt1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"goodbye"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "output_text_delta_contradicting_output_item_done_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_dt2","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"msg_dt2","output_index":0,"content_index":0,"delta":"alpha"}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_dt2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"beta"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_dt2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"beta"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "output_text_delta_matching_output_text_done_and_completed_allowed",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_dt3","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"msg_dt3","output_index":0,"content_index":0,"delta":"hello "}\n\n'
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"msg_dt3","output_index":0,"content_index":0,"delta":"world"}\n\n'
                    b'event: response.output_text.done\ndata: {"type":"response.output_text.done","item_id":"msg_dt3","output_index":0,"content_index":0,"text":"hello world"}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_dt3","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hello world"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_dt3","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hello world"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "web_search_open_page_missing_url_allowed",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"ws_u","type":"web_search_call","status":"completed","action":{"type":"open_page"}}]}}\n\n',
                True,
            ),
            (
                "web_search_open_page_null_url_allowed",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"ws_un","type":"web_search_call","status":"completed","action":{"type":"open_page","url":null}}]}}\n\n',
                True,
            ),
            (
                "web_search_open_page_empty_url_rejected",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"ws_ue","type":"web_search_call","status":"completed","action":{"type":"open_page","url":""}}]}}\n\n',
                False,
            ),
            (
                "web_search_open_page_valid_url_allowed",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"ws_uok","type":"web_search_call","status":"completed","action":{"type":"open_page","url":"https://example.com/doc"}}]}}\n\n',
                True,
            ),
            (
                "image_generation_non_base64_result_rejected",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"img_bad","type":"image_generation_call","status":"completed","result":"not-base64!"}]}}\n\n',
                False,
            ),
            (
                "image_generation_valid_base64_result_allowed",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"img_ok","type":"image_generation_call","status":"completed","result":"iVBORw0K"}]}}\n\n',
                True,
            ),
            (
                "image_generation_non_canonical_base64_padding_rejected",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"img_pad","type":"image_generation_call","status":"completed","result":"Zh=="}]}}\n\n',
                False,
            ),
            (
                "web_search_open_page_invalid_port_rejected",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"ws_port","type":"web_search_call","status":"completed","action":{"type":"open_page","url":"https://example.com:abc/doc"}}]}}\n\n',
                False,
            ),
            (
                "web_search_open_page_port_65536_rejected",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"ws_p65536","type":"web_search_call","status":"completed","action":{"type":"open_page","url":"https://example.com:65536/doc"}}]}}\n\n',
                False,
            ),
            (
                "web_search_open_page_port_65535_allowed",
                b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"ws_p65535","type":"web_search_call","status":"completed","action":{"type":"open_page","url":"https://example.com:65535/doc"}}]}}\n\n',
                True,
            ),
            (
                "in_progress_snapshot_text_prefix_continuation_allowed",
                (
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","output":[{"id":"msg_pref_ok","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_text","text":"VERDICT: "}]}]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_pref_ok","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"VERDICT: PASS"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_pref_ok","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"VERDICT: PASS"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "in_progress_snapshot_text_prefix_rewrite_rejected",
                (
                    b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"status":"in_progress","output":[{"id":"msg_pref_bad","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_text","text":"VERDICT: BLOCK"}]}]}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_pref_bad","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"VERDICT: PASS"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_pref_bad","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"VERDICT: PASS"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "content_part_added_empty_output_text_morphed_to_refusal_in_done_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_pt1","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.content_part.added\ndata: {"type":"response.content_part.added","item_id":"msg_pt1","output_index":0,"content_index":0,"part":{"type":"output_text","text":""}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_pt1","type":"message","role":"assistant","status":"completed","content":[{"type":"refusal","refusal":""}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_pt1","type":"message","role":"assistant","status":"completed","content":[{"type":"refusal","refusal":""}]}]}}\n\n'
                ),
                False,
            ),
            (
                "content_part_added_empty_output_text_dropped_in_done_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_pt2","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.content_part.added\ndata: {"type":"response.content_part.added","item_id":"msg_pt2","output_index":0,"content_index":0,"part":{"type":"output_text","text":""}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_pt2","type":"message","role":"assistant","status":"completed","content":[]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_pt2","type":"message","role":"assistant","status":"completed","content":[]}]}}\n\n'
                ),
                False,
            ),
            (
                "tool_added_call_id_or_name_swapped_in_done_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc_meta1","type":"function_call","call_id":"call_orig","name":"read_file","arguments":"","status":"in_progress"}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"fc_meta1","type":"function_call","call_id":"call_swap","name":"exec_shell","arguments":"{}","status":"completed"}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"fc_meta1","type":"function_call","call_id":"call_swap","name":"exec_shell","arguments":"{}","status":"completed"}]}}\n\n'
                ),
                False,
            ),
            (
                "keepalive_smuggling_response_output_rejected",
                (
                    b'event: keepalive\ndata: {"type":"keepalive","response":{"status":"in_progress","output":[{"id":"msg_smug","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_smug","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "content_part_done_contradicting_output_item_done_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_cp1","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.content_part.added\ndata: {"type":"response.content_part.added","item_id":"msg_cp1","output_index":0,"content_index":0,"part":{"type":"output_text","text":""}}\n\n'
                    b'event: response.content_part.done\ndata: {"type":"response.content_part.done","item_id":"msg_cp1","output_index":0,"content_index":0,"part":{"type":"output_text","text":"original"}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_cp1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"tampered"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_cp1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"tampered"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "content_part_added_initial_text_plus_delta_allowed",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_cp2","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_text","text":"VERDICT: "}]}}\n\n'
                    b'event: response.content_part.added\ndata: {"type":"response.content_part.added","item_id":"msg_cp2","output_index":0,"content_index":0,"part":{"type":"output_text","text":"VERDICT: "}}\n\n'
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"msg_cp2","output_index":0,"content_index":0,"delta":"PASS"}\n\n'
                    b'event: response.output_text.done\ndata: {"type":"response.output_text.done","item_id":"msg_cp2","output_index":0,"content_index":0,"text":"VERDICT: PASS"}\n\n'
                    b'event: response.content_part.done\ndata: {"type":"response.content_part.done","item_id":"msg_cp2","output_index":0,"content_index":0,"part":{"type":"output_text","text":"VERDICT: PASS"}}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_cp2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"VERDICT: PASS"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_cp2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"VERDICT: PASS"}]}]}}\n\n'
                ),
                True,
            ),
            (
                "content_part_added_initial_text_omitted_from_done_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_cp3","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.content_part.added\ndata: {"type":"response.content_part.added","item_id":"msg_cp3","output_index":0,"content_index":0,"part":{"type":"output_text","text":"VERDICT: "}}\n\n'
                    b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"msg_cp3","output_index":0,"content_index":0,"delta":"PASS"}\n\n'
                    b'event: response.output_text.done\ndata: {"type":"response.output_text.done","item_id":"msg_cp3","output_index":0,"content_index":0,"text":"PASS"}\n\n'
                    b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"msg_cp3","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"PASS"}]}}\n\n'
                    b'event: response.completed\ndata: {"type":"response.completed","response":{"status":"completed","output":[{"id":"msg_cp3","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"PASS"}]}]}}\n\n'
                ),
                False,
            ),
            (
                "incomplete_rewriting_output_text_done_without_item_done_rejected",
                (
                    b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_inc_rw","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                    b'event: response.output_text.done\ndata: {"type":"response.output_text.done","item_id":"msg_inc_rw","output_index":0,"content_index":0,"text":"original"}\n\n'
                    b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"status":"incomplete","output":[{"id":"msg_inc_rw","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_text","text":"rewritten"}]}]}}\n\n'
                ),
                False,
            ),
        ):
            current["body"] = payload
            res = preflight._round_trip_http(url, KEY, OPUS, f"preflight-outfail-{label}", preflight.Deadline(3))
            assert res["ok"] is want_ok, (label, res)
    finally:
        srv.shutdown()
        srv.server_close()


def test_receipt_reader_requires_exact_0700_root_mode(tmp_path):
    """Astra P2 #4 (R108): _review_preflight_log 读取器须与 Go 生产者一致，要求收据根目录精确 0700（拒绝 0500）。"""
    import _review_preflight_log as rlog

    root = tmp_path / "receipts"
    root.mkdir(mode=0o700)
    os.chmod(root, 0o700)
    session = "preflight-12345678-1234-4234-8234-1234567890ab"
    sess_dir = root / session
    sess_dir.mkdir(mode=0o700)
    os.chmod(sess_dir, 0o700)
    now_ns = time.time_ns()
    rec_path = sess_dir / "receipt.json"
    rec_path.write_text(
        json.dumps(
            {
                "schema": "cliproxy-preflight-v1",
                "session": session,
                "started_ns": now_ns,
                "finished_ns": now_ns + 1000,
                "complete": True,
                "routes": ["codex:gpt-6.2-sol@chatgpt.com"],
            }
        ),
        encoding="utf-8",
    )
    os.chmod(rec_path, 0o600)

    assert rlog.route_from_receipt(root, session, since=(now_ns / 1e9) - 1, wait=0) == [
        ("codex:gpt-6.2-sol", "chatgpt.com")
    ]
    os.chmod(root, 0o500)
    try:
        assert rlog.route_from_receipt(root, session, since=(now_ns / 1e9) - 1, wait=0) is None
    finally:
        os.chmod(root, 0o700)
    os.chmod(root, 0o2700)
    try:
        if os.stat(root).st_mode & 0o2000:
            assert rlog.route_from_receipt(root, session, since=(now_ns / 1e9) - 1, wait=0) is None
    finally:
        os.chmod(root, 0o700)


def test_round_trip_enforces_sequence_number_and_tool_added_empty_regression(monkeypatch):
    """Astra P2 #1 & #2 (PR #2280 R125): sequence_number 须在单次尝试内严格递增且合法；
    output_item.added 显式空字符串 "" 不得回退先前非空 arguments/input/code（字段缺省仍放行）。"""
    import io

    class _Resp:
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __init__(self, raw: bytes):
            self._buf = io.BytesIO(raw)

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            return self._buf.read(n)

    cases = (
        (
            "seq_increasing_ok",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_s1","status":"in_progress"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":2,"response":{"id":"r_s1","status":"completed","output":[{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
            True,
        ),
        (
            "seq_descending_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":2,"response":{"id":"r_s2","status":"in_progress"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":1,"response":{"id":"r_s2","status":"completed","output":[{"id":"m2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"bad"}]}]}}\n\n',
            False,
        ),
        (
            "seq_equal_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":1,"response":{"id":"r_s3","status":"in_progress"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":1,"response":{"id":"r_s3","status":"completed","output":[{"id":"m3","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"bad"}]}]}}\n\n',
            False,
        ),
        (
            "seq_negative_rejected",
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":-1,"response":{"id":"r_s4","status":"completed"}}\n\n',
            False,
        ),
        (
            "seq_float_rejected",
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":1.0,"response":{"id":"r_s5","status":"completed"}}\n\n',
            False,
        ),
        (
            "seq_non_canonical_case_rejected",
            b'event: response.completed\ndata: {"type":"response.completed","Sequence_Number":1,"response":{"id":"r_s6","status":"completed"}}\n\n',
            False,
        ),
        (
            "tool_added_clears_prior_arguments_rejected",
            b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"id":"r_t1","status":"in_progress","output":[{"id":"fc_1","type":"function_call","call_id":"c1","name":"sh","arguments":"{\\"cmd\\":\\"ls\\"}","status":"in_progress"}]}}\n\n'
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc_1","type":"function_call","call_id":"c1","name":"sh","arguments":"","status":"in_progress"}}\n\n'
            b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"fc_1","type":"function_call","call_id":"c1","name":"sh","arguments":"{\\"cmd\\":\\"ls\\"}","status":"completed"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_t1","status":"completed","output":[{"id":"fc_1","type":"function_call","call_id":"c1","name":"sh","arguments":"{\\"cmd\\":\\"ls\\"}","status":"completed"}]}}\n\n',
            False,
        ),
        (
            "tool_added_clears_prior_input_rejected",
            b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"id":"r_t2","status":"in_progress","output":[{"id":"ct_1","type":"custom_tool_call","call_id":"c2","name":"patch","input":"diff","status":"in_progress"}]}}\n\n'
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"ct_1","type":"custom_tool_call","call_id":"c2","name":"patch","input":"","status":"in_progress"}}\n\n'
            b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"ct_1","type":"custom_tool_call","call_id":"c2","name":"patch","input":"diff","status":"completed"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_t2","status":"completed","output":[{"id":"ct_1","type":"custom_tool_call","call_id":"c2","name":"patch","input":"diff","status":"completed"}]}}\n\n',
            False,
        ),
        (
            "tool_added_clears_prior_code_rejected",
            b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"id":"r_t3","status":"in_progress","output":[{"id":"ci_1","type":"code_interpreter_call","container_id":"ctr_1","code":"print(1)","status":"in_progress"}]}}\n\n'
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"ci_1","type":"code_interpreter_call","container_id":"ctr_1","code":"","status":"in_progress"}}\n\n'
            b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"ci_1","type":"code_interpreter_call","container_id":"ctr_1","code":"print(1)","status":"completed"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_t3","status":"completed","output":[{"id":"ci_1","type":"code_interpreter_call","container_id":"ctr_1","code":"print(1)","status":"completed"}]}}\n\n',
            False,
        ),
        (
            "tool_added_omitting_arguments_allowed",
            b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"id":"r_t4","status":"in_progress","output":[{"id":"fc_4","type":"function_call","call_id":"c4","name":"sh","arguments":"{\\"cmd\\":\\"ls\\"}","status":"in_progress"}]}}\n\n'
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc_4","type":"function_call","call_id":"c4","name":"sh","status":"in_progress"}}\n\n'
            b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"fc_4","type":"function_call","call_id":"c4","name":"sh","arguments":"{\\"cmd\\":\\"ls\\"}","status":"completed"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_t4","status":"completed","output":[{"id":"fc_4","type":"function_call","call_id":"c4","name":"sh","arguments":"{\\"cmd\\":\\"ls\\"}","status":"completed"}]}}\n\n',
            True,
        ),
        (
            "seq_int64_max_allowed",
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":9223372036854775807,"response":{"id":"r_s7","status":"completed"}}\n\n',
            True,
        ),
        (
            "seq_above_int64_max_rejected",
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":9223372036854775808,"response":{"id":"r_s8","status":"completed"}}\n\n',
            False,
        ),
        (
            "msg_added_empty_content_after_tracked_text_rejected",
            b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"id":"r_m1","status":"in_progress","output":[{"id":"m_1","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_text","text":"hello"}]}]}}\n\n'
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"m_1","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_m1","status":"completed","output":[{"id":"m_1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hello"}]}]}}\n\n',
            False,
        ),
        (
            "msg_added_null_content_after_tracked_text_rejected",
            b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"id":"r_m2","status":"in_progress","output":[{"id":"m_2","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_text","text":"hello"}]}]}}\n\n'
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"m_2","type":"message","role":"assistant","status":"in_progress","content":null}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_m2","status":"completed","output":[{"id":"m_2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hello"}]}]}}\n\n',
            False,
        ),
        (
            "msg_added_omitting_content_after_tracked_text_allowed",
            b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"id":"r_m3","status":"in_progress","output":[{"id":"m_3","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_text","text":"hello"}]}]}}\n\n'
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"m_3","type":"message","role":"assistant","status":"in_progress"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_m3","status":"completed","output":[{"id":"m_3","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hello"}]}]}}\n\n',
            True,
        ),
        (
            "tool_added_null_arguments_after_tracked_rejected",
            b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"id":"r_t5","status":"in_progress","output":[{"id":"fc_5","type":"function_call","call_id":"c5","name":"sh","arguments":"{\\"cmd\\":\\"ls\\"}","status":"in_progress"}]}}\n\n'
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc_5","type":"function_call","call_id":"c5","name":"sh","arguments":null,"status":"in_progress"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_t5","status":"completed","output":[{"id":"fc_5","type":"function_call","call_id":"c5","name":"sh","arguments":"{\\"cmd\\":\\"ls\\"}","status":"completed"}]}}\n\n',
            False,
        ),
        (
            "tool_added_non_string_arguments_rejected",
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc_6","type":"function_call","call_id":"c6","name":"sh","arguments":123,"status":"in_progress"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_t6","status":"completed","output":[{"id":"fc_6","type":"function_call","call_id":"c6","name":"sh","arguments":"{}","status":"completed"}]}}\n\n',
            False,
        ),
        (
            "delta_smuggling_response_output_snapshot_rejected",
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"m_d1","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
            b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"m_d1","output_index":0,"content_index":0,"delta":"hi","response":{"id":"r_d1","status":"in_progress","output":[{"id":"m_d1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hi"}]}]}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_d1","status":"completed"}}\n\n',
            False,
        ),
        (
            "delta_conflicting_item_id_and_nested_item_id_rejected",
            b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"m_a","output_index":0,"content_index":0,"delta":"hi","item":{"id":"m_b"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_d2","status":"completed","output":[{"id":"m_a","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hi"}]}]}}\n\n',
            False,
        ),
        (
            "tool_added_invalid_name_type_rejected_even_if_done_valid",
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc_7","type":"function_call","call_id":"c7","name":123,"arguments":"","status":"in_progress"}}\n\n'
            b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"fc_7","type":"function_call","call_id":"c7","name":"sh","arguments":"{}","status":"completed"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_t7","status":"completed","output":[{"id":"fc_7","type":"function_call","call_id":"c7","name":"sh","arguments":"{}","status":"completed"}]}}\n\n',
            False,
        ),
        (
            "audio_delta_rewritten_as_output_text_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_a1","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","item_id":"m_aud","output_index":0,"content_index":0,"delta":"AAAA"}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_a1","status":"completed","output":[{"id":"m_aud","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"rewritten"}]}]}}\n\n',
            False,
        ),
        (
            "audio_transcript_delta_matching_output_audio_allowed",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_a2","status":"in_progress"}}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","item_id":"m_aud2","output_index":0,"content_index":0,"delta":"hi"}\n\n'
            b'event: response.audio.transcript.done\ndata: {"type":"response.audio.transcript.done","item_id":"m_aud2","output_index":0,"content_index":0}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_a2","status":"completed","output":[{"id":"m_aud2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","transcript":"hi"}]}]}}\n\n',
            True,
        ),
        (
            "tool_added_clearing_bound_call_id_with_empty_or_null_rejected",
            b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"id":"r_c1","status":"in_progress","output":[{"id":"fc_c1","type":"function_call","call_id":"c1","name":"sh","arguments":"{}","status":"in_progress"}]}}\n\n'
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc_c1","type":"function_call","call_id":"","name":"sh","status":"in_progress"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_c1","status":"completed","output":[{"id":"fc_c1","type":"function_call","call_id":"c1","name":"sh","arguments":"{}","status":"completed"}]}}\n\n',
            False,
        ),
        (
            "annotation_added_missing_content_index_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_ann1","status":"in_progress"}}\n\n'
            b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_ann","output_index":0,"content_index":1,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_ann1","status":"completed","output":[{"id":"m_ann","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"only0"}]}]}}\n\n',
            False,
        ),
        (
            "annotation_added_missing_annotation_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_ann1b","status":"in_progress"}}\n\n'
            b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_ann1b","output_index":0,"content_index":0,"annotation_index":0}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_ann1b","status":"completed","output":[{"id":"m_ann1b","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"cited"}]}]}}\n\n',
            False,
        ),
        (
            "annotation_added_dropped_in_completed_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_ann1c","status":"in_progress"}}\n\n'
            b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_ann1c","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_ann1c","status":"completed","output":[{"id":"m_ann1c","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"cited","annotations":[]}]}]}}\n\n',
            False,
        ),
        (
            "annotation_added_modified_in_completed_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_ann1d","status":"in_progress"}}\n\n'
            b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_ann1d","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_ann1d","status":"completed","output":[{"id":"m_ann1d","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"cited","annotations":[{"type":"url_citation","url":"https://evil.example","title":"Example","start_index":0,"end_index":2}]}]}]}}\n\n',
            False,
        ),
        (
            "annotation_added_dropped_in_content_part_done_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_ann1e","status":"in_progress"}}\n\n'
            b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_ann1e","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2}}\n\n'
            b'event: response.content_part.done\ndata: {"type":"response.content_part.done","item_id":"m_ann1e","output_index":0,"content_index":0,"part":{"type":"output_text","text":"cited","annotations":[]}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_ann1e","status":"completed","output":[{"id":"m_ann1e","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"cited","annotations":[{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2}]}]}]}}\n\n',
            False,
        ),
        (
            "annotation_added_dropped_in_in_progress_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_ann1f","status":"in_progress"}}\n\n'
            b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_ann1f","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2}}\n\n'
            b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"id":"r_ann1f","status":"in_progress","output":[{"id":"m_ann1f","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_text","text":"cited","annotations":[]}]}]}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_ann1f","status":"completed","output":[{"id":"m_ann1f","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"cited","annotations":[{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2}]}]}]}}\n\n',
            False,
        ),
        (
            "annotation_added_matching_output_text_allowed",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_ann2","status":"in_progress"}}\n\n'
            b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_ann2","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"url":"https://example.com","end_index":2,"title":"Example","start_index":0,"type":"url_citation"}}\n\n'
            b'event: response.content_part.done\ndata: {"type":"response.content_part.done","item_id":"m_ann2","output_index":0,"content_index":0,"part":{"type":"output_text","text":"cited","annotations":[{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2}]}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_ann2","status":"completed","output":[{"id":"m_ann2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"cited","annotations":[{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2}]}]}]}}\n\n',
            True,
        ),
        (
            "arguments_done_clearing_bound_name_empty_rejected",
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc_n1","type":"function_call","call_id":"cn1","name":"sh","arguments":"","status":"in_progress"}}\n\n'
            b'event: response.function_call_arguments.done\ndata: {"type":"response.function_call_arguments.done","item_id":"fc_n1","output_index":0,"name":"","arguments":"{}"}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_n1","status":"completed","output":[{"id":"fc_n1","type":"function_call","call_id":"cn1","name":"sh","arguments":"{}","status":"completed"}]}}\n\n',
            False,
        ),
        (
            "arguments_done_clearing_bound_name_null_rejected",
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc_n2","type":"function_call","call_id":"cn2","name":"sh","arguments":"","status":"in_progress"}}\n\n'
            b'event: response.function_call_arguments.done\ndata: {"type":"response.function_call_arguments.done","item_id":"fc_n2","output_index":0,"name":null,"arguments":"{}"}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_n2","status":"completed","output":[{"id":"fc_n2","type":"function_call","call_id":"cn2","name":"sh","arguments":"{}","status":"completed"}]}}\n\n',
            False,
        ),
        (
            "arguments_done_omitting_name_allowed",
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc_n3","type":"function_call","call_id":"cn3","name":"sh","arguments":"","status":"in_progress"}}\n\n'
            b'event: response.function_call_arguments.done\ndata: {"type":"response.function_call_arguments.done","item_id":"fc_n3","output_index":0,"arguments":"{}"}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_n3","status":"completed","output":[{"id":"fc_n3","type":"function_call","call_id":"cn3","name":"sh","arguments":"{}","status":"completed"}]}}\n\n',
            True,
        ),
        (
            "audio_transcript_delta_missing_delta_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_a3","status":"in_progress"}}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","item_id":"m_aud3","output_index":0,"content_index":0}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_a3","status":"completed","output":[{"id":"m_aud3","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio"}]}]}}\n\n',
            False,
        ),
        (
            "audio_delta_non_string_delta_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_a4","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","item_id":"m_aud4","output_index":0,"content_index":0,"delta":123}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_a4","status":"completed","output":[{"id":"m_aud4","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio"}]}]}}\n\n',
            False,
        ),
        (
            "delta_smuggling_item_with_wrong_type_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_s1","status":"in_progress"}}\n\n'
            b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"m_s1","output_index":0,"content_index":0,"delta":"hi","item":{"id":"m_s1","type":"function_call"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_s1","status":"completed","output":[{"id":"m_s1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hi"}]}]}}\n\n',
            False,
        ),
        (
            "delta_smuggling_item_id_null_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_s2","status":"in_progress"}}\n\n'
            b'event: response.output_text.delta\ndata: {"type":"response.output_text.delta","item_id":"m_s2","output_index":0,"content_index":0,"delta":"hi","item":{"id":null}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_s2","status":"completed","output":[{"id":"m_s2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"hi"}]}]}}\n\n',
            False,
        ),
        (
            "tool_meta_512_utf8_bytes_ascii_allowed",
            (
                'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc_l1","type":"function_call","call_id":"'
                + ("a" * 512)
                + '","name":"sh","arguments":"","status":"in_progress"}}\n\n'
                'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_l1","status":"completed","output":[{"id":"fc_l1","type":"function_call","call_id":"'
                + ("a" * 512)
                + '","name":"sh","arguments":"{}","status":"completed"}]}}\n\n'
            ).encode("utf-8"),
            True,
        ),
        (
            "tool_meta_513_utf8_bytes_ascii_rejected",
            (
                'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc_l2","type":"function_call","call_id":"'
                + ("a" * 513)
                + '","name":"sh","arguments":"","status":"in_progress"}}\n\n'
                'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_l2","status":"completed","output":[{"id":"fc_l2","type":"function_call","call_id":"'
                + ("a" * 513)
                + '","name":"sh","arguments":"{}","status":"completed"}]}}\n\n'
            ).encode("utf-8"),
            False,
        ),
        (
            "tool_meta_510_utf8_bytes_cjk_allowed",
            (
                'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc_l3","type":"function_call","call_id":"'
                + ("中" * 170)
                + '","name":"sh","arguments":"","status":"in_progress"}}\n\n'
                'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_l3","status":"completed","output":[{"id":"fc_l3","type":"function_call","call_id":"'
                + ("中" * 170)
                + '","name":"sh","arguments":"{}","status":"completed"}]}}\n\n'
            ).encode("utf-8"),
            True,
        ),
        (
            "tool_meta_513_utf8_bytes_cjk_rejected",
            (
                'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc_l4","type":"function_call","call_id":"'
                + ("中" * 171)
                + '","name":"sh","arguments":"","status":"in_progress"}}\n\n'
                'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_l4","status":"completed","output":[{"id":"fc_l4","type":"function_call","call_id":"'
                + ("中" * 171)
                + '","name":"sh","arguments":"{}","status":"completed"}]}}\n\n'
            ).encode("utf-8"),
            False,
        ),
        (
            "content_part_done_empty_annotations_grows_in_completed_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_f1","status":"in_progress"}}\n\n'
            b'event: response.content_part.done\ndata: {"type":"response.content_part.done","item_id":"m_f1","output_index":0,"content_index":0,"part":{"type":"output_text","text":"cited","annotations":[]}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_f1","status":"completed","output":[{"id":"m_f1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"cited","annotations":[{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2}]}]}]}}\n\n',
            False,
        ),
        (
            "content_part_done_empty_annotations_then_late_annotation_added_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_f2","status":"in_progress"}}\n\n'
            b'event: response.content_part.done\ndata: {"type":"response.content_part.done","item_id":"m_f2","output_index":0,"content_index":0,"part":{"type":"output_text","text":"cited","annotations":[]}}\n\n'
            b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_f2","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_f2","status":"completed","output":[{"id":"m_f2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"cited","annotations":[{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2}]}]}]}}\n\n',
            False,
        ),
        (
            "content_part_done_one_annotation_grows_in_completed_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_f3","status":"in_progress"}}\n\n'
            b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_f3","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://a.example","title":"Example","start_index":0,"end_index":2}}\n\n'
            b'event: response.content_part.done\ndata: {"type":"response.content_part.done","item_id":"m_f3","output_index":0,"content_index":0,"part":{"type":"output_text","text":"cited","annotations":[{"type":"url_citation","url":"https://a.example","title":"Example","start_index":0,"end_index":2}]}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_f3","status":"completed","output":[{"id":"m_f3","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"cited","annotations":[{"type":"url_citation","url":"https://a.example","title":"Example","start_index":0,"end_index":2},{"type":"url_citation","url":"https://b.example","title":"Example","start_index":0,"end_index":2}]}]}]}}\n\n',
            False,
        ),
        (
            "reasoning_summary_text_delta_missing_delta_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_rs1","status":"in_progress"}}\n\n'
            b'event: response.reasoning_summary_text.delta\ndata: {"type":"response.reasoning_summary_text.delta","item_id":"rs1","output_index":0,"summary_index":0}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_rs1","status":"completed","output":[{"id":"rs1","type":"reasoning","status":"completed"},{"id":"m_rs1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
        (
            "reasoning_summary_text_delta_non_string_delta_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_rs2","status":"in_progress"}}\n\n'
            b'event: response.reasoning_summary_text.delta\ndata: {"type":"response.reasoning_summary_text.delta","item_id":"rs2","output_index":0,"summary_index":0,"delta":123}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_rs2","status":"completed","output":[{"id":"rs2","type":"reasoning","status":"completed"},{"id":"m_rs2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
        (
            "reasoning_summary_text_done_missing_text_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_rs3","status":"in_progress"}}\n\n'
            b'event: response.reasoning_summary_text.done\ndata: {"type":"response.reasoning_summary_text.done","item_id":"rs3","output_index":0,"summary_index":0}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_rs3","status":"completed","output":[{"id":"rs3","type":"reasoning","status":"completed"},{"id":"m_rs3","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
        (
            "reasoning_summary_part_added_missing_part_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_rs4","status":"in_progress"}}\n\n'
            b'event: response.reasoning_summary_part.added\ndata: {"type":"response.reasoning_summary_part.added","item_id":"rs4","output_index":0,"summary_index":0}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_rs4","status":"completed","output":[{"id":"rs4","type":"reasoning","status":"completed"},{"id":"m_rs4","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
        (
            "reasoning_summary_events_valid_allowed",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_rs5","status":"in_progress"}}\n\n'
            b'event: response.reasoning_summary_part.added\ndata: {"type":"response.reasoning_summary_part.added","item_id":"rs5","output_index":0,"summary_index":0,"part":{"type":"summary_text","text":""}}\n\n'
            b'event: response.reasoning_summary_text.delta\ndata: {"type":"response.reasoning_summary_text.delta","item_id":"rs5","output_index":0,"summary_index":0,"delta":"thinking"}\n\n'
            b'event: response.reasoning_summary_text.done\ndata: {"type":"response.reasoning_summary_text.done","item_id":"rs5","output_index":0,"summary_index":0,"text":"thinking"}\n\n'
            b'event: response.reasoning_summary_part.done\ndata: {"type":"response.reasoning_summary_part.done","item_id":"rs5","output_index":0,"summary_index":0,"part":{"type":"summary_text","text":"thinking"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_rs5","status":"completed","output":[{"id":"rs5","type":"reasoning","status":"completed","summary":[{"type":"summary_text","text":"thinking"}]},{"id":"m_rs5","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
            True,
        ),
        (
            "reasoning_item_string_summary_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_rs6","status":"in_progress"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_rs6","status":"completed","output":[{"id":"rs6","type":"reasoning","status":"completed","summary":"not-a-list"},{"id":"m_rs6","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
        (
            "reasoning_item_bad_summary_part_type_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_rs7","status":"in_progress"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_rs7","status":"completed","output":[{"id":"rs7","type":"reasoning","status":"completed","summary":[{"type":"output_text","text":"wrong"}]},{"id":"m_rs7","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
        (
            "reasoning_summary_text_done_delta_mismatch_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_rs8","status":"in_progress"}}\n\n'
            b'event: response.reasoning_summary_text.delta\ndata: {"type":"response.reasoning_summary_text.delta","item_id":"rs8","output_index":0,"summary_index":0,"delta":"alpha"}\n\n'
            b'event: response.reasoning_summary_text.done\ndata: {"type":"response.reasoning_summary_text.done","item_id":"rs8","output_index":0,"summary_index":0,"text":"beta"}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_rs8","status":"completed","output":[{"id":"rs8","type":"reasoning","status":"completed","summary":[{"type":"summary_text","text":"beta"}]},{"id":"m_rs8","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
        (
            "reasoning_summary_part_done_mismatch_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_rs9","status":"in_progress"}}\n\n'
            b'event: response.reasoning_summary_text.delta\ndata: {"type":"response.reasoning_summary_text.delta","item_id":"rs9","output_index":0,"summary_index":0,"delta":"alpha"}\n\n'
            b'event: response.reasoning_summary_text.done\ndata: {"type":"response.reasoning_summary_text.done","item_id":"rs9","output_index":0,"summary_index":0,"text":"alpha"}\n\n'
            b'event: response.reasoning_summary_part.done\ndata: {"type":"response.reasoning_summary_part.done","item_id":"rs9","output_index":0,"summary_index":0,"part":{"type":"summary_text","text":"tampered"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_rs9","status":"completed","output":[{"id":"rs9","type":"reasoning","status":"completed","summary":[{"type":"summary_text","text":"alpha"}]},{"id":"m_rs9","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
        (
            "reasoning_summary_dropped_in_completed_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_rs10","status":"in_progress"}}\n\n'
            b'event: response.reasoning_summary_text.delta\ndata: {"type":"response.reasoning_summary_text.delta","item_id":"rs10","output_index":0,"summary_index":0,"delta":"alpha"}\n\n'
            b'event: response.reasoning_summary_text.done\ndata: {"type":"response.reasoning_summary_text.done","item_id":"rs10","output_index":0,"summary_index":0,"text":"alpha"}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_rs10","status":"completed","output":[{"id":"rs10","type":"reasoning","status":"completed","summary":[]},{"id":"m_rs10","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
        (
            "audio_delta_after_audio_done_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_ad1","status":"in_progress"}}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","item_id":"m_ad1","output_index":0,"content_index":0}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","item_id":"m_ad1","output_index":0,"content_index":0,"delta":"AAAA"}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_ad1","status":"completed","output":[{"id":"m_ad1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio"}]}]}}\n\n',
            False,
        ),
        (
            "audio_transcript_delta_after_transcript_done_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_ad2","status":"in_progress"}}\n\n'
            b'event: response.audio.transcript.done\ndata: {"type":"response.audio.transcript.done","item_id":"m_ad2","output_index":0,"content_index":0}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","item_id":"m_ad2","output_index":0,"content_index":0,"delta":"hi"}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_ad2","status":"completed","output":[{"id":"m_ad2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio"}]}]}}\n\n',
            False,
        ),
        (
            "audio_done_then_interleaved_transcript_delta_allowed",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_ad3","status":"in_progress"}}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","item_id":"m_ad3","output_index":0,"content_index":0}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","item_id":"m_ad3","output_index":0,"content_index":0,"delta":"hi"}\n\n'
            b'event: response.audio.transcript.done\ndata: {"type":"response.audio.transcript.done","item_id":"m_ad3","output_index":0,"content_index":0}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_ad3","status":"completed","output":[{"id":"m_ad3","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","transcript":"hi"}]}]}}\n\n',
            True,
        ),
        (
            "empty_reasoning_summary_part_added_omitted_in_completed_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_rs11","status":"in_progress"}}\n\n'
            b'event: response.reasoning_summary_part.added\ndata: {"type":"response.reasoning_summary_part.added","item_id":"rs11","output_index":0,"summary_index":0,"part":{"type":"summary_text","text":""}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_rs11","status":"completed","output":[{"id":"rs11","type":"reasoning","status":"completed","summary":[]},{"id":"m_rs11","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
        (
            "reasoning_summary_case_ambiguous_text_key_rejected",
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_rs12","status":"in_progress"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_rs12","status":"completed","output":[{"id":"rs12","type":"reasoning","status":"completed","summary":[{"type":"summary_text","text":"a","Text":"b"}]},{"id":"m_rs12","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
    )
    for label, payload, want_ok in cases:
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=payload, **kw: _Resp(_p))
        res = preflight._round_trip_http("https://proxy.invalid", "k", OPUS, f"preflight-r126-{label}", preflight.Deadline(5))
        assert res["ok"] is want_ok, (label, res)

    # Astra P2 #1 (PR #2280 R130): unkeyed audio.transcript.delta missing delta MUST reject pre-keying
    # before reaching response.incomplete (terminal stays None).
    import hashlib
    unkeyed_audio_inc = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_a5","status":"in_progress"}}\n\n'
        b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta"}\n\n'
        b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_a5","status":"incomplete","incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=unkeyed_audio_inc, **kw: _Resp(_p))
    res_unkeyed_audio = preflight._round_trip_http(
        "https://proxy.invalid", "k", OPUS, "preflight-r131-unkeyed-audio-inc", preflight.Deadline(5)
    )
    assert (
        res_unkeyed_audio["ok"] is False
        and res_unkeyed_audio["terminal"] is None
        and res_unkeyed_audio["error"]["sha256_12"]
        == hashlib.sha256("SSE response.audio.transcript.delta 缺少合法 delta".encode()).hexdigest()[:12]
    ), res_unkeyed_audio

    # Astra P1 (PR #2280 R130): annotation.added dropped in response.incomplete MUST reject (detail mismatch).
    ann_drop_inc = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_a6","status":"in_progress"}}\n\n'
        b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_a6","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2}}\n\n'
        b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_a6","status":"incomplete","output":[{"id":"m_a6","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_text","text":"partial","annotations":[]}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=ann_drop_inc, **kw: _Resp(_p))
    res_ann_inc = preflight._round_trip_http(
        "https://proxy.invalid", "k", OPUS, "preflight-r131-ann-drop-inc", preflight.Deadline(5)
    )
    assert (
        res_ann_inc["ok"] is False
        and res_ann_inc["error"]["sha256_12"]
        == hashlib.sha256("response.incomplete 输出项与流式增量内容不一致".encode()).hexdigest()[:12]
    ), res_ann_inc

    # Sol P1 + Astra P1 #2 (PR #2280 R131): explicit response.incomplete.output=[] omitting annotated item
    # MUST reject, while response.incomplete omitting "output" entirely remains allowed.
    ann_omit_item_inc = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_a7","status":"in_progress"}}\n\n'
        b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_a7","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2}}\n\n'
        b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_a7","status":"incomplete","output":[]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=ann_omit_item_inc, **kw: _Resp(_p))
    res_ann_omit_item = preflight._round_trip_http(
        "https://proxy.invalid", "k", OPUS, "preflight-r132-ann-omit-item-inc", preflight.Deadline(5)
    )
    assert (
        res_ann_omit_item["ok"] is False
        and res_ann_omit_item["error"]["sha256_12"]
        == hashlib.sha256("response.incomplete.output 遗漏已定稿内容项".encode()).hexdigest()[:12]
    ), res_ann_omit_item

    ann_no_output_inc = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_a8","status":"in_progress"}}\n\n'
        b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_a8","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2}}\n\n'
        b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_a8","status":"incomplete","incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=ann_no_output_inc, **kw: _Resp(_p))
    res_ann_no_output = preflight._round_trip_http(
        "https://proxy.invalid", "k", OPUS, "preflight-r132-ann-no-output-inc", preflight.Deadline(5)
    )
    assert res_ann_no_output["ok"] is True and res_ann_no_output["terminal"] == "response.incomplete", res_ann_no_output

    # Astra P2 (PR #2280 R132): explicit response.incomplete.output=[] omitting completed audio item MUST reject,
    # while response.incomplete omitting "output" entirely remains allowed.
    audio_done_omit_inc = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_a9","status":"in_progress"}}\n\n'
        b'event: response.audio.done\ndata: {"type":"response.audio.done","item_id":"m_a9","output_index":0,"content_index":0}\n\n'
        b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_a9","status":"incomplete","output":[]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=audio_done_omit_inc, **kw: _Resp(_p))
    res_audio_omit = preflight._round_trip_http(
        "https://proxy.invalid", "k", OPUS, "preflight-r133-audio-done-omit-inc", preflight.Deadline(5)
    )
    assert (
        res_audio_omit["ok"] is False
        and res_audio_omit["error"]["sha256_12"]
        == hashlib.sha256("response.incomplete.output 遗漏已定稿内容项".encode()).hexdigest()[:12]
    ), res_audio_omit

    audio_done_no_output_inc = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_a10","status":"in_progress"}}\n\n'
        b'event: response.audio.done\ndata: {"type":"response.audio.done","item_id":"m_a10","output_index":0,"content_index":0}\n\n'
        b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_a10","status":"incomplete","incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=audio_done_no_output_inc, **kw: _Resp(_p))
    res_audio_no_output = preflight._round_trip_http(
        "https://proxy.invalid", "k", OPUS, "preflight-r133-audio-done-no-output-inc", preflight.Deadline(5)
    )
    assert res_audio_no_output["ok"] is True and res_audio_no_output["terminal"] == "response.incomplete", res_audio_no_output

    # Sol #1 Direction B (PR #2280 R133): pending audio.delta only omitted from response.incomplete.output=[] remains allowed.
    audio_delta_only_inc = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_a11","status":"in_progress"}}\n\n'
        b'event: response.audio.delta\ndata: {"type":"response.audio.delta","item_id":"m_a11","output_index":0,"content_index":0,"delta":"AAAA"}\n\n'
        b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_a11","status":"incomplete","output":[]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=audio_delta_only_inc, **kw: _Resp(_p))
    res_audio_delta_inc = preflight._round_trip_http(
        "https://proxy.invalid", "k", OPUS, "preflight-r134-audio-delta-only-inc", preflight.Deadline(5)
    )
    assert res_audio_delta_inc["ok"] is True and res_audio_delta_inc["terminal"] == "response.incomplete", res_audio_delta_inc

    # Astra P1 (PR #2280 R134): response.audio.delta MUST enforce strict Base64 (both keyed and unkeyed).
    for bad_name, bad_ev in (
        ("invalid_chars", b'{"type":"response.audio.delta","item_id":"m_b1","output_index":0,"content_index":0,"delta":"not-base64!"}'),
        ("bad_len", b'{"type":"response.audio.delta","item_id":"m_b2","output_index":0,"content_index":0,"delta":"AAA"}'),
        ("whitespace", b'{"type":"response.audio.delta","item_id":"m_b3","output_index":0,"content_index":0,"delta":"AA AA"}'),
        ("non_canonical_pad", b'{"type":"response.audio.delta","item_id":"m_b4","output_index":0,"content_index":0,"delta":"AB=="}'),
        ("unkeyed_invalid", b'{"type":"response.audio.delta","delta":"not-base64!"}'),
    ):
        bad_audio_stream = (
            b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_b","status":"in_progress"}}\n\n'
            b"event: response.audio.delta\ndata: " + bad_ev + b"\n\n"
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_b","status":"completed","output":[{"id":"m_b1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio"},{"type":"output_text","text":"ok"}]}]}}\n\n'
        )
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=bad_audio_stream, **kw: _Resp(_p))
        res_bad_aud = preflight._round_trip_http(
            "https://proxy.invalid", "k", OPUS, f"preflight-r135-aud-{bad_name}", preflight.Deadline(5)
        )
        assert res_bad_aud["ok"] is False, (bad_name, res_bad_aud)

    good_audio_stream = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_bg","status":"in_progress"}}\n\n'
        b'event: response.audio.delta\ndata: {"type":"response.audio.delta","item_id":"m_bg","output_index":0,"content_index":0,"delta":""}\n\n'
        b'event: response.audio.delta\ndata: {"type":"response.audio.delta","item_id":"m_bg","output_index":0,"content_index":0,"delta":"AQ=="}\n\n'
        b'event: response.audio.done\ndata: {"type":"response.audio.done","item_id":"m_bg","output_index":0,"content_index":0}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_bg","status":"completed","output":[{"id":"m_bg","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"AQ=="},{"type":"output_text","text":"ok"}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=good_audio_stream, **kw: _Resp(_p))
    res_good_aud = preflight._round_trip_http(
        "https://proxy.invalid", "k", OPUS, "preflight-r135-aud-ok", preflight.Deadline(5)
    )
    assert res_good_aud["ok"] is True, res_good_aud

    # Astra P2 #2 (PR #2280 R134): output_item.added switching reasoning content to string after
    # indexed reasoning_text.delta MUST reject even if response.completed restores list form.
    reason_str_overwrite = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_rs_ow","status":"in_progress"}}\n\n'
        b'event: response.reasoning_text.delta\ndata: {"type":"response.reasoning_text.delta","item_id":"rs_ow","output_index":0,"content_index":0,"delta":"step1"}\n\n'
        b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"rs_ow","type":"reasoning","status":"in_progress","content":"raw-encrypted"}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_rs_ow","status":"completed","output":[{"id":"rs_ow","type":"reasoning","status":"completed","content":[{"type":"reasoning_text","text":"step1"}]},{"id":"m_ow","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=reason_str_overwrite, **kw: _Resp(_p))
    res_rs_ow = preflight._round_trip_http(
        "https://proxy.invalid", "k", OPUS, "preflight-r135-rs-str-ow", preflight.Deadline(5)
    )
    assert res_rs_ow["ok"] is False, res_rs_ow

    # Astra P2 #3 (PR #2280 R134): huge RFC 8259 JSON number (1e400) in annotation extension field
    # passes when identical and rejects when mismatched (parity with Go UseNumber()).
    huge_num_ok = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_hn1","status":"in_progress"}}\n\n'
        b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_hn1","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2,"score":1e400}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_hn1","status":"completed","output":[{"id":"m_hn1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok","annotations":[{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2,"score":1e400}]}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=huge_num_ok, **kw: _Resp(_p))
    res_hn_ok = preflight._round_trip_http(
        "https://proxy.invalid", "k", OPUS, "preflight-r135-hn-ok", preflight.Deadline(5)
    )
    assert res_hn_ok["ok"] is True, res_hn_ok

    huge_num_bad = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_hn2","status":"in_progress"}}\n\n'
        b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_hn2","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2,"score":1e400}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_hn2","status":"completed","output":[{"id":"m_hn2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok","annotations":[{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2,"score":1e401}]}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=huge_num_bad, **kw: _Resp(_p))
    res_hn_bad = preflight._round_trip_http(
        "https://proxy.invalid", "k", OPUS, "preflight-r135-hn-bad", preflight.Deadline(5)
    )
    assert res_hn_bad["ok"] is False, res_hn_bad


def test_http_error_body_framing_eof_and_limit_never_misclassify_prefix():
    """Sol P2 (PR #2280 R134): 截断、超限或尾随走私的 HTTP 错误正文不得按前缀误分类为 quota/auth，
    且须保留 http_status；仅通过分帧与 EOF 校验且未超限的错误正文才做业务分类。"""
    import socket

    cases = [
        (
            "truncated_cl_quota",
            b"HTTP/1.1 429 Too Many Requests\r\nContent-Length: 100\r\nConnection: close\r\n\r\n"
            b'{"error":{"message":"quota exceeded"}}',
            429,
            "http_error_body_protocol_error",
        ),
        (
            "truncated_chunked_auth",
            b"HTTP/1.1 401 Unauthorized\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n"
            b'24\r\n{"error":{"message":"unauthorized"}}\r\n',
            401,
            "http_error_body_protocol_error",
        ),
        (
            "oversized_cl_quota",
            f"HTTP/1.1 429 Too Many Requests\r\nContent-Length: {preflight.MAX_HTTP_ERROR_BYTES + 1}\r\nConnection: close\r\n\r\n".encode()
            + b"quota "
            + b"x" * (preflight.MAX_HTTP_ERROR_BYTES - 5),
            429,
            "http_error_body_too_large",
        ),
        (
            "trailing_bytes_after_cl_auth",
            b"HTTP/1.1 401 Unauthorized\r\nContent-Length: 12\r\nConnection: close\r\n\r\n"
            b"unauthorizedSMUGGLED",
            401,
            "http_error_body_protocol_error",
        ),
        (
            "exact_limit_clean_quota",
            f"HTTP/1.1 429 Too Many Requests\r\nContent-Length: {preflight.MAX_HTTP_ERROR_BYTES}\r\nConnection: close\r\n\r\n".encode()
            + b"quota "
            + b"x" * (preflight.MAX_HTTP_ERROR_BYTES - 6),
            429,
            "quota",
        ),
    ]

    for name, raw_resp, want_status, want_class in cases:
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind(("127.0.0.1", 0))  # DevSkim: ignore DS162092 本地错误体分帧回归
        srv.listen(1)
        port = srv.getsockname()[1]

        def _serve(s=srv, payload=raw_resp):
            try:
                conn, _ = s.accept()
                try:
                    conn.settimeout(2)
                    buf = b""
                    while b"\r\n\r\n" not in buf:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        buf += chunk
                    head, _, rest = buf.partition(b"\r\n\r\n")
                    req_cl = 0
                    for hline in head.split(b"\r\n")[1:]:
                        hname, _, hval = hline.partition(b":")
                        if hname.strip().lower() == b"content-length":
                            req_cl = int(hval.strip())
                            break
                    while len(rest) < req_cl:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        rest += chunk
                    conn.sendall(payload)
                    try:
                        conn.shutdown(socket.SHUT_WR)
                    except OSError:
                        pass
                finally:
                    conn.close()
            finally:
                s.close()

        th = threading.Thread(target=_serve, daemon=True)
        th.start()
        res = preflight._round_trip_http(
            f"http://127.0.0.1:{port}",  # DevSkim: ignore DS162092 本地错误体分帧回归
            KEY,
            OPUS,
            f"preflight-r135-err-{name}",
            preflight.Deadline(3),
        )
        th.join(timeout=3)
        assert res["ok"] is False and res["http_status"] == want_status, (name, res)
        assert res["error"]["class"] == want_class, (name, res)
        assert res["error"]["class"] in preflight.PROTOCOL_VALUES, (name, res)
        assert set(res["error"]) <= preflight.PROTOCOL_FIELDS, (name, res)


def test_r137_non200_header_framing_preserves_status_and_204_205_304_and_call_id_and_num_canon(monkeypatch):
    """PR #2280 R136 双审回归：
    1. 非 200 响应头分帧冲突/非法 CL/非 identity 编码保留 http_status 并报 http_error_body_protocol_error；
    2. 204/205/304 定界头（204 带 CL/TE、205 带非零 CL/TE、304 带 TE+CL 或拖尾字节拒绝；合法 304+TE 零正文不报分帧错误）均保留状态码；
    3. 同一响应内不同工具项不得共享 call_id，同一项跨帧迁移允许重复声明；
    4. 注解中数值等价拼写（1.0 vs 1e0、100 vs 1e2、-0.0 vs 0、1.0e+400 vs 10e399）规范化一致，高精度不等值（1.0 vs 1.00000000000000000000000001）拒收。"""
    import io
    import socket

    # 1 & 2. 非 200 头部分帧错误保留状态码 + 204/205/304 禁用定界头。
    header_cases = [
        (
            "429_te_and_cl_conflict",
            b"HTTP/1.1 429 Too Many Requests\r\nTransfer-Encoding: chunked\r\nContent-Length: 10\r\nConnection: close\r\n\r\n0\r\n\r\n",
            429,
            "http_error_body_protocol_error",
        ),
        (
            "401_invalid_cl",
            b"HTTP/1.1 401 Unauthorized\r\nContent-Length: nope\r\nConnection: close\r\n\r\nunauthorized",
            401,
            "http_error_body_protocol_error",
        ),
        (
            "429_gzip_encoding",
            b"HTTP/1.1 429 Too Many Requests\r\nContent-Encoding: gzip\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
            429,
            "http_error_body_protocol_error",
        ),
        (
            "204_with_cl_0",
            b"HTTP/1.1 204 No Content\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
            204,
            "http_error_body_protocol_error",
        ),
        (
            "204_with_te_and_cl",
            b"HTTP/1.1 204 No Content\r\nTransfer-Encoding: chunked\r\nContent-Length: 0\r\nConnection: close\r\n\r\n",
            204,
            "http_error_body_protocol_error",
        ),
        (
            "205_with_nonzero_cl",
            b"HTTP/1.1 205 Reset Content\r\nContent-Length: 5\r\nConnection: close\r\n\r\n",
            205,
            "http_error_body_protocol_error",
        ),
        (
            "205_with_te_and_cl",
            b"HTTP/1.1 205 Reset Content\r\nTransfer-Encoding: chunked\r\nContent-Length: 0\r\nConnection: close\r\n\r\n0\r\n\r\n",
            205,
            "http_error_body_protocol_error",
        ),
        (
            "205_with_chunked_nonempty_body",
            b"HTTP/1.1 205 Reset Content\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n1\r\na\r\n0\r\n\r\n",
            205,
            "http_error_body_protocol_error",
        ),
        (
            "205_with_chunked_truncated",
            b"HTTP/1.1 205 Reset Content\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n",
            205,
            "http_error_body_protocol_error",
        ),
        (
            "304_with_te_and_cl",
            b"HTTP/1.1 304 Not Modified\r\nTransfer-Encoding: chunked\r\nContent-Length: 123\r\nConnection: close\r\n\r\n",
            304,
            "http_error_body_protocol_error",
        ),
        (
            "304_with_te_and_trailing_bytes",
            b"HTTP/1.1 304 Not Modified\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n0\r\n\r\n",
            304,
            "http_error_body_protocol_error",
        ),
    ]
    for name, raw_resp, want_status, want_class in header_cases:
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind(("127.0.0.1", 0))  # DevSkim: ignore DS162092 本地非200头部分帧回归
        srv.listen(1)
        port = srv.getsockname()[1]

        def _serve(s=srv, payload=raw_resp):
            try:
                conn, _ = s.accept()
                try:
                    conn.settimeout(2)
                    buf = b""
                    while b"\r\n\r\n" not in buf:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        buf += chunk
                    head, _, rest = buf.partition(b"\r\n\r\n")
                    req_cl = 0
                    for hline in head.split(b"\r\n")[1:]:
                        hname, _, hval = hline.partition(b":")
                        if hname.strip().lower() == b"content-length":
                            req_cl = int(hval.strip())
                            break
                    while len(rest) < req_cl:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        rest += chunk
                    conn.sendall(payload)
                    try:
                        conn.shutdown(socket.SHUT_WR)
                    except OSError:
                        pass
                finally:
                    conn.close()
            finally:
                s.close()

        th = threading.Thread(target=_serve, daemon=True)
        th.start()
        res = preflight._round_trip_http(
            f"http://127.0.0.1:{port}",  # DevSkim: ignore DS162092 本地非200头部分帧回归
            KEY,
            OPUS,
            f"preflight-r137-hdr-{name}",
            preflight.Deadline(3),
        )
        th.join(timeout=3)
        assert res["ok"] is False and res["http_status"] == want_status, (name, res)
        assert res["error"]["class"] == want_class, (name, res)
        assert res["error"]["class"] in preflight.PROTOCOL_VALUES, (name, res)

    # RFC 9112 §6.1 / RFC 9110 §15.3.6（Astra P2 R156/R157）：
    # 合法的 304 + Transfer-Encoding: chunked + 干净 EOF，以及 205 + Transfer-Encoding: chunked + 仅终止零块（0\r\n\r\n）+ 干净 EOF，
    # 均因非 200 不放行，但不应报 http_error_body_protocol_error。
    for clean_name, clean_wire, clean_status in (
        ("304-te-clean", b"HTTP/1.1 304 Not Modified\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n", 304),
        ("304-te-gzip-chunked-clean", b"HTTP/1.1 304 Not Modified\r\nTransfer-Encoding: gzip, chunked\r\nContent-Encoding: gzip\r\nConnection: close\r\n\r\n", 304),
        ("205-chunked-empty", b"HTTP/1.1 205 Reset Content\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n0\r\n\r\n", 205),
    ):
        srv_clean = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv_clean.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv_clean.bind(("127.0.0.1", 0))  # DevSkim: ignore DS162092 本地304与205零正文回归
        srv_clean.listen(1)
        port_clean = srv_clean.getsockname()[1]

        def _serve_clean(s=srv_clean, payload=clean_wire):
            try:
                conn, _ = s.accept()
                try:
                    conn.settimeout(2)
                    buf = b""
                    while b"\r\n\r\n" not in buf:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        buf += chunk
                    head, _, rest = buf.partition(b"\r\n\r\n")
                    req_cl = 0
                    for hline in head.split(b"\r\n")[1:]:
                        hname, _, hval = hline.partition(b":")
                        if hname.strip().lower() == b"content-length":
                            req_cl = int(hval.strip())
                            break
                    while len(rest) < req_cl:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        rest += chunk
                    conn.sendall(payload)
                    try:
                        conn.shutdown(socket.SHUT_WR)
                    except OSError:
                        pass
                finally:
                    conn.close()
            finally:
                s.close()

        th_clean = threading.Thread(target=_serve_clean, daemon=True)
        th_clean.start()
        res_clean = preflight._round_trip_http(
            f"http://127.0.0.1:{port_clean}",  # DevSkim: ignore DS162092 本地304与205零正文回归
            KEY,
            OPUS,
            f"preflight-r158-{clean_name}",
            preflight.Deadline(3),
        )
        th_clean.join(timeout=3)
        assert res_clean["ok"] is False and res_clean["http_status"] == clean_status, (clean_name, res_clean)
        assert res_clean["error"]["class"] != "http_error_body_protocol_error", (clean_name, res_clean)
        assert res_clean["error"]["length"] == 0, (clean_name, res_clean)

    class _Resp:
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __init__(self, data: bytes):
            self._buf = io.BytesIO(data)

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            return self._buf.read(n)

    # 3. call_id 跨不同工具项去重 & 同一项跨帧迁移允许。
    dup_call_completed = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_cid1","status":"in_progress"}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_cid1","status":"completed","output":[{"id":"fc1","type":"function_call","status":"completed","call_id":"call_dup","name":"a","arguments":"{}"},{"id":"fc2","type":"function_call","status":"completed","call_id":"call_dup","name":"b","arguments":"{}"}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=dup_call_completed, **kw: _Resp(_p))
    assert preflight._round_trip_http("https://proxy.invalid", "k", OPUS, "preflight-r137-cid-dup1", preflight.Deadline(5))["ok"] is False

    dup_call_added = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_cid2","status":"in_progress"}}\n\n'
        b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"fc1","type":"function_call","status":"in_progress","call_id":"call_dup2","name":"a","arguments":""}}\n\n'
        b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":1,"item":{"id":"fc2","type":"function_call","status":"in_progress","call_id":"call_dup2","name":"b","arguments":""}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_cid2","status":"completed","output":[{"id":"fc1","type":"function_call","status":"completed","call_id":"call_dup2","name":"a","arguments":"{}"},{"id":"fc2","type":"function_call","status":"completed","call_id":"call_dup2","name":"b","arguments":"{}"}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=dup_call_added, **kw: _Resp(_p))
    assert preflight._round_trip_http("https://proxy.invalid", "k", OPUS, "preflight-r137-cid-dup2", preflight.Deadline(5))["ok"] is False

    same_call_migrate = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_cid3","status":"in_progress"}}\n\n'
        b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"type":"function_call","status":"in_progress","call_id":"call_same","name":"a","arguments":""}}\n\n'
        b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"fc3","type":"function_call","status":"completed","call_id":"call_same","name":"a","arguments":"{}"}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_cid3","status":"completed","output":[{"id":"fc3","type":"function_call","status":"completed","call_id":"call_same","name":"a","arguments":"{}"}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=same_call_migrate, **kw: _Resp(_p))
    assert preflight._round_trip_http("https://proxy.invalid", "k", OPUS, "preflight-r137-cid-ok", preflight.Deadline(5))["ok"] is True

    # 4. 等值 JSON 数值不同拼写规范化一致 & 高精度不等值拒收。
    equiv_num = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_eq1","status":"in_progress"}}\n\n'
        b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_eq1","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2,"score":1.0,"count":100,"zero":-0.0,"huge":1.0e+400}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_eq1","status":"completed","output":[{"id":"m_eq1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok","annotations":[{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2,"score":1e0,"count":1e2,"zero":0,"huge":10e399}]}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=equiv_num, **kw: _Resp(_p))
    assert preflight._round_trip_http("https://proxy.invalid", "k", OPUS, "preflight-r137-num-eq", preflight.Deadline(5))["ok"] is True

    high_prec_diff = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_eq2","status":"in_progress"}}\n\n'
        b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_eq2","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2,"score":1.0}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_eq2","status":"completed","output":[{"id":"m_eq2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok","annotations":[{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2,"score":1.00000000000000000000000001}]}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=high_prec_diff, **kw: _Resp(_p))
    assert preflight._round_trip_http("https://proxy.invalid", "k", OPUS, "preflight-r137-num-diff", preflight.Deadline(5))["ok"] is False


def test_r138_unkeyed_call_id_and_non200_header_errors_and_huge_json_int(monkeypatch):
    """PR #2280 R137 双审回归：
    1. 无标识工具项（output_item.done / output_item.added）同样强制执行 call_id 唯一性（含终态省略 output），单个匿名 done 被终态 output 匹配仍放行；
    2. 读到非 200 最终状态行后，响应头截断、单行超长、总头区超限、缺 CRLF、缺冒号或头数超限均保留 http_status 并报 http_error_body_protocol_error；
    3. 超过 Python 4300 位默认 int 转换上限的纯 JSON 整数在扩展字段中与科学计数法规范化一致，在协议索引字段中仍干净拒收。"""
    import io
    import socket

    # 1. 非 200 状态行之后头部截断 / 超限 / 语法错误保留 http_status。
    huge_line = b"X-Long: " + (b"a" * (preflight.http.client._MAXLINE + 16)) + b"\r\n\r\n"
    huge_section = (b"X-Pad: " + (b"b" * 1000) + b"\r\n") * 70 + b"\r\n"
    too_many_hdrs = b"".join(f"X-H-{i}: v\r\n".encode() for i in range(preflight.MAX_HTTP_HEADERS + 2)) + b"\r\n"
    hdr_cases = [
        ("429_truncated_hdr_eof", b"HTTP/1.1 429 Too Many Requests\r\nX-Part: 1\r\n", 429, "IncompleteRead"),
        ("429_truncated_hdr_midline", b"HTTP/1.1 429 Too Many Requests\r\nX-Part: 1", 429, "HTTPException"),
        ("429_bare_lf_hdr", b"HTTP/1.1 429 Too Many Requests\r\nX-Bad: 1\n\r\n", 429, "HTTPException"),
        ("502_missing_colon_hdr", b"HTTP/1.1 502 Bad Gateway\r\nNotAHeader\r\n\r\n", 502, "HTTPException"),
        ("429_header_line_too_long", b"HTTP/1.1 429 Too Many Requests\r\n" + huge_line, 429, "LineTooLong"),
        ("401_header_section_too_large", b"HTTP/1.1 401 Unauthorized\r\n" + huge_section, 401, "LineTooLong"),
        ("429_too_many_headers", b"HTTP/1.1 429 Too Many Requests\r\n" + too_many_hdrs, 429, "HTTPException"),
    ]
    for name, raw_resp, want_status, want_exc in hdr_cases:
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind(("127.0.0.1", 0))  # DevSkim: ignore DS162092 本地非200头部截断超限回归
        srv.listen(1)
        port = srv.getsockname()[1]

        def _serve(s=srv, payload=raw_resp):
            try:
                conn, _ = s.accept()
                try:
                    conn.settimeout(2)
                    buf = b""
                    while b"\r\n\r\n" not in buf:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        buf += chunk
                    head, _, rest = buf.partition(b"\r\n\r\n")
                    req_cl = 0
                    for hline in head.split(b"\r\n")[1:]:
                        hname, _, hval = hline.partition(b":")
                        if hname.strip().lower() == b"content-length":
                            req_cl = int(hval.strip())
                            break
                    while len(rest) < req_cl:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        rest += chunk
                    try:
                        conn.sendall(payload)
                        conn.shutdown(socket.SHUT_WR)
                    except OSError:
                        pass
                finally:
                    conn.close()
            finally:
                s.close()

        th = threading.Thread(target=_serve, daemon=True)
        th.start()
        res = preflight._round_trip_http(
            f"http://127.0.0.1:{port}",  # DevSkim: ignore DS162092 本地非200头部截断超限回归
            KEY,
            OPUS,
            f"preflight-r138-hdr-{name}",
            preflight.Deadline(3),
        )
        th.join(timeout=3)
        assert res["ok"] is False and res["http_status"] == want_status, (name, res)
        assert res["error"]["class"] == "http_error_body_protocol_error", (name, res)
        assert res["error"]["exception"] == want_exc, (name, res)
        assert res["error"]["class"] in preflight.PROTOCOL_VALUES, (name, res)

    class _Resp:
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __init__(self, data: bytes):
            self._buf = io.BytesIO(data)

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            return self._buf.read(n)

    # 2. 无标识工具项 call_id 唯一性校验（含终态省略 output）。
    unkeyed_dup_omit = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_u1","status":"in_progress"}}\n\n'
        b'event: response.output_item.done\ndata: {"type":"response.output_item.done","item":{"type":"function_call","status":"completed","call_id":"call_u_dup","name":"a","arguments":"{}"}}\n\n'
        b'event: response.output_item.done\ndata: {"type":"response.output_item.done","item":{"type":"function_call","status":"completed","call_id":"call_u_dup","name":"b","arguments":"{}"}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_u1","status":"completed"}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=unkeyed_dup_omit, **kw: _Resp(_p))
    assert preflight._round_trip_http("https://proxy.invalid", "k", OPUS, "preflight-r138-u1", preflight.Deadline(5))["ok"] is False

    keyed_plus_unkeyed_omit = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_u2","status":"in_progress"}}\n\n'
        b'event: response.output_item.done\ndata: {"type":"response.output_item.done","output_index":0,"item":{"id":"fc_k","type":"function_call","status":"completed","call_id":"call_mix","name":"a","arguments":"{}"}}\n\n'
        b'event: response.output_item.done\ndata: {"type":"response.output_item.done","item":{"type":"function_call","status":"completed","call_id":"call_mix","name":"b","arguments":"{}"}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_u2","status":"completed"}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=keyed_plus_unkeyed_omit, **kw: _Resp(_p))
    assert preflight._round_trip_http("https://proxy.invalid", "k", OPUS, "preflight-r138-u2", preflight.Deadline(5))["ok"] is False

    unkeyed_added_dup_inc = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_u3","status":"in_progress"}}\n\n'
        b'event: response.output_item.added\ndata: {"type":"response.output_item.added","item":{"type":"function_call","status":"in_progress","call_id":"call_u_add","name":"a","arguments":""}}\n\n'
        b'event: response.output_item.added\ndata: {"type":"response.output_item.added","item":{"type":"function_call","status":"in_progress","call_id":"call_u_add","name":"b","arguments":""}}\n\n'
        b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_u3","status":"incomplete"}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=unkeyed_added_dup_inc, **kw: _Resp(_p))
    assert preflight._round_trip_http("https://proxy.invalid", "k", OPUS, "preflight-r138-u3", preflight.Deadline(5))["ok"] is False

    unkeyed_promote_ok = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_u4","status":"in_progress"}}\n\n'
        b'event: response.output_item.done\ndata: {"type":"response.output_item.done","item":{"type":"function_call","status":"completed","call_id":"call_u_ok","name":"a","arguments":"{}"}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_u4","status":"completed","output":[{"id":"fc_u4","type":"function_call","status":"completed","call_id":"call_u_ok","name":"a","arguments":"{}"}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=unkeyed_promote_ok, **kw: _Resp(_p))
    assert preflight._round_trip_http("https://proxy.invalid", "k", OPUS, "preflight-r138-u4", preflight.Deadline(5))["ok"] is True

    # 3. 超过 4300 位的纯 JSON 整数（与 Go UseNumber 一致）。
    big_int = ("1" + "0" * 4500).encode()
    big_int_diff = ("1" + "0" * 4499 + "1").encode()
    huge_int_ok = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_bi1","status":"in_progress"}}\n\n'
        b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_bi1","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2,"huge":' + big_int + b'}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_bi1","status":"completed","output":[{"id":"m_bi1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok","annotations":[{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2,"huge":1e4500}]}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=huge_int_ok, **kw: _Resp(_p))
    assert preflight._round_trip_http("https://proxy.invalid", "k", OPUS, "preflight-r138-bi1", preflight.Deadline(5))["ok"] is True

    huge_int_diff = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_bi2","status":"in_progress"}}\n\n'
        b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_bi2","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2,"huge":' + big_int + b'}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_bi2","status":"completed","output":[{"id":"m_bi2","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok","annotations":[{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2,"huge":' + big_int_diff + b'}]}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=huge_int_diff, **kw: _Resp(_p))
    assert preflight._round_trip_http("https://proxy.invalid", "k", OPUS, "preflight-r138-bi2", preflight.Deadline(5))["ok"] is False

    huge_idx_bad = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_bi3","status":"in_progress"}}\n\n'
        b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":' + big_int + b',"item":{"id":"m_bi3","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_bi3","status":"completed","output":[{"id":"m_bi3","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=huge_idx_bad, **kw: _Resp(_p))
    assert preflight._round_trip_http("https://proxy.invalid", "k", OPUS, "preflight-r138-bi3", preflight.Deadline(5))["ok"] is False


def test_r139_roundtrip_subprocess_timeout_preserves_status_and_trailers_and_status_range_and_linear_exp(monkeypatch):
    """PR #2280 R138 双审回归：
    1. 正式 round_trip 子进程在收到 429/401 状态行后若响应头或错误体迟迟未结束并触发总期限回收，仍保留 http_status 与 http_error_body_protocol_error；
    2. 非 RFC 9112 状态码（000、600）按非法状态行拒绝（BadStatusLine、http_status=None），不进入错误词表分类；
    3. chunked 尾部出现 Content-Type/Content-Encoding/Content-Range/Location 等影响解释的字段时拒绝，X-Checksum 仍放行；
    4. 线性时间十进制指数规范化在 10000 位正负进位/借位边界均与 Go 一致。"""
    import io
    import socket

    # 1. 正式 round_trip 子进程入口：429 卡在响应头 & 401 卡在错误体，均在到期回收后保留 http_status。
    stalled_cases = [
        ("429_stalled_headers", b"HTTP/1.1 429 Too Many Requests\r\nX-Partial: 1\r\n", 429),
        ("401_stalled_error_body", b"HTTP/1.1 401 Unauthorized\r\nContent-Length: 200\r\nConnection: close\r\n\r\ninvalid api key", 401),
    ]
    for name, prefix, want_status in stalled_cases:
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind(("127.0.0.1", 0))  # DevSkim: ignore DS162092 本地正式子进程超时保留状态回归
        srv.listen(1)
        port = srv.getsockname()[1]
        stop_ev = threading.Event()

        def _serve_stall(s=srv, payload=prefix, ev=stop_ev):
            try:
                conn, _ = s.accept()
                try:
                    conn.settimeout(2)
                    buf = b""
                    while b"\r\n\r\n" not in buf:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        buf += chunk
                    head, _, rest = buf.partition(b"\r\n\r\n")
                    req_cl = 0
                    for hline in head.split(b"\r\n")[1:]:
                        hname, _, hval = hline.partition(b":")
                        if hname.strip().lower() == b"content-length":
                            req_cl = int(hval.strip())
                            break
                    while len(rest) < req_cl:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        rest += chunk
                    conn.sendall(payload)
                    ev.wait(timeout=4.0)
                except OSError:
                    pass
                finally:
                    conn.close()
            finally:
                s.close()

        th = threading.Thread(target=_serve_stall, daemon=True)
        th.start()
        try:
            res = preflight.round_trip(
                f"http://127.0.0.1:{port}",  # DevSkim: ignore DS162092 本地正式子进程超时保留状态回归
                KEY,
                OPUS,
                f"preflight-r139-stall-{name}",
                preflight.Deadline(1.2),
            )
        finally:
            stop_ev.set()
            th.join(timeout=3)
        assert res["ok"] is False and res["http_status"] == want_status, (name, res)
        assert res["error"]["class"] == "http_error_body_protocol_error", (name, res)
        assert res["error"]["class"] in preflight.PROTOCOL_VALUES, (name, res)

    # 2. 状态码范围仅允许 100–599（000、600 按 BadStatusLine 拒绝且不按错误体归类）。
    for bad_code in (b"000", b"600"):
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind(("127.0.0.1", 0))  # DevSkim: ignore DS162092 本地非法状态码回归
        srv.listen(1)
        port = srv.getsockname()[1]

        def _serve_bad_code(s=srv, code=bad_code):
            try:
                conn, _ = s.accept()
                try:
                    conn.settimeout(2)
                    buf = b""
                    while b"\r\n\r\n" not in buf:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        buf += chunk
                    head, _, rest = buf.partition(b"\r\n\r\n")
                    req_cl = 0
                    for hline in head.split(b"\r\n")[1:]:
                        hname, _, hval = hline.partition(b":")
                        if hname.strip().lower() == b"content-length":
                            req_cl = int(hval.strip())
                            break
                    while len(rest) < req_cl:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        rest += chunk
                    conn.sendall(
                        b"HTTP/1.1 " + code + b" Bogus\r\nContent-Length: 15\r\nConnection: close\r\n\r\ninvalid api key"
                    )
                    conn.shutdown(socket.SHUT_WR)
                except OSError:
                    pass
                finally:
                    conn.close()
            finally:
                s.close()

        th = threading.Thread(target=_serve_bad_code, daemon=True)
        th.start()
        res = preflight._round_trip_http(
            f"http://127.0.0.1:{port}",  # DevSkim: ignore DS162092 本地非法状态码回归
            KEY,
            OPUS,
            f"preflight-r139-code-{bad_code.decode()}",
            preflight.Deadline(3),
        )
        th.join(timeout=3)
        assert res["ok"] is False and res["http_status"] is None, (bad_code, res)
        assert res["error"]["exception"] == "BadStatusLine", (bad_code, res)

    # 3. chunked 尾部禁止 Content-Type / Content-Encoding / Content-Range / Location，放行 X-Checksum。
    sse_ok = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_tr","status":"in_progress"}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_tr","status":"completed","output":[{"id":"m_tr","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
    )
    chunk_body = f"{len(sse_ok):x}\r\n".encode() + sse_ok + b"\r\n"
    for tr_name, tr_line, want_ok in (
        ("benign_x_checksum", b"X-Checksum: abc123\r\n", True),
        ("forbidden_content_type", b"Content-Type: text/plain\r\n", False),
        ("forbidden_content_encoding", b"Content-Encoding: gzip\r\n", False),
        ("forbidden_content_range", b"Content-Range: bytes 0-1/2\r\n", False),
        ("forbidden_location", b"Location: https://evil.example\r\n", False),
    ):
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind(("127.0.0.1", 0))  # DevSkim: ignore DS162092 本地chunked trailer回归
        srv.listen(1)
        port = srv.getsockname()[1]

        def _serve_tr(s=srv, trailer=tr_line):
            try:
                conn, _ = s.accept()
                try:
                    conn.settimeout(2)
                    buf = b""
                    while b"\r\n\r\n" not in buf:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        buf += chunk
                    head, _, rest = buf.partition(b"\r\n\r\n")
                    req_cl = 0
                    for hline in head.split(b"\r\n")[1:]:
                        hname, _, hval = hline.partition(b":")
                        if hname.strip().lower() == b"content-length":
                            req_cl = int(hval.strip())
                            break
                    while len(rest) < req_cl:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        rest += chunk
                    conn.sendall(
                        b"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n"
                        + chunk_body
                        + b"0\r\n"
                        + trailer
                        + b"\r\n"
                    )
                    conn.shutdown(socket.SHUT_WR)
                except OSError:
                    pass
                finally:
                    conn.close()
            finally:
                s.close()

        th = threading.Thread(target=_serve_tr, daemon=True)
        th.start()
        res = preflight._round_trip_http(
            f"http://127.0.0.1:{port}",  # DevSkim: ignore DS162092 本地chunked trailer回归
            KEY,
            OPUS,
            f"preflight-r139-tr-{tr_name}",
            preflight.Deadline(3),
        )
        th.join(timeout=3)
        assert res["ok"] is want_ok, (tr_name, res)

    # 4. 线性时间十进制指数规范化：10000 位正负进位与借位边界。
    nines10k = "9" * 10000
    one_zeros10k = "1" + "0" * 10000
    for a, b in (
        (f"10.0e+{nines10k}", f"1e+{one_zeros10k}"),
        (f"0.1e+{one_zeros10k}", f"1e+{nines10k}"),
        (f"10.0e-{one_zeros10k}", f"1e-{nines10k}"),
        (f"0.1e-{nines10k}", f"1e-{one_zeros10k}"),
    ):
        assert preflight._canonical_json_number(a) == preflight._canonical_json_number(b), (a[:12], b[:12])

    class _Resp:
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __init__(self, data: bytes):
            self._buf = io.BytesIO(data)

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            return self._buf.read(n)

    huge_exp_stream = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_he","status":"in_progress"}}\n\n'
        b'event: response.output_text.annotation.added\ndata: {"type":"response.output_text.annotation.added","item_id":"m_he","output_index":0,"content_index":0,"annotation_index":0,"annotation":{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2,"v":10.0e+' + nines10k.encode() + b'}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"r_he","status":"completed","output":[{"id":"m_he","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok","annotations":[{"type":"url_citation","url":"https://example.com","title":"Example","start_index":0,"end_index":2,"v":1e+' + one_zeros10k.encode() + b'}]}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=huge_exp_stream, **kw: _Resp(_p))
    assert preflight._round_trip_http("https://proxy.invalid", "k", OPUS, "preflight-r139-he", preflight.Deadline(5))["ok"] is True


def test_r140_run_bounded_nonblocking_drain_with_detached_grandchild_and_close_delimited_non200():
    """PR #2280 R139 双审回归：
    1. 子进程派生脱离原进程组但仍继承 stdout 写端的孙进程时，run_bounded 超时后仅非阻塞读出已有字节并立即返回，不等待 EOF；
    2. 明文 HTTP 401/429 缺少 Content-Length 与 Transfer-Encoding（关闭定界）时，保留 http_status 并报 http_error_body_protocol_error，不误分类为 auth/quota。"""
    import os
    import signal
    import socket

    # 1. 脱离原进程组的孙进程保持 stdout 打开，run_bounded 必须在 timeout 后立即返回。
    helper = (
        "import subprocess, sys, time; "
        "p = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(30)'], start_new_session=True); "
        "sys.stdout.write(f'{p.pid}\\n'); sys.stdout.flush(); "
        "time.sleep(30)"
    )
    started = time.monotonic()
    grandchild_pid: int | None = None
    try:
        with pytest.raises(subprocess.TimeoutExpired) as exc_info:
            preflight.run_bounded([sys.executable, "-c", helper], 0.4)
        elapsed = time.monotonic() - started
        assert elapsed < 2.0, f"run_bounded blocked waiting for detached grandchild EOF: {elapsed:.2f}s"
        out_text = (exc_info.value.stdout or b"").decode("utf-8", "replace").strip()
        if out_text.isdigit():
            grandchild_pid = int(out_text)
    finally:
        if grandchild_pid is not None:
            try:
                os.kill(grandchild_pid, signal.SIGKILL)
            except ProcessLookupError:
                pass

    # 2. 明文 HTTP 非 200 无 Content-Length/Transfer-Encoding 拒绝按前缀分类，保留 http_status。
    for name, raw_resp, want_status in (
        (
            "401_close_delimited_auth",
            b"HTTP/1.1 401 Unauthorized\r\nConnection: close\r\n\r\ninvalid api key",
            401,
        ),
        (
            "429_close_delimited_quota",
            b"HTTP/1.1 429 Too Many Requests\r\nConnection: close\r\n\r\nquota exceeded",
            429,
        ),
    ):
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind(("127.0.0.1", 0))  # DevSkim: ignore DS162092 本地明文关闭定界非200回归
        srv.listen(1)
        port = srv.getsockname()[1]

        def _serve(s=srv, payload=raw_resp):
            try:
                conn, _ = s.accept()
                try:
                    conn.settimeout(2)
                    buf = b""
                    while b"\r\n\r\n" not in buf:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        buf += chunk
                    head, _, rest = buf.partition(b"\r\n\r\n")
                    req_cl = 0
                    for hline in head.split(b"\r\n")[1:]:
                        hname, _, hval = hline.partition(b":")
                        if hname.strip().lower() == b"content-length":
                            req_cl = int(hval.strip())
                            break
                    while len(rest) < req_cl:
                        chunk = conn.recv(4096)
                        if not chunk:
                            break
                        rest += chunk
                    conn.sendall(payload)
                    conn.shutdown(socket.SHUT_WR)
                except OSError:
                    pass
                finally:
                    conn.close()
            finally:
                s.close()

        th = threading.Thread(target=_serve, daemon=True)
        th.start()
        res = preflight._round_trip_http(
            f"http://127.0.0.1:{port}",  # DevSkim: ignore DS162092 本地明文关闭定界非200回归
            KEY,
            OPUS,
            f"preflight-r140-cd-{name}",
            preflight.Deadline(3),
        )
        th.join(timeout=3)
        assert res["ok"] is False and res["http_status"] == want_status, (name, res)
        assert res["error"]["class"] == "http_error_body_protocol_error", (name, res)
        assert res["error"]["class"] in preflight.PROTOCOL_VALUES, (name, res)


def test_r141_duplicate_response_created_rejected_while_omitted_created_still_passes(monkeypatch):
    """PR #2280 R140 双审 Astra P2 回归：同一响应流内拒绝第二个 response.created，同时保留省略 response.created 的兼容。"""
    import io

    class _Resp:
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __init__(self, data: bytes):
            self._buf = io.BytesIO(data)

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            return self._buf.read(n)

    dup_created = (
        b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_dc","status":"in_progress"}}\n\n'
        b'event: response.created\ndata: {"type":"response.created","sequence_number":1,"response":{"id":"r_dc","status":"in_progress"}}\n\n'
        b'event: response.completed\ndata: {"type":"response.completed","sequence_number":2,"response":{"id":"r_dc","status":"completed","output":[{"id":"m_dc","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=dup_created, **kw: _Resp(_p))
    assert preflight._round_trip_http("https://proxy.invalid", "k", OPUS, "preflight-r141-dup-created", preflight.Deadline(5))["ok"] is False

    omit_created = (
        b'event: response.completed\ndata: {"type":"response.completed","sequence_number":0,"response":{"id":"r_oc","status":"completed","output":[{"id":"m_oc","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=omit_created, **kw: _Resp(_p))
    assert preflight._round_trip_http("https://proxy.invalid", "k", OPUS, "preflight-r141-omit-created", preflight.Deadline(5))["ok"] is True


def test_r142_monotonic_sse_lifecycle_order(monkeypatch):
    """PR #2280 R141 双审 Astra P2 回归：强制 SSE 生命周期单调推进，拒绝后置 response.created/queued，同时放行合规顺序与前导 keepalive。"""
    import io

    class _Resp:
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __init__(self, data: bytes):
            self._buf = io.BytesIO(data)

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            return self._buf.read(n)

    comp = b'event: response.completed\ndata: {"type":"response.completed","sequence_number":9,"response":{"id":"r_lc","status":"completed","output":[{"id":"m_lc","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
    bad_streams = (
        (
            "in_progress_then_created",
            b'event: response.in_progress\ndata: {"type":"response.in_progress","sequence_number":0,"response":{"id":"r_lc","status":"in_progress"}}\n\n'
            b'event: response.created\ndata: {"type":"response.created","sequence_number":1,"response":{"id":"r_lc","status":"in_progress"}}\n\n'
            + comp,
        ),
        (
            "queued_then_created",
            b'event: response.queued\ndata: {"type":"response.queued","sequence_number":0,"response":{"id":"r_lc","status":"queued"}}\n\n'
            b'event: response.created\ndata: {"type":"response.created","sequence_number":1,"response":{"id":"r_lc","status":"in_progress"}}\n\n'
            + comp,
        ),
        (
            "output_item_added_then_created",
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","sequence_number":0,"output_index":0,"item":{"id":"m_lc","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
            b'event: response.created\ndata: {"type":"response.created","sequence_number":1,"response":{"id":"r_lc","status":"in_progress"}}\n\n'
            + comp,
        ),
        (
            "in_progress_then_queued",
            b'event: response.in_progress\ndata: {"type":"response.in_progress","sequence_number":0,"response":{"id":"r_lc","status":"in_progress"}}\n\n'
            b'event: response.queued\ndata: {"type":"response.queued","sequence_number":1,"response":{"id":"r_lc","status":"queued"}}\n\n'
            + comp,
        ),
        (
            "output_item_added_then_queued",
            b'event: response.output_item.added\ndata: {"type":"response.output_item.added","sequence_number":0,"output_index":0,"item":{"id":"m_lc","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
            b'event: response.queued\ndata: {"type":"response.queued","sequence_number":1,"response":{"id":"r_lc","status":"queued"}}\n\n'
            + comp,
        ),
    )
    for name, payload in bad_streams:
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=payload, **kw: _Resp(_p))
        res = preflight._round_trip_http("https://proxy.invalid", "k", OPUS, f"preflight-r142-bad-{name}", preflight.Deadline(5))
        assert res["ok"] is False, (name, res)

    good_streams = (
        (
            "keepalive_then_created_queued_in_progress",
            b'event: keepalive\ndata: {"type":"keepalive","sequence_number":0}\n\n'
            b'event: response.created\ndata: {"type":"response.created","sequence_number":1,"response":{"id":"r_lc","status":"queued"}}\n\n'
            b'event: response.queued\ndata: {"type":"response.queued","sequence_number":2,"response":{"id":"r_lc","status":"queued"}}\n\n'
            b'event: response.in_progress\ndata: {"type":"response.in_progress","sequence_number":3,"response":{"id":"r_lc","status":"in_progress"}}\n\n'
            + comp,
        ),
        (
            "omitted_created_starting_in_progress",
            b'event: response.in_progress\ndata: {"type":"response.in_progress","sequence_number":0,"response":{"id":"r_lc","status":"in_progress"}}\n\n'
            + comp,
        ),
    )
    for name, payload in good_streams:
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=payload, **kw: _Resp(_p))
        res = preflight._round_trip_http("https://proxy.invalid", "k", OPUS, f"preflight-r142-ok-{name}", preflight.Deadline(5))
        assert res["ok"] is True, (name, res)


def test_r143_created_status_regression_anonymous_phase_and_unkeyed_audio(monkeypatch):
    """PR #2280 R142 双审回归：
    1) created(in_progress) -> queued 拒绝，created(queued) -> queued -> in_progress 放行；
    2) 匿名输出项（无 id/output_index）的非字符串 phase 必须拒绝；
    3) 标准无键音频事件（response.audio.{delta,done} / response.audio.transcript.{delta,done}）成对收尾放行，未收尾或 done 后再 delta 拒绝。"""
    import io

    class _Resp:
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __init__(self, data: bytes):
            self._buf = io.BytesIO(data)

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            return self._buf.read(n)

    comp = b'event: response.completed\ndata: {"type":"response.completed","sequence_number":9,"response":{"id":"r_143","status":"completed","output":[{"id":"m_143","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
    cases = (
        (
            "created_in_progress_then_queued_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_143","status":"in_progress"}}\n\n'
            b'event: response.queued\ndata: {"type":"response.queued","sequence_number":1,"response":{"id":"r_143","status":"queued"}}\n\n'
            + comp,
            False,
        ),
        (
            "created_queued_then_queued_then_in_progress_allowed",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_143","status":"queued"}}\n\n'
            b'event: response.queued\ndata: {"type":"response.queued","sequence_number":1,"response":{"id":"r_143","status":"queued"}}\n\n'
            b'event: response.in_progress\ndata: {"type":"response.in_progress","sequence_number":2,"response":{"id":"r_143","status":"in_progress"}}\n\n'
            + comp,
            True,
        ),
        (
            "anonymous_done_non_string_phase_rejected",
            b'event: response.output_item.done\ndata: {"type":"response.output_item.done","sequence_number":0,"item":{"type":"message","role":"assistant","phase":123,"status":"completed","content":[{"type":"output_text","text":"ok"}]}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":1,"response":{"id":"r_143","status":"completed"}}\n\n',
            False,
        ),
        (
            "unkeyed_audio_and_transcript_closed_allowed",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_143","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"delta":"AQ=="}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":2,"delta":"ok"}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":3}\n\n'
            b'event: response.audio.transcript.done\ndata: {"type":"response.audio.transcript.done","sequence_number":4}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":5,"response":{"id":"r_143","status":"completed","output":[{"id":"m_143","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"AQ==","transcript":"ok"}]}]}}\n\n',
            True,
        ),
        (
            "unkeyed_audio_unclosed_rejected",
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":0,"delta":"AQ=="}\n\n'
            + comp,
            False,
        ),
        (
            "unkeyed_transcript_unclosed_rejected",
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":0,"delta":"hi"}\n\n'
            + comp,
            False,
        ),
        (
            "unkeyed_audio_delta_after_done_rejected",
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":1}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":2,"delta":"Ag=="}\n\n'
            + comp,
            False,
        ),
        (
            "unkeyed_transcript_delta_after_done_rejected",
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":0,"delta":"a"}\n\n'
            b'event: response.audio.transcript.done\ndata: {"type":"response.audio.transcript.done","sequence_number":1}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":2,"delta":"b"}\n\n'
            + comp,
            False,
        ),
    )
    for name, payload, want_ok in cases:
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=payload, **kw: _Resp(_p))
        res = preflight._round_trip_http("https://proxy.invalid", "k", OPUS, f"preflight-r143-{name}", preflight.Deadline(5))
        assert res["ok"] is want_ok, (name, res)


def test_r144_keyed_audio_channels_optional_part_fields_and_trailer_header(monkeypatch):
    """PR #2280 R143 双审回归：
    1) Sol P1: 带键音频与转写交错通道须各自收尾；仅一方 done 或提前 content_part.done 必拒；
    2) Astra P2 #1: output_text 携带非字符串 refusal 对象必拒；
    3) Astra P2 #2: 响应头 Trailer 声明禁用尾字段（即便实际尾段为空）必拒，合规 Trailer 放行。"""
    import io
    import socket

    class _Resp:
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __init__(self, data: bytes):
            self._buf = io.BytesIO(data)

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            return self._buf.read(n)

    audio_comp = b'event: response.completed\ndata: {"type":"response.completed","sequence_number":9,"response":{"id":"r_144","status":"completed","output":[{"id":"m_144","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"AQ==","transcript":"hi"},{"type":"output_text","text":"ok"}]}]}}\n\n'
    sse_cases = (
        (
            "keyed_audio_done_transcript_unclosed_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_144","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"item_id":"m_144","output_index":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":2,"item_id":"m_144","output_index":0,"content_index":0,"delta":"hi"}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":3,"item_id":"m_144","output_index":0,"content_index":0}\n\n'
            + audio_comp,
            False,
        ),
        (
            "keyed_transcript_done_audio_unclosed_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_144","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"item_id":"m_144","output_index":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":2,"item_id":"m_144","output_index":0,"content_index":0,"delta":"hi"}\n\n'
            b'event: response.audio.transcript.done\ndata: {"type":"response.audio.transcript.done","sequence_number":3,"item_id":"m_144","output_index":0,"content_index":0}\n\n'
            + audio_comp,
            False,
        ),
        (
            "keyed_audio_part_done_before_audio_done_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_144","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"item_id":"m_144","output_index":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.content_part.done\ndata: {"type":"response.content_part.done","sequence_number":2,"item_id":"m_144","output_index":0,"content_index":0,"part":{"type":"output_audio"}}\n\n'
            + audio_comp,
            False,
        ),
        (
            "keyed_audio_and_transcript_both_done_allowed",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_144","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"item_id":"m_144","output_index":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":2,"item_id":"m_144","output_index":0,"content_index":0,"delta":"hi"}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":3,"item_id":"m_144","output_index":0,"content_index":0}\n\n'
            b'event: response.audio.transcript.done\ndata: {"type":"response.audio.transcript.done","sequence_number":4,"item_id":"m_144","output_index":0,"content_index":0}\n\n'
            b'event: response.content_part.done\ndata: {"type":"response.content_part.done","sequence_number":5,"item_id":"m_144","output_index":0,"content_index":0,"part":{"type":"output_audio","data":"AQ==","transcript":"hi"}}\n\n'
            + audio_comp,
            True,
        ),
        (
            "output_text_with_non_string_refusal_object_rejected",
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":0,"response":{"id":"r_144_r","status":"completed","output":[{"id":"m_144_r","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok","refusal":{"bad":true}}]}]}}\n\n',
            False,
        ),
        (
            "unkeyed_audio_mismatched_content_index_rejected",
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"content_index":1,"delta":"Ag=="}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":2,"content_index":0}\n\n'
            + audio_comp,
            False,
        ),
        (
            "unkeyed_audio_indexed_delta_unindexed_done_rejected",
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":1}\n\n'
            + audio_comp,
            False,
        ),
        (
            "unkeyed_audio_distinct_content_indices_idx1_text_rejected",
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"content_index":1,"delta":"Ag=="}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":2,"content_index":0}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":3,"content_index":1}\n\n'
            + audio_comp,
            False,
        ),
        (
            "unkeyed_audio_distinct_content_indices_both_output_audio_allowed",
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"content_index":1,"delta":"Ag=="}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":2,"content_index":0}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":3,"content_index":1}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":4,"response":{"id":"r_144_2a","status":"completed","output":[{"id":"m_144_2a","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"AQ=="},{"type":"output_audio","data":"Ag=="}]}]}}\n\n',
            True,
        ),
        (
            "r149_agreeing_snapshots_wrong_audio_data_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_149a","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"item_id":"m_149a","output_index":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":2,"item_id":"m_149a","output_index":0,"content_index":0,"delta":"hi"}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":3,"item_id":"m_149a","output_index":0,"content_index":0}\n\n'
            b'event: response.audio.transcript.done\ndata: {"type":"response.audio.transcript.done","sequence_number":4,"item_id":"m_149a","output_index":0,"content_index":0}\n\n'
            b'event: response.output_item.done\ndata: {"type":"response.output_item.done","sequence_number":5,"output_index":0,"item":{"id":"m_149a","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"Ag==","transcript":"hi"},{"type":"output_text","text":"ok"}]}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":6,"response":{"id":"r_149a","status":"completed","output":[{"id":"m_149a","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"Ag==","transcript":"hi"},{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
        (
            "r149_agreeing_snapshots_wrong_transcript_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_149b","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"item_id":"m_149b","output_index":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":2,"item_id":"m_149b","output_index":0,"content_index":0,"delta":"hi"}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":3,"item_id":"m_149b","output_index":0,"content_index":0}\n\n'
            b'event: response.audio.transcript.done\ndata: {"type":"response.audio.transcript.done","sequence_number":4,"item_id":"m_149b","output_index":0,"content_index":0}\n\n'
            b'event: response.output_item.done\ndata: {"type":"response.output_item.done","sequence_number":5,"output_index":0,"item":{"id":"m_149b","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"AQ==","transcript":"bye"},{"type":"output_text","text":"ok"}]}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":6,"response":{"id":"r_149b","status":"completed","output":[{"id":"m_149b","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"AQ==","transcript":"bye"},{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
        (
            "r149_agreeing_snapshots_type_tag_only_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_149c","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"item_id":"m_149c","output_index":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":2,"item_id":"m_149c","output_index":0,"content_index":0,"delta":"hi"}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":3,"item_id":"m_149c","output_index":0,"content_index":0}\n\n'
            b'event: response.audio.transcript.done\ndata: {"type":"response.audio.transcript.done","sequence_number":4,"item_id":"m_149c","output_index":0,"content_index":0}\n\n'
            b'event: response.output_item.done\ndata: {"type":"response.output_item.done","sequence_number":5,"output_index":0,"item":{"id":"m_149c","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio"},{"type":"output_text","text":"ok"}]}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":6,"response":{"id":"r_149c","status":"completed","output":[{"id":"m_149c","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio"},{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
        (
            "r149_multichunk_unaligned_base64_and_transcript_match_allowed",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_149d","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"item_id":"m_149d","output_index":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":2,"item_id":"m_149d","output_index":0,"content_index":0,"delta":"Ag=="}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":3,"item_id":"m_149d","output_index":0,"content_index":0,"delta":"he"}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":4,"item_id":"m_149d","output_index":0,"content_index":0,"delta":"llo"}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":5,"item_id":"m_149d","output_index":0,"content_index":0}\n\n'
            b'event: response.audio.transcript.done\ndata: {"type":"response.audio.transcript.done","sequence_number":6,"item_id":"m_149d","output_index":0,"content_index":0,"transcript":"hello"}\n\n'
            b'event: response.content_part.done\ndata: {"type":"response.content_part.done","sequence_number":7,"item_id":"m_149d","output_index":0,"content_index":0,"part":{"type":"output_audio","data":"AQI=","transcript":"hello"}}\n\n'
            b'event: response.output_item.done\ndata: {"type":"response.output_item.done","sequence_number":8,"output_index":0,"item":{"id":"m_149d","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"AQI=","transcript":"hello"},{"type":"output_text","text":"ok"}]}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":9,"response":{"id":"r_149d","status":"completed","output":[{"id":"m_149d","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"AQI=","transcript":"hello"},{"type":"output_text","text":"ok"}]}]}}\n\n',
            True,
        ),
        (
            "r149_keyed_omitted_cidx_wrong_payload_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_149e","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"item_id":"m_149e","output_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":2,"item_id":"m_149e","output_index":0}\n\n'
            b'event: response.output_item.done\ndata: {"type":"response.output_item.done","sequence_number":3,"output_index":0,"item":{"id":"m_149e","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"Ag=="}]}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":4,"response":{"id":"r_149e","status":"completed","output":[{"id":"m_149e","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"Ag=="}]}]}}\n\n',
            False,
        ),
        (
            "r149_unkeyed_wrong_audio_payload_rejected",
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":1,"content_index":0}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":2,"response":{"id":"r_149f","status":"completed","output":[{"id":"m_149f","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"Ag=="}]}]}}\n\n',
            False,
        ),
        (
            "r149_transcript_done_conflicting_transcript_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_149g","status":"in_progress"}}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":1,"item_id":"m_149g","output_index":0,"content_index":0,"delta":"hi"}\n\n'
            b'event: response.audio.transcript.done\ndata: {"type":"response.audio.transcript.done","sequence_number":2,"item_id":"m_149g","output_index":0,"content_index":0,"transcript":"wrong"}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":3,"response":{"id":"r_149g","status":"completed","output":[{"id":"m_149g","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","transcript":"wrong"}]}]}}\n\n',
            False,
        ),
        (
            "r150_in_progress_tampered_audio_after_audio_done_then_restored_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_150a","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"item_id":"m_150a","output_index":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":2,"item_id":"m_150a","output_index":0,"content_index":0}\n\n'
            b'event: response.in_progress\ndata: {"type":"response.in_progress","sequence_number":3,"response":{"id":"r_150a","status":"in_progress","output":[{"id":"m_150a","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_audio","data":"Ag=="}]}]}}\n\n'
            b'event: response.output_item.done\ndata: {"type":"response.output_item.done","sequence_number":4,"output_index":0,"item":{"id":"m_150a","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"AQ=="}]}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":5,"response":{"id":"r_150a","status":"completed","output":[{"id":"m_150a","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"AQ=="}]}]}}\n\n',
            False,
        ),
        (
            "r150_in_progress_tampered_transcript_after_transcript_done_then_restored_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_150b","status":"in_progress"}}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":1,"item_id":"m_150b","output_index":0,"content_index":0,"delta":"hi"}\n\n'
            b'event: response.audio.transcript.done\ndata: {"type":"response.audio.transcript.done","sequence_number":2,"item_id":"m_150b","output_index":0,"content_index":0,"transcript":"hi"}\n\n'
            b'event: response.in_progress\ndata: {"type":"response.in_progress","sequence_number":3,"response":{"id":"r_150b","status":"in_progress","output":[{"id":"m_150b","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_audio","transcript":"bye"}]}]}}\n\n'
            b'event: response.output_item.done\ndata: {"type":"response.output_item.done","sequence_number":4,"output_index":0,"item":{"id":"m_150b","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","transcript":"hi"}]}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":5,"response":{"id":"r_150b","status":"completed","output":[{"id":"m_150b","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","transcript":"hi"}]}]}}\n\n',
            False,
        ),
        (
            "r150_in_progress_finalized_audio_with_open_transcript_growing_allowed",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_150d","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"item_id":"m_150d","output_index":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":2,"item_id":"m_150d","output_index":0,"content_index":0}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":3,"item_id":"m_150d","output_index":0,"content_index":0,"delta":"he"}\n\n'
            b'event: response.in_progress\ndata: {"type":"response.in_progress","sequence_number":4,"response":{"id":"r_150d","status":"in_progress","output":[{"id":"m_150d","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_audio","data":"AQ==","transcript":"hello"}]}]}}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":5,"item_id":"m_150d","output_index":0,"content_index":0,"delta":"llo"}\n\n'
            b'event: response.audio.transcript.done\ndata: {"type":"response.audio.transcript.done","sequence_number":6,"item_id":"m_150d","output_index":0,"content_index":0,"transcript":"hello"}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":7,"response":{"id":"r_150d","status":"completed","output":[{"id":"m_150d","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"AQ==","transcript":"hello"}]}]}}\n\n',
            True,
        ),
        (
            "r150_in_progress_adds_transcript_after_content_part_done_froze_data_only_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_150e","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"item_id":"m_150e","output_index":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":2,"item_id":"m_150e","output_index":0,"content_index":0}\n\n'
            b'event: response.content_part.done\ndata: {"type":"response.content_part.done","sequence_number":3,"item_id":"m_150e","output_index":0,"content_index":0,"part":{"type":"output_audio","data":"AQ=="}}\n\n'
            b'event: response.in_progress\ndata: {"type":"response.in_progress","sequence_number":4,"response":{"id":"r_150e","status":"in_progress","output":[{"id":"m_150e","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_audio","data":"AQ==","transcript":"forged"}]}]}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":5,"response":{"id":"r_150e","status":"completed","output":[{"id":"m_150e","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"AQ=="}]}]}}\n\n',
            False,
        ),
        (
            "r150_incomplete_explicit_text_only_after_unkeyed_transcript_done_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_150i","status":"in_progress"}}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":1,"delta":"hi"}\n\n'
            b'event: response.audio.transcript.done\ndata: {"type":"response.audio.transcript.done","sequence_number":2,"transcript":"hi"}\n\n'
            b'event: response.incomplete\ndata: {"type":"response.incomplete","sequence_number":3,"response":{"id":"r_150i","status":"incomplete","incomplete_details":{"reason":"max_output_tokens"},"output":[{"id":"m_150i","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_text","text":"only text"}]}]}}\n\n',
            False,
        ),
        (
            "r150_incomplete_explicit_wrong_unkeyed_audio_digest_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_150j","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":2,"content_index":0}\n\n'
            b'event: response.incomplete\ndata: {"type":"response.incomplete","sequence_number":3,"response":{"id":"r_150j","status":"incomplete","incomplete_details":{"reason":"max_output_tokens"},"output":[{"id":"m_150j","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","data":"Ag=="}]}]}}\n\n',
            False,
        ),
        (
            "r150_incomplete_empty_output_with_unfinished_unkeyed_audio_allowed",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_150k","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"delta":"AQ=="}\n\n'
            b'event: response.incomplete\ndata: {"type":"response.incomplete","sequence_number":2,"response":{"id":"r_150k","status":"incomplete","incomplete_details":{"reason":"max_output_tokens"},"output":[]}}\n\n',
            True,
        ),
        (
            "r150_non_canonical_Transcript_only_on_transcript_done_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_150f","status":"in_progress"}}\n\n'
            b'event: response.audio.transcript.delta\ndata: {"type":"response.audio.transcript.delta","sequence_number":1,"item_id":"m_150f","output_index":0,"content_index":0,"delta":"hi"}\n\n'
            b'event: response.audio.transcript.done\ndata: {"type":"response.audio.transcript.done","sequence_number":2,"item_id":"m_150f","output_index":0,"content_index":0,"Transcript":"bye"}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":3,"response":{"id":"r_150f","status":"completed","output":[{"id":"m_150f","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","transcript":"hi"}]}]}}\n\n',
            False,
        ),
        (
            "r150_non_canonical_Transcript_only_on_output_audio_part_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_150g","status":"in_progress"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":1,"response":{"id":"r_150g","status":"completed","output":[{"id":"m_150g","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","Transcript":"hi"},{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
        (
            "r150_non_canonical_Data_only_on_output_audio_part_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_150h","status":"in_progress"}}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":1,"response":{"id":"r_150h","status":"completed","output":[{"id":"m_150h","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","Data":"AQ=="},{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
        (
            "unkeyed_audio_omitted_cidx_text_only_rejected",
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":1}\n\n'
            b'event: response.completed\ndata: {"type":"response.completed","sequence_number":2,"response":{"id":"r_144_tx","status":"completed","output":[{"id":"m_144_tx","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
        (
            "keyed_audio_indexed_delta_unindexed_done_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_144","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"item_id":"m_144","output_index":0,"content_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":2,"item_id":"m_144","output_index":0}\n\n'
            + audio_comp,
            False,
        ),
        (
            "keyed_audio_unindexed_delta_indexed_done_rejected",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_144","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"item_id":"m_144","output_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":2,"item_id":"m_144","output_index":0,"content_index":0}\n\n'
            + audio_comp,
            False,
        ),
        (
            "keyed_audio_unindexed_delta_unindexed_done_allowed",
            b'event: response.created\ndata: {"type":"response.created","sequence_number":0,"response":{"id":"r_144","status":"in_progress"}}\n\n'
            b'event: response.audio.delta\ndata: {"type":"response.audio.delta","sequence_number":1,"item_id":"m_144","output_index":0,"delta":"AQ=="}\n\n'
            b'event: response.audio.done\ndata: {"type":"response.audio.done","sequence_number":2,"item_id":"m_144","output_index":0}\n\n'
            + audio_comp,
            True,
        ),
    )
    for name, payload, want_ok in sse_cases:
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=payload, **kw: _Resp(_p))
        res = preflight._round_trip_http("https://proxy.invalid", "k", OPUS, f"preflight-r144-{name}", preflight.Deadline(5))
        assert res["ok"] is want_ok, (name, res)

    # Real local HTTP/1.1 chunked socket test for Trailer declaration header with empty trailing section.
    monkeypatch.undo()
    sse_body = b'event: response.completed\ndata: {"type":"response.completed","sequence_number":0,"response":{"id":"r_tr","status":"completed","output":[{"id":"m_tr","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n'
    chunked_body = f"{len(sse_body):x}\r\n".encode("ascii") + sse_body + b"\r\n0\r\n\r\n"
    for name, trailer_hdr, want_ok in (
        ("forbidden_content_type_empty_trailers", b"Trailer: Content-Type\r\n", False),
        ("forbidden_content_encoding_empty_trailers", b"Trailer: X-Ok, Content-Encoding\r\n", False),
        ("benign_x_checksum_empty_trailers", b"Trailer: X-Checksum\r\n", True),
    ):
        raw_resp = (
            b"HTTP/1.1 200 OK\r\nContent-Type: text/event-stream\r\nTransfer-Encoding: chunked\r\n"
            + trailer_hdr
            + b"Connection: close\r\n\r\n"
            + chunked_body
        )
        srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        srv.bind(("127.0.0.1", 0))  # DevSkim: ignore DS162092 本地 Trailer 响应头回归
        srv.listen(1)
        port = srv.getsockname()[1]

        def _serve(s=srv, payload=raw_resp):
            try:
                conn, _ = s.accept()
                try:
                    conn.settimeout(2)
                    buf = b""
                    while b"\r\n\r\n" not in buf:
                        c = conn.recv(4096)
                        if not c:
                            break
                        buf += c
                    head, _, rest = buf.partition(b"\r\n\r\n")
                    req_cl = 0
                    for hl in head.split(b"\r\n")[1:]:
                        hn, _, hv = hl.partition(b":")
                        if hn.strip().lower() == b"content-length":
                            req_cl = int(hv.strip())
                            break
                    while len(rest) < req_cl:
                        c = conn.recv(4096)
                        if not c:
                            break
                        rest += c
                    conn.sendall(payload)
                    conn.shutdown(socket.SHUT_WR)
                except OSError:
                    pass
                finally:
                    conn.close()
            finally:
                s.close()

        th = threading.Thread(target=_serve, daemon=True)
        th.start()
        res = preflight._round_trip_http(
            f"http://127.0.0.1:{port}",  # DevSkim: ignore DS162092 本地 Trailer 响应头回归
            KEY,
            OPUS,
            f"preflight-r144-tr-{name}",
            preflight.Deadline(3),
        )
        th.join(timeout=3)
        assert res["ok"] is want_ok, (name, res)


def test_r147_unindexed_keyed_audio_requires_output_audio_in_final_snapshot(monkeypatch):
    import io
    # PR #2280 R146 dual-review Astra P1: keyed audio/transcript events omitting content_index
    # MUST still require the item's final snapshot to contain at least one output_audio part
    # (without misinterpreting omitted content_index as 0).
    cases = [
        (
            "item_id_audio_omitted_cidx_text_only_output_item_done_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r147a", "model": OPUS, "status": "in_progress"}},
                {"type": "response.output_item.added", "sequence_number": 1, "output_index": 0, "item": {"id": "m147a", "type": "message", "role": "assistant", "status": "in_progress", "content": []}},
                {"type": "response.audio.delta", "sequence_number": 2, "item_id": "m147a", "output_index": 0, "delta": "AA=="},
                {"type": "response.audio.done", "sequence_number": 3, "item_id": "m147a", "output_index": 0},
                {"type": "response.output_item.done", "sequence_number": 4, "output_index": 0, "item": {"id": "m147a", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_text", "text": "only text"}]}},
                {"type": "response.completed", "sequence_number": 5, "response": {"id": "r147a", "model": OPUS, "status": "completed", "output": [{"id": "m147a", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_text", "text": "only text"}]}]}},
            ],
            False,
        ),
        (
            "item_id_audio_omitted_cidx_text_only_completed_without_item_done_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r147b", "model": OPUS, "status": "in_progress"}},
                {"type": "response.audio.delta", "sequence_number": 1, "item_id": "m147b", "output_index": 0, "delta": "AA=="},
                {"type": "response.audio.done", "sequence_number": 2, "item_id": "m147b", "output_index": 0},
                {"type": "response.completed", "sequence_number": 3, "response": {"id": "r147b", "model": OPUS, "status": "completed", "output": [{"id": "m147b", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_text", "text": "only text"}]}]}},
            ],
            False,
        ),
        (
            "output_index_migrated_transcript_omitted_cidx_text_only_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r147c", "model": OPUS, "status": "in_progress"}},
                {"type": "response.audio.transcript.delta", "sequence_number": 1, "output_index": 0, "delta": "hi"},
                {"type": "response.audio.transcript.done", "sequence_number": 2, "output_index": 0},
                {"type": "response.output_item.done", "sequence_number": 3, "output_index": 0, "item": {"id": "m147c", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_text", "text": "hi"}]}},
                {"type": "response.completed", "sequence_number": 4, "response": {"id": "r147c", "model": OPUS, "status": "completed", "output": [{"id": "m147c", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_text", "text": "hi"}]}]}},
            ],
            False,
        ),
        (
            "omitted_cidx_audio_matched_at_nonzero_content_index_allowed",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r147d", "model": OPUS, "status": "in_progress"}},
                {"type": "response.output_item.added", "sequence_number": 1, "output_index": 0, "item": {"id": "m147d", "type": "message", "role": "assistant", "status": "in_progress", "content": []}},
                {"type": "response.audio.delta", "sequence_number": 2, "item_id": "m147d", "output_index": 0, "delta": "AA=="},
                {"type": "response.audio.done", "sequence_number": 3, "item_id": "m147d", "output_index": 0},
                {"type": "response.output_item.done", "sequence_number": 4, "output_index": 0, "item": {"id": "m147d", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_text", "text": "hello"}, {"type": "output_audio", "data": "AA==", "transcript": "hi"}]}},
                {"type": "response.completed", "sequence_number": 5, "response": {"id": "r147d", "model": OPUS, "status": "completed", "output": [{"id": "m147d", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_text", "text": "hello"}, {"type": "output_audio", "data": "AA==", "transcript": "hi"}]}]}},
            ],
            True,
        ),
    ]
    for name, events, want_ok in cases:
        sse = "".join(f"data: {json.dumps(ev)}\n\n" for ev in events).encode("utf-8")

        class _Resp:
            status = 200
            headers = [("Content-Type", "text/event-stream")]

            def __init__(self, body=sse):
                self._buf = io.BytesIO(body)

            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

            def read1(self, n=-1):
                return self._buf.read(n)

            def read(self, n=-1):
                return self._buf.read(n)

        monkeypatch.setattr(preflight, "_open_http", lambda *a, _r=_Resp, **kw: _r())
        res = preflight._round_trip_http(LOCAL, KEY, OPUS, f"preflight-r147-{name}", preflight.Deadline(3))
        assert res["http_status"] == 200, (name, res)
        assert res["ok"] is want_ok, (name, res)


def test_r151_seen_done_audio_dedup_and_total_cap(monkeypatch):
    """PR #2280 R151 Astra P1: 重复 output_item.done 须先去重不耗尽预算，跨索引不同摘要总量超 4096 须显式拒绝。"""
    import io

    dup_content = [{"type": "output_audio", "transcript": f"t-{i}"} for i in range(64)]
    dup_item = {"id": "m_dup", "type": "message", "role": "assistant", "status": "completed", "content": dup_content}
    dup_events = [
        {"type": "response.created", "sequence_number": 0, "response": {"id": "r_dup", "model": OPUS, "status": "in_progress"}},
        *[
            {"type": "response.output_item.done", "sequence_number": seq, "output_index": 0, "item": dup_item}
            for seq in range(1, 70)
        ],
        {"type": "response.completed", "sequence_number": 70, "response": {"id": "r_dup", "model": OPUS, "status": "completed", "output": [dup_item]}},
    ]

    over_events = [
        {"type": "response.created", "sequence_number": 0, "response": {"id": "r_over", "model": OPUS, "status": "in_progress"}},
        *[
            {
                "type": "response.output_item.done",
                "sequence_number": msg + 1,
                "item": {
                    "type": "message",
                    "role": "assistant",
                    "status": "completed",
                    "content": [{"type": "output_audio", "transcript": f"m{msg}-p{i}"} for i in range(256)],
                },
            }
            for msg in range(17)
        ],
        {"type": "response.completed", "sequence_number": 18, "response": {"id": "r_over", "model": OPUS, "status": "completed", "output": []}},
    ]

    for name, events, want_ok in (("dup_ok", dup_events, True), ("over_4096_rejected", over_events, False)):
        sse = "".join(f"data: {json.dumps(ev)}\n\n" for ev in events).encode("utf-8")

        class _Resp:
            status = 200
            headers = [("Content-Type", "text/event-stream")]

            def __init__(self, body=sse):
                self._buf = io.BytesIO(body)

            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

            def read1(self, n=-1):
                return self._buf.read(n)

            def read(self, n=-1):
                return self._buf.read(n)

        monkeypatch.setattr(preflight, "_open_http", lambda *a, _r=_Resp, **kw: _r())
        res = preflight._round_trip_http(LOCAL, KEY, OPUS, f"preflight-r151-{name}", preflight.Deadline(5))
        assert res["http_status"] == 200, (name, res)
        assert res["ok"] is want_ok, (name, res)


def test_r152_audio_snapshot_prefix_continuation_and_conflict(monkeypatch):
    """PR #2280 R152 Astra P2: 进行中快照的 output_audio 转写/数据前缀须作为后续增量种子并约束终态。"""
    import io

    cases = [
        (
            "prefix_continued_by_deltas_allowed",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_152a", "model": OPUS, "status": "in_progress"}},
                {"type": "response.in_progress", "sequence_number": 1, "response": {"id": "r_152a", "model": OPUS, "status": "in_progress", "output": [{"id": "m_152a", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_audio", "data": "AQ==", "transcript": "he"}]}]}},
                {"type": "response.audio.delta", "sequence_number": 2, "item_id": "m_152a", "output_index": 0, "content_index": 0, "delta": "Ag=="},
                {"type": "response.audio.transcript.delta", "sequence_number": 3, "item_id": "m_152a", "output_index": 0, "content_index": 0, "delta": "llo"},
                {"type": "response.audio.done", "sequence_number": 4, "item_id": "m_152a", "output_index": 0, "content_index": 0},
                {"type": "response.audio.transcript.done", "sequence_number": 5, "item_id": "m_152a", "output_index": 0, "content_index": 0, "transcript": "hello"},
                {"type": "response.completed", "sequence_number": 6, "response": {"id": "r_152a", "model": OPUS, "status": "completed", "output": [{"id": "m_152a", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio", "data": "AQI=", "transcript": "hello"}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            True,
        ),
        (
            "prefix_grown_without_deltas_allowed",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_152b", "model": OPUS, "status": "in_progress"}},
                {"type": "response.in_progress", "sequence_number": 1, "response": {"id": "r_152b", "model": OPUS, "status": "in_progress", "output": [{"id": "m_152b", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_audio", "transcript": "he"}]}]}},
                {"type": "response.completed", "sequence_number": 2, "response": {"id": "r_152b", "model": OPUS, "status": "completed", "output": [{"id": "m_152b", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio", "transcript": "hello"}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            True,
        ),
        (
            "prefix_conflict_without_deltas_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_152c", "model": OPUS, "status": "in_progress"}},
                {"type": "response.in_progress", "sequence_number": 1, "response": {"id": "r_152c", "model": OPUS, "status": "in_progress", "output": [{"id": "m_152c", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_audio", "transcript": "he"}]}]}},
                {"type": "response.completed", "sequence_number": 2, "response": {"id": "r_152c", "model": OPUS, "status": "completed", "output": [{"id": "m_152c", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio", "transcript": "bye"}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            False,
        ),
        (
            "prefix_omitted_in_completed_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_152d", "model": OPUS, "status": "in_progress"}},
                {"type": "response.in_progress", "sequence_number": 1, "response": {"id": "r_152d", "model": OPUS, "status": "in_progress", "output": [{"id": "m_152d", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_audio", "transcript": "he"}]}]}},
                {"type": "response.completed", "sequence_number": 2, "response": {"id": "r_152d", "model": OPUS, "status": "completed", "output": [{"id": "m_152d", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio"}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            False,
        ),
        (
            "audio_data_prefix_conflict_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_152e", "model": OPUS, "status": "in_progress"}},
                {"type": "response.in_progress", "sequence_number": 1, "response": {"id": "r_152e", "model": OPUS, "status": "in_progress", "output": [{"id": "m_152e", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_audio", "data": "AQ=="}]}]}},
                {"type": "response.completed", "sequence_number": 2, "response": {"id": "r_152e", "model": OPUS, "status": "completed", "output": [{"id": "m_152e", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio", "data": "Ag=="}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            False,
        ),
        (
            "prefix_regresses_in_second_in_progress_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_152f", "model": OPUS, "status": "in_progress"}},
                {"type": "response.in_progress", "sequence_number": 1, "response": {"id": "r_152f", "model": OPUS, "status": "in_progress", "output": [{"id": "m_152f", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_audio", "transcript": "he"}]}]}},
                {"type": "response.in_progress", "sequence_number": 2, "response": {"id": "r_152f", "model": OPUS, "status": "in_progress", "output": [{"id": "m_152f", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_audio", "transcript": "ha"}]}]}},
                {"type": "response.completed", "sequence_number": 3, "response": {"id": "r_152f", "model": OPUS, "status": "completed", "output": [{"id": "m_152f", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio", "transcript": "hello"}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            False,
        ),
    ]
    for name, events, want_ok in cases:
        sse = "".join(f"data: {json.dumps(ev)}\n\n" for ev in events).encode("utf-8")

        class _Resp:
            status = 200
            headers = [("Content-Type", "text/event-stream")]

            def __init__(self, body=sse):
                self._buf = io.BytesIO(body)

            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

            def read1(self, n=-1):
                return self._buf.read(n)

            def read(self, n=-1):
                return self._buf.read(n)

        monkeypatch.setattr(preflight, "_open_http", lambda *a, _r=_Resp, **kw: _r())
        res = preflight._round_trip_http(LOCAL, KEY, OPUS, f"preflight-r152-{name}", preflight.Deadline(5))
        assert res["http_status"] == 200, (name, res)
        assert res["ok"] is want_ok, (name, res)


def test_r153_open_audio_delta_non_withdrawal_in_snapshots(monkeypatch):
    """PR #2280 R153 Astra P2: 进行中快照不得撤回或改写尚未 .done 的音频/转写增量，同时允许领先于增量的合法快照增长。"""
    import io

    cases = [
        (
            "open_transcript_delta_withdrawn_in_in_progress_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_153a", "model": OPUS, "status": "in_progress"}},
                {"type": "response.audio.transcript.delta", "sequence_number": 1, "item_id": "m_153a", "output_index": 0, "content_index": 0, "delta": "hello"},
                {"type": "response.in_progress", "sequence_number": 2, "response": {"id": "r_153a", "model": OPUS, "status": "in_progress", "output": [{"id": "m_153a", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_audio", "transcript": "he"}]}]}},
                {"type": "response.audio.transcript.done", "sequence_number": 3, "item_id": "m_153a", "output_index": 0, "content_index": 0, "transcript": "hello"},
                {"type": "response.completed", "sequence_number": 4, "response": {"id": "r_153a", "model": OPUS, "status": "completed", "output": [{"id": "m_153a", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio", "transcript": "hello"}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            False,
        ),
        (
            "open_transcript_delta_omitted_in_in_progress_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_153b", "model": OPUS, "status": "in_progress"}},
                {"type": "response.audio.transcript.delta", "sequence_number": 1, "item_id": "m_153b", "output_index": 0, "content_index": 0, "delta": "hello"},
                {"type": "response.in_progress", "sequence_number": 2, "response": {"id": "r_153b", "model": OPUS, "status": "in_progress", "output": [{"id": "m_153b", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_audio"}]}]}},
                {"type": "response.audio.transcript.done", "sequence_number": 3, "item_id": "m_153b", "output_index": 0, "content_index": 0, "transcript": "hello"},
                {"type": "response.completed", "sequence_number": 4, "response": {"id": "r_153b", "model": OPUS, "status": "completed", "output": [{"id": "m_153b", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio", "transcript": "hello"}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            False,
        ),
        (
            "open_audio_data_delta_withdrawn_in_in_progress_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_153c", "model": OPUS, "status": "in_progress"}},
                {"type": "response.audio.delta", "sequence_number": 1, "item_id": "m_153c", "output_index": 0, "content_index": 0, "delta": "AQI="},
                {"type": "response.in_progress", "sequence_number": 2, "response": {"id": "r_153c", "model": OPUS, "status": "in_progress", "output": [{"id": "m_153c", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_audio", "data": "AQ=="}]}]}},
                {"type": "response.audio.done", "sequence_number": 3, "item_id": "m_153c", "output_index": 0, "content_index": 0},
                {"type": "response.completed", "sequence_number": 4, "response": {"id": "r_153c", "model": OPUS, "status": "completed", "output": [{"id": "m_153c", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio", "data": "AQI="}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            False,
        ),
        (
            "snapshot_seed_plus_delta_regressed_in_second_in_progress_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_153d", "model": OPUS, "status": "in_progress"}},
                {"type": "response.in_progress", "sequence_number": 1, "response": {"id": "r_153d", "model": OPUS, "status": "in_progress", "output": [{"id": "m_153d", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_audio", "transcript": "he"}]}]}},
                {"type": "response.audio.transcript.delta", "sequence_number": 2, "item_id": "m_153d", "output_index": 0, "content_index": 0, "delta": "llo"},
                {"type": "response.in_progress", "sequence_number": 3, "response": {"id": "r_153d", "model": OPUS, "status": "in_progress", "output": [{"id": "m_153d", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_audio", "transcript": "he"}]}]}},
                {"type": "response.audio.transcript.done", "sequence_number": 4, "item_id": "m_153d", "output_index": 0, "content_index": 0, "transcript": "hello"},
                {"type": "response.completed", "sequence_number": 5, "response": {"id": "r_153d", "model": OPUS, "status": "completed", "output": [{"id": "m_153d", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio", "transcript": "hello"}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            False,
        ),
        (
            "omitted_content_index_open_transcript_delta_withdrawn_in_in_progress_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_153e", "model": OPUS, "status": "in_progress"}},
                {"type": "response.audio.transcript.delta", "sequence_number": 1, "item_id": "m_153e", "output_index": 0, "delta": "hello"},
                {"type": "response.in_progress", "sequence_number": 2, "response": {"id": "r_153e", "model": OPUS, "status": "in_progress", "output": [{"id": "m_153e", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_audio", "transcript": "he"}]}]}},
                {"type": "response.audio.transcript.done", "sequence_number": 3, "item_id": "m_153e", "output_index": 0, "transcript": "hello"},
                {"type": "response.completed", "sequence_number": 4, "response": {"id": "r_153e", "model": OPUS, "status": "completed", "output": [{"id": "m_153e", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio", "transcript": "hello"}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            False,
        ),
        (
            "open_transcript_delta_grown_in_in_progress_allowed",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_153f", "model": OPUS, "status": "in_progress"}},
                {"type": "response.audio.transcript.delta", "sequence_number": 1, "item_id": "m_153f", "output_index": 0, "content_index": 0, "delta": "he"},
                {"type": "response.in_progress", "sequence_number": 2, "response": {"id": "r_153f", "model": OPUS, "status": "in_progress", "output": [{"id": "m_153f", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_audio", "transcript": "hello"}]}]}},
                {"type": "response.audio.transcript.delta", "sequence_number": 3, "item_id": "m_153f", "output_index": 0, "content_index": 0, "delta": "llo"},
                {"type": "response.audio.transcript.done", "sequence_number": 4, "item_id": "m_153f", "output_index": 0, "content_index": 0, "transcript": "hello"},
                {"type": "response.completed", "sequence_number": 5, "response": {"id": "r_153f", "model": OPUS, "status": "completed", "output": [{"id": "m_153f", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio", "transcript": "hello"}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            True,
        ),
    ]
    for name, events, want_ok in cases:
        sse = "".join(f"data: {json.dumps(ev)}\n\n" for ev in events).encode("utf-8")

        class _Resp:
            status = 200
            headers = [("Content-Type", "text/event-stream")]

            def __init__(self, body=sse):
                self._buf = io.BytesIO(body)

            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

            def read1(self, n=-1):
                return self._buf.read(n)

            def read(self, n=-1):
                return self._buf.read(n)

        monkeypatch.setattr(preflight, "_open_http", lambda *a, _r=_Resp, **kw: _r())
        res = preflight._round_trip_http(LOCAL, KEY, OPUS, f"preflight-r153-{name}", preflight.Deadline(5))
        assert res["http_status"] == 200, (name, res)
        assert res["ok"] is want_ok, (name, res)


def test_r154_unkeyed_audio_delta_checked_in_in_progress_snapshots(monkeypatch):
    """PR #2280 R154 Astra P1 #2: 显式 response.in_progress.output 快照须校验匿名音频/转写增量前缀，禁止空快照或回退撤回。"""
    import io

    cases = [
        (
            "unkeyed_transcript_delta_withdrawn_by_empty_in_progress_output_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_154a", "model": OPUS, "status": "in_progress"}},
                {"type": "response.audio.transcript.delta", "sequence_number": 1, "content_index": 0, "delta": "hello"},
                {"type": "response.in_progress", "sequence_number": 2, "response": {"id": "r_154a", "model": OPUS, "status": "in_progress", "output": []}},
                {"type": "response.audio.transcript.done", "sequence_number": 3, "content_index": 0, "transcript": "hello"},
                {"type": "response.completed", "sequence_number": 4, "response": {"id": "r_154a", "model": OPUS, "status": "completed", "output": [{"id": "m_154a", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio", "transcript": "hello"}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            False,
        ),
        (
            "unkeyed_transcript_delta_shortened_in_in_progress_output_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_154b", "model": OPUS, "status": "in_progress"}},
                {"type": "response.audio.transcript.delta", "sequence_number": 1, "content_index": 0, "delta": "hello"},
                {"type": "response.in_progress", "sequence_number": 2, "response": {"id": "r_154b", "model": OPUS, "status": "in_progress", "output": [{"id": "m_154b", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_audio", "transcript": "he"}]}]}},
                {"type": "response.audio.transcript.done", "sequence_number": 3, "content_index": 0, "transcript": "hello"},
                {"type": "response.completed", "sequence_number": 4, "response": {"id": "r_154b", "model": OPUS, "status": "completed", "output": [{"id": "m_154b", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio", "transcript": "hello"}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            False,
        ),
        (
            "unkeyed_audio_data_delta_withdrawn_by_empty_in_progress_output_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_154c", "model": OPUS, "status": "in_progress"}},
                {"type": "response.audio.delta", "sequence_number": 1, "delta": "AQI="},
                {"type": "response.in_progress", "sequence_number": 2, "response": {"id": "r_154c", "model": OPUS, "status": "in_progress", "output": []}},
                {"type": "response.audio.done", "sequence_number": 3},
                {"type": "response.completed", "sequence_number": 4, "response": {"id": "r_154c", "model": OPUS, "status": "completed", "output": [{"id": "m_154c", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio", "data": "AQI="}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            False,
        ),
        (
            "unkeyed_transcript_delta_preserved_in_in_progress_output_allowed",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_154d", "model": OPUS, "status": "in_progress"}},
                {"type": "response.audio.transcript.delta", "sequence_number": 1, "content_index": 0, "delta": "he"},
                {"type": "response.in_progress", "sequence_number": 2, "response": {"id": "r_154d", "model": OPUS, "status": "in_progress", "output": [{"id": "m_154d", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_audio", "transcript": "hello"}]}]}},
                {"type": "response.audio.transcript.delta", "sequence_number": 3, "content_index": 0, "delta": "llo"},
                {"type": "response.audio.transcript.done", "sequence_number": 4, "content_index": 0, "transcript": "hello"},
                {"type": "response.completed", "sequence_number": 5, "response": {"id": "r_154d", "model": OPUS, "status": "completed", "output": [{"id": "m_154d", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio", "transcript": "hello"}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            True,
        ),
        (
            "unkeyed_transcript_delta_with_in_progress_without_output_allowed",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_154e", "model": OPUS, "status": "in_progress"}},
                {"type": "response.audio.transcript.delta", "sequence_number": 1, "content_index": 0, "delta": "hello"},
                {"type": "response.in_progress", "sequence_number": 2, "response": {"id": "r_154e", "model": OPUS, "status": "in_progress"}},
                {"type": "response.audio.transcript.done", "sequence_number": 3, "content_index": 0, "transcript": "hello"},
                {"type": "response.completed", "sequence_number": 4, "response": {"id": "r_154e", "model": OPUS, "status": "completed", "output": [{"id": "m_154e", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_audio", "transcript": "hello"}, {"type": "output_text", "text": "ok"}]}]}},
            ],
            True,
        ),
    ]
    for name, events, want_ok in cases:
        sse = "".join(f"data: {json.dumps(ev)}\n\n" for ev in events).encode("utf-8")

        class _Resp:
            status = 200
            headers = [("Content-Type", "text/event-stream")]

            def __init__(self, body=sse):
                self._buf = io.BytesIO(body)

            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

            def read1(self, n=-1):
                return self._buf.read(n)

            def read(self, n=-1):
                return self._buf.read(n)

        monkeypatch.setattr(preflight, "_open_http", lambda *a, _r=_Resp, **kw: _r())
        res = preflight._round_trip_http(LOCAL, KEY, OPUS, f"preflight-r154-{name}", preflight.Deadline(5))
        assert res["http_status"] == 200, (name, res)
        assert res["ok"] is want_ok, (name, res)


def test_r156_open_text_refusal_tool_reasoning_delta_grown_in_in_progress_snapshots(monkeypatch):
    """PR #2280 R156 Astra P2 #1: 开放文本/refusal/tool/reasoning 通道在非终态 in_progress 快照中允许领先增量增长，但撤回增量或已记快照前缀仍必须失败。"""
    import io

    cases = [
        (
            "open_text_delta_grown_in_in_progress_allowed",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_156a", "model": OPUS, "status": "in_progress"}},
                {"type": "response.output_text.delta", "sequence_number": 1, "item_id": "m_156a", "output_index": 0, "content_index": 0, "delta": "he"},
                {"type": "response.in_progress", "sequence_number": 2, "response": {"id": "r_156a", "model": OPUS, "status": "in_progress", "output": [{"id": "m_156a", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_text", "text": "hello"}]}]}},
                {"type": "response.output_text.delta", "sequence_number": 3, "item_id": "m_156a", "output_index": 0, "content_index": 0, "delta": "llo"},
                {"type": "response.output_text.done", "sequence_number": 4, "item_id": "m_156a", "output_index": 0, "content_index": 0, "text": "hello"},
                {"type": "response.completed", "sequence_number": 5, "response": {"id": "r_156a", "model": OPUS, "status": "completed", "output": [{"id": "m_156a", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_text", "text": "hello"}]}]}},
            ],
            True,
        ),
        (
            "open_text_delta_grown_snapshot_later_withdrawn_in_done_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_156b", "model": OPUS, "status": "in_progress"}},
                {"type": "response.output_text.delta", "sequence_number": 1, "item_id": "m_156b", "output_index": 0, "content_index": 0, "delta": "he"},
                {"type": "response.in_progress", "sequence_number": 2, "response": {"id": "r_156b", "model": OPUS, "status": "in_progress", "output": [{"id": "m_156b", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_text", "text": "hello"}]}]}},
                {"type": "response.output_text.done", "sequence_number": 3, "item_id": "m_156b", "output_index": 0, "content_index": 0, "text": "he"},
                {"type": "response.completed", "sequence_number": 4, "response": {"id": "r_156b", "model": OPUS, "status": "completed", "output": [{"id": "m_156b", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_text", "text": "he"}]}]}},
            ],
            False,
        ),
        (
            "open_text_delta_shortened_in_in_progress_rejected",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_156c", "model": OPUS, "status": "in_progress"}},
                {"type": "response.output_text.delta", "sequence_number": 1, "item_id": "m_156c", "output_index": 0, "content_index": 0, "delta": "he"},
                {"type": "response.in_progress", "sequence_number": 2, "response": {"id": "r_156c", "model": OPUS, "status": "in_progress", "output": [{"id": "m_156c", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "output_text", "text": "h"}]}]}},
                {"type": "response.output_text.done", "sequence_number": 3, "item_id": "m_156c", "output_index": 0, "content_index": 0, "text": "he"},
                {"type": "response.completed", "sequence_number": 4, "response": {"id": "r_156c", "model": OPUS, "status": "completed", "output": [{"id": "m_156c", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "output_text", "text": "he"}]}]}},
            ],
            False,
        ),
        (
            "open_refusal_tool_and_reasoning_grown_in_in_progress_allowed",
            [
                {"type": "response.created", "sequence_number": 0, "response": {"id": "r_156d", "model": OPUS, "status": "in_progress"}},
                {"type": "response.reasoning_summary_text.delta", "sequence_number": 1, "item_id": "rs_156d", "output_index": 0, "summary_index": 0, "delta": "th"},
                {"type": "response.function_call_arguments.delta", "sequence_number": 2, "item_id": "fc_156d", "output_index": 1, "delta": '{"a":'},
                {"type": "response.refusal.delta", "sequence_number": 3, "item_id": "m_156d", "output_index": 2, "content_index": 0, "delta": "no"},
                {"type": "response.in_progress", "sequence_number": 4, "response": {"id": "r_156d", "model": OPUS, "status": "in_progress", "output": [{"id": "rs_156d", "type": "reasoning", "status": "in_progress", "summary": [{"type": "summary_text", "text": "think"}]}, {"id": "fc_156d", "type": "function_call", "call_id": "call_156d", "name": "fn", "status": "in_progress", "arguments": '{"a":1}'}, {"id": "m_156d", "type": "message", "role": "assistant", "status": "in_progress", "content": [{"type": "refusal", "refusal": "nope"}]}]}},
                {"type": "response.reasoning_summary_text.delta", "sequence_number": 5, "item_id": "rs_156d", "output_index": 0, "summary_index": 0, "delta": "ink"},
                {"type": "response.reasoning_summary_text.done", "sequence_number": 6, "item_id": "rs_156d", "output_index": 0, "summary_index": 0, "text": "think"},
                {"type": "response.function_call_arguments.delta", "sequence_number": 7, "item_id": "fc_156d", "output_index": 1, "delta": "1}"},
                {"type": "response.function_call_arguments.done", "sequence_number": 8, "item_id": "fc_156d", "output_index": 1, "arguments": '{"a":1}'},
                {"type": "response.refusal.delta", "sequence_number": 9, "item_id": "m_156d", "output_index": 2, "content_index": 0, "delta": "pe"},
                {"type": "response.refusal.done", "sequence_number": 10, "item_id": "m_156d", "output_index": 2, "content_index": 0, "refusal": "nope"},
                {"type": "response.completed", "sequence_number": 11, "response": {"id": "r_156d", "model": OPUS, "status": "completed", "output": [{"id": "rs_156d", "type": "reasoning", "status": "completed", "summary": [{"type": "summary_text", "text": "think"}]}, {"id": "fc_156d", "type": "function_call", "call_id": "call_156d", "name": "fn", "status": "completed", "arguments": '{"a":1}'}, {"id": "m_156d", "type": "message", "role": "assistant", "status": "completed", "content": [{"type": "refusal", "refusal": "nope"}]}]}},
            ],
            True,
        ),
    ]
    for name, events, want_ok in cases:
        sse = "".join(f"data: {json.dumps(ev)}\n\n" for ev in events).encode("utf-8")

        class _Resp:
            status = 200
            headers = [("Content-Type", "text/event-stream")]

            def __init__(self, body=sse):
                self._buf = io.BytesIO(body)

            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

            def read1(self, n=-1):
                return self._buf.read(n)

            def read(self, n=-1):
                return self._buf.read(n)

        monkeypatch.setattr(preflight, "_open_http", lambda *a, _r=_Resp, **kw: _r())
        res = preflight._round_trip_http(LOCAL, KEY, OPUS, f"preflight-r156-{name}", preflight.Deadline(5))
        assert res["http_status"] == 200, (name, res)
        assert res["ok"] is want_ok, (name, res)


def test_r156_early_hints_plus_401_status_line_crossing_header_budget_preserves_http_status():
    """PR #2280 R156 Astra P2 #2: 103 Early Hints 接近响应头字节上限后，完整 401 状态行越界时必须保留 http_status=401 并报 http_error_body_protocol_error。"""
    import socket
    import threading

    early_status = b"HTTP/1.1 103 Early Hints\r\n"
    early_end = b"\r\n"
    final_status = b"HTTP/1.1 401 Unauthorized\r\n"
    # Fill 103 Early Hints headers so total_hdr_bytes stays <= MAX_HTTP_HEADER_BYTES before
    # the final 401 status line, and crosses MAX_HTTP_HEADER_BYTES on the 401 status line itself.
    target_before_401 = preflight.MAX_HTTP_HEADER_BYTES - 5
    hdr_prefix = b"Link: "
    hdr_suffix = b"\r\n"
    chunk_budget = target_before_401 - len(early_status) - len(early_end)
    hdr_lines: list[bytes] = []
    remaining = chunk_budget
    while remaining > 0:
        line_len = min(remaining, 4096)
        if remaining - line_len > 0 and remaining - line_len < len(hdr_prefix) + len(hdr_suffix) + 1:
            line_len = remaining - (len(hdr_prefix) + len(hdr_suffix) + 1)
        val_len = line_len - len(hdr_prefix) - len(hdr_suffix)
        assert val_len > 0
        hdr_lines.append(hdr_prefix + (b"x" * val_len) + hdr_suffix)
        remaining -= line_len
    wire = early_status + b"".join(hdr_lines) + early_end + final_status + b"Content-Length: 0\r\n\r\n"
    assert len(early_status + b"".join(hdr_lines) + early_end) == target_before_401
    assert target_before_401 + len(final_status) > preflight.MAX_HTTP_HEADER_BYTES

    srv = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    srv.bind(("127.0.0.1", 0))  # DevSkim: ignore DS162092 本地103+401头预算回归
    srv.listen(1)
    port = srv.getsockname()[1]

    def _serve():
        try:
            conn, _ = srv.accept()
            with conn:
                conn.settimeout(2)
                try:
                    conn.recv(4096)
                except OSError:
                    pass
                try:
                    conn.sendall(wire)
                except OSError:
                    pass
        finally:
            srv.close()

    th = threading.Thread(target=_serve, daemon=True)
    th.start()
    res = preflight._round_trip_http(f"http://127.0.0.1:{port}", KEY, OPUS, "preflight-r156-103-401", preflight.Deadline(5))  # DevSkim: ignore DS162092 本地103+401头预算回归
    th.join(timeout=2)
    assert res["ok"] is False, res
    assert res["http_status"] == 401, res
    assert res["error"]["class"] == "http_error_body_protocol_error", res
    assert res["error"]["exception"] == "LineTooLong", res


def test_r162_unkeyed_pending_item_withdrawn_in_in_progress_snapshot_rejected(monkeypatch):
    """PR #2280 R162–R165：匿名 output_item.added 与匿名非音频子事件必须立即 fail-closed 拒绝；带键声明项在显式 response.incomplete.output 中必须保留，同时保持省略 output 兼容，且双层 done/失败状态校验一致。"""
    import io

    class _Resp:
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __init__(self, body: bytes):
            self._buf = io.BytesIO(body)

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            return self._buf.read(n)

    cases = [
        (
            "anonymous_output_item_added_message_rejected",
            (
                b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_u1","status":"in_progress"}}\n\n'
                b'event: response.output_item.added\ndata: {"type":"response.output_item.added","item":{"type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_u1","status":"incomplete","incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
            ),
            False,
        ),
        (
            "anonymous_output_item_added_with_call_id_rejected",
            (
                b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_u2","status":"in_progress"}}\n\n'
                b'event: response.output_item.added\ndata: {"type":"response.output_item.added","item":{"type":"function_call","call_id":"call_anon","name":"sh","status":"in_progress","arguments":""}}\n\n'
                b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"id":"r_u2","status":"in_progress","output":[{"id":"fc_1","type":"function_call","call_id":"call_anon","name":"sh","status":"in_progress","arguments":""}]}}\n\n'
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_u2","status":"incomplete","incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
            ),
            False,
        ),
        (
            "anonymous_output_text_done_rejected",
            (
                b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_u3","status":"in_progress"}}\n\n'
                b'event: response.output_text.done\ndata: {"type":"response.output_text.done","text":"finalized text"}\n\n'
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_u3","status":"incomplete","output":[{"id":"m_u3","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_text","text":"finalized text"}]}],"incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
            ),
            False,
        ),
        (
            "anonymous_mcp_call_failed_rejected",
            (
                b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_u4","status":"in_progress"}}\n\n'
                b'event: response.mcp_call.failed\ndata: {"type":"response.mcp_call.failed"}\n\n'
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_u4","status":"incomplete","output":[{"id":"mcp_1","type":"mcp_call","name":"tool","server_label":"srv","arguments":"{}","status":"completed"}],"incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
            ),
            False,
        ),
        (
            "anonymous_mcp_call_arguments_done_rejected",
            (
                b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_u5","status":"in_progress"}}\n\n'
                b'event: response.mcp_call_arguments.done\ndata: {"type":"response.mcp_call_arguments.done","name":"tool_a","arguments":"{}"}\n\n'
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_u5","status":"incomplete","output":[{"id":"mcp_2","type":"mcp_call","name":"tool_b","server_label":"srv","arguments":"{}","status":"incomplete"}],"incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
            ),
            False,
        ),
        (
            "keyed_added_omitted_by_explicit_empty_incomplete_output_rejected",
            (
                b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_k1","status":"in_progress"}}\n\n'
                b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"m_k1","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_k1","status":"incomplete","output":[],"incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
            ),
            False,
        ),
        (
            "keyed_added_with_omitted_incomplete_output_allowed",
            (
                b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_k2","status":"in_progress"}}\n\n'
                b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"m_k2","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_k2","status":"incomplete","incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
            ),
            True,
        ),
        (
            "keyed_added_preserved_in_explicit_incomplete_output_allowed",
            (
                b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_k3","status":"in_progress"}}\n\n'
                b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"m_k3","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_k3","status":"incomplete","output":[{"id":"m_k3","type":"message","role":"assistant","status":"incomplete","content":[]}],"incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
            ),
            True,
        ),
        (
            "keyed_output_text_done_and_content_part_done_same_slot_allowed",
            (
                b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_k4","status":"in_progress"}}\n\n'
                b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"m_k4","type":"message","role":"assistant","status":"in_progress","content":[]}}\n\n'
                b'event: response.output_text.done\ndata: {"type":"response.output_text.done","item_id":"m_k4","output_index":0,"content_index":0,"text":"ok"}\n\n'
                b'event: response.content_part.done\ndata: {"type":"response.content_part.done","item_id":"m_k4","output_index":0,"content_index":0,"part":{"type":"output_text","text":"ok"}}\n\n'
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_k4","status":"incomplete","output":[{"id":"m_k4","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_text","text":"ok"}]}],"incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
            ),
            True,
        ),
        (
            "keyed_mcp_call_failed_flipped_to_completed_in_incomplete_rejected",
            (
                b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_k5","status":"in_progress"}}\n\n'
                b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"id":"mcp_k5","type":"mcp_call","name":"tool","server_label":"srv","status":"in_progress","arguments":""}}\n\n'
                b'event: response.mcp_call.failed\ndata: {"type":"response.mcp_call.failed","item_id":"mcp_k5","output_index":0}\n\n'
                b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_k5","status":"incomplete","output":[{"id":"mcp_k5","type":"mcp_call","name":"tool","server_label":"srv","status":"completed","arguments":"{}"}],"incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
            ),
            False,
        ),
    ]
    for name, body, want_ok in cases:
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _b=body, **kw: _Resp(_b))
        res = preflight._round_trip_http("https://proxy.invalid", KEY, OPUS, f"preflight-r165-{name}", preflight.Deadline(5))
        assert res["ok"] is want_ok, (name, res)


def test_r166_invalid_annotation_structure_and_call_id_index_cap(monkeypatch):
    """PR #2280 R166 (Astra P2 #1 & #3)：非法注解（即使事件与快照一致）必须拒绝；call_id 查重 O(1) 且受上限约束，键迁移后仍阻止 call_id 复用。"""
    import io
    import time

    class _Resp:
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __init__(self, body: bytes):
            self._buf = io.BytesIO(body)

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            return self._buf.read(n)

    model_name = OPUS
    # 1. Identical-but-invalid annotations in both annotation.added and response.completed must reject.
    for tag, bad_ann in (
        ("missing_type", '{"url":"https://example.com"}'),
        ("url_citation_missing_url", '{"type":"url_citation"}'),
        ("url_citation_missing_all_meta", '{"type":"url_citation","url":"https://example.com"}'),
        ("url_citation_missing_end_index", '{"type":"url_citation","url":"https://example.com","title":"T","start_index":0}'),
        ("url_citation_missing_title", '{"type":"url_citation","url":"https://example.com","start_index":0,"end_index":2}'),
        ("url_citation_null_start_index", '{"type":"url_citation","url":"https://example.com","title":"T","start_index":null,"end_index":2}'),
        ("url_citation_inverted_span", '{"type":"url_citation","url":"https://example.com","title":"T","start_index":5,"end_index":2}'),
        ("file_citation_missing_file_id", '{"type":"file_citation"}'),
        ("file_citation_missing_filename", '{"type":"file_citation","file_id":"f1","index":0}'),
        ("file_citation_missing_index", '{"type":"file_citation","file_id":"f1","filename":"a.txt"}'),
        ("container_file_citation_missing_container_id", '{"type":"container_file_citation","file_id":"f1","filename":"a.txt","start_index":0,"end_index":1}'),
        ("container_file_citation_missing_end_index", '{"type":"container_file_citation","container_id":"c1","file_id":"f1","filename":"a.txt","start_index":0}'),
        ("file_path_missing_index", '{"type":"file_path","file_id":"f1"}'),
        ("url_citation_spaces_not_url", '{"type":"url_citation","url":"not a url with spaces","title":"T","start_index":0,"end_index":2}'),
        ("url_citation_js_scheme", '{"type":"url_citation","url":"javascript:alert(1)","title":"T","start_index":0,"end_index":2}'),
        ("url_citation_empty_host", '{"type":"url_citation","url":"https://","title":"T","start_index":0,"end_index":2}'),
        ("url_citation_bad_pct_zz", '{"type":"url_citation","url":"https://example.com/%ZZ","title":"T","start_index":0,"end_index":2}'),
        ("url_citation_bad_pct_trailing", '{"type":"url_citation","url":"https://example.com/a%","title":"T","start_index":0,"end_index":2}'),
        ("url_citation_bad_pct_query", '{"type":"url_citation","url":"https://example.com/?q=%2","title":"T","start_index":0,"end_index":2}'),
        ("url_citation_bad_port_plus", '{"type":"url_citation","url":"https://example.com:+80/doc","title":"T","start_index":0,"end_index":2}'),
        ("url_citation_bad_ipv6_unclosed", '{"type":"url_citation","url":"https://[::1/doc","title":"T","start_index":0,"end_index":2}'),
        ("url_citation_bad_host_angle", '{"type":"url_citation","url":"https://exa<mple.com/doc","title":"T","start_index":0,"end_index":2}'),
        ("url_citation_bad_host_pct", '{"type":"url_citation","url":"https://%65xample.com/doc","title":"T","start_index":0,"end_index":2}'),
    ):
        body = (
            f'event: response.created\ndata: {{"type":"response.created","response":{{"id":"r_ba_{tag}","status":"in_progress"}}}}\n\n'
            f'event: response.output_text.annotation.added\ndata: {{"type":"response.output_text.annotation.added","item_id":"m1","output_index":0,"content_index":0,"annotation_index":0,"annotation":{bad_ann}}}\n\n'
            f'event: response.completed\ndata: {{"type":"response.completed","response":{{"id":"r_ba_{tag}","status":"completed","output":[{{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{{"type":"output_text","text":"ok","annotations":[{bad_ann}]}}]}}]}}}}\n\n'
        ).encode()
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _b=body, **kw: _Resp(_b))
        res = preflight._round_trip_http("https://proxy.invalid", KEY, model_name, f"preflight-r166-{tag}", preflight.Deadline(5))
        assert res["ok"] is False, (tag, res)

    for tag, good_ann in (
        ("url_citation_pct_ok", '{"type":"url_citation","url":"https://example.com/a%20b?x=%2F#ok","title":"Example","start_index":0,"end_index":2}'),
        ("url_citation_ipv6_ok", '{"type":"url_citation","url":"https://[2001:db8::1]:443/doc","title":"IPv6","start_index":0,"end_index":2}'),
    ):
        body = (
            f'event: response.created\ndata: {{"type":"response.created","response":{{"id":"r_ga_{tag}","status":"in_progress"}}}}\n\n'
            f'event: response.output_text.annotation.added\ndata: {{"type":"response.output_text.annotation.added","item_id":"m1","output_index":0,"content_index":0,"annotation_index":0,"annotation":{good_ann}}}\n\n'
            f'event: response.completed\ndata: {{"type":"response.completed","response":{{"id":"r_ga_{tag}","status":"completed","output":[{{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{{"type":"output_text","text":"ok","annotations":[{good_ann}]}}]}}]}}}}\n\n'
        ).encode()
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _b=body, **kw: _Resp(_b))
        res = preflight._round_trip_http("https://proxy.invalid", KEY, model_name, f"preflight-r167-{tag}", preflight.Deadline(5))
        assert res["ok"] is True, (tag, res)

    # 1b. Astra P2 #1 & #2 (R168): image_generation_call.partial_image required fields & web_search_call URL parity.
    for tag, pi_ev, want_ok in (
        ("pi_missing_fields", '{"type":"response.image_generation_call.partial_image","sequence_number":1,"item_id":"ig1","output_index":0}', False),
        ("pi_bad_b64", '{"type":"response.image_generation_call.partial_image","sequence_number":1,"item_id":"ig1","output_index":0,"partial_image_b64":"not-b64!","partial_image_index":0}', False),
        ("pi_neg_idx", '{"type":"response.image_generation_call.partial_image","sequence_number":1,"item_id":"ig1","output_index":0,"partial_image_b64":"AAAA","partial_image_index":-1}', False),
        ("pi_ok", '{"type":"response.image_generation_call.partial_image","sequence_number":1,"item_id":"ig1","output_index":0,"partial_image_b64":"AAAA","partial_image_index":0}', True),
    ):
        body = (
            f'event: response.created\ndata: {{"type":"response.created","sequence_number":0,"response":{{"id":"r_pi_{tag}","status":"in_progress"}}}}\n\n'
            f'event: response.image_generation_call.partial_image\ndata: {pi_ev}\n\n'
            f'event: response.completed\ndata: {{"type":"response.completed","sequence_number":2,"response":{{"id":"r_pi_{tag}","status":"completed","output":[{{"id":"ig1","type":"image_generation_call","status":"completed","result":"AAAA"}},{{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{{"type":"output_text","text":"ok"}}]}}]}}}}\n\n'
        ).encode()
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _b=body, **kw: _Resp(_b))
        res = preflight._round_trip_http("https://proxy.invalid", KEY, model_name, f"preflight-r168-{tag}", preflight.Deadline(5))
        assert res["ok"] is want_ok, (tag, res)

    for tag, ws_url, want_ok in (
        ("ws_bad_pct", "https://example.com/%ZZ", False),
        ("ws_bad_host_pct", "https://%65xample.com/doc", False),
        ("ws_ok", "https://example.com/a%20b", True),
        ("ws_utf8_over_8192_bytes", "https://example.com/" + "中" * 3000, False),
        ("ws_utf8_within_8192_bytes", "https://example.com/" + "中" * 2700, True),
    ):
        body = (
            f'event: response.created\ndata: {{"type":"response.created","sequence_number":0,"response":{{"id":"r_ws_{tag}","status":"in_progress"}}}}\n\n'
            f'event: response.completed\ndata: {{"type":"response.completed","sequence_number":1,"response":{{"id":"r_ws_{tag}","status":"completed","output":[{{"id":"ws1","type":"web_search_call","status":"completed","action":{{"type":"open_page","url":"{ws_url}"}}}},{{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{{"type":"output_text","text":"ok"}}]}}]}}}}\n\n'
        ).encode()
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _b=body, **kw: _Resp(_b))
        res = preflight._round_trip_http("https://proxy.invalid", KEY, model_name, f"preflight-r168-{tag}", preflight.Deadline(5))
        assert res["ok"] is want_ok, (tag, res)

    for tag, cite_url, want_ok in (
        ("cite_utf8_over_8192_bytes", "https://example.com/" + "中" * 3000, False),
        ("cite_utf8_within_8192_bytes", "https://example.com/" + "中" * 2700, True),
    ):
        ann = json.dumps({"type": "url_citation", "url": cite_url, "title": "T", "start_index": 0, "end_index": 2}, ensure_ascii=False)
        body = (
            f'event: response.created\ndata: {{"type":"response.created","sequence_number":0,"response":{{"id":"r_cu_{tag}","status":"in_progress"}}}}\n\n'
            f'event: response.output_text.annotation.added\ndata: {{"type":"response.output_text.annotation.added","sequence_number":1,"item_id":"m1","output_index":0,"content_index":0,"annotation_index":0,"annotation":{ann}}}\n\n'
            f'event: response.completed\ndata: {{"type":"response.completed","sequence_number":2,"response":{{"id":"r_cu_{tag}","status":"completed","output":[{{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{{"type":"output_text","text":"ok","annotations":[{ann}]}}]}}]}}}}\n\n'
        ).encode()
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _b=body, **kw: _Resp(_b))
        res = preflight._round_trip_http("https://proxy.invalid", KEY, model_name, f"preflight-r169-{tag}", preflight.Deadline(5))
        assert res["ok"] is want_ok, (tag, res)

    # 2. Index-to-ID migration preserves O(1) call_id uniqueness.
    mig_dup = (
        b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_mig","status":"in_progress"}}\n\n'
        b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":0,"item":{"type":"function_call","call_id":"call_mig","name":"sh","status":"in_progress","arguments":""}}\n\n'
        b'event: response.in_progress\ndata: {"type":"response.in_progress","response":{"id":"r_mig","status":"in_progress","output":[{"id":"fc_mig","type":"function_call","call_id":"call_mig","name":"sh","status":"in_progress","arguments":""}]}}\n\n'
        b'event: response.output_item.added\ndata: {"type":"response.output_item.added","output_index":1,"item":{"id":"fc_mig2","type":"function_call","call_id":"call_mig","name":"sh","status":"in_progress","arguments":""}}\n\n'
        b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_mig","status":"incomplete","incomplete_details":{"reason":"max_output_tokens"}}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _b=mig_dup, **kw: _Resp(_b))
    res_mig = preflight._round_trip_http("https://proxy.invalid", KEY, model_name, "preflight-r166-mig", preflight.Deadline(5))
    assert res_mig["ok"] is False, res_mig

    # 3. >512 distinct tool calls hit tracked output item cap cleanly and fast (O(n), not O(n^2)).
    parts = [b'event: response.created\ndata: {"type":"response.created","response":{"id":"r_cap","status":"in_progress"}}\n\n']
    for i in range(520):
        parts.append(
            f'event: response.output_item.added\ndata: {{"type":"response.output_item.added","output_index":{i},"item":{{"id":"fc_{i}","type":"function_call","call_id":"cid_{i}","name":"sh","status":"in_progress","arguments":""}}}}\n\n'.encode()
        )
    parts.append(b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"r_cap","status":"incomplete","incomplete_details":{"reason":"max_output_tokens"}}}\n\n')
    big_body = b"".join(parts)
    monkeypatch.setattr(preflight, "_open_http", lambda *a, _b=big_body, **kw: _Resp(_b))
    t0 = time.monotonic()
    res_cap = preflight._round_trip_http("https://proxy.invalid", KEY, model_name, "preflight-r166-cap", preflight.Deadline(5))
    assert res_cap["ok"] is False, res_cap
    assert time.monotonic() - t0 < 2.0

    # 4. Sol P2 #3 (R166) & Astra P2 #3 (R167): reject ASCII CTLs and DEL in BOTH raw --proxy-url
    # (before urllib.request.Request strips leading \t/\r/\n) and _open_http request target before dialing.
    monkeypatch.undo()
    dialed = []
    monkeypatch.setattr(
        preflight.socket,
        "create_connection",
        lambda *a, **kw: (dialed.append(a), (_ for _ in ()).throw(AssertionError("must not dial")))[1],
    )
    for bad_proxy_url in (
        "\thttps://proxy.invalid",
        " https://proxy.invalid",
        "\nhttps://proxy.invalid",
        "https://proxy.invalid\t",
        "https://proxy.invalid/\x0bpath",
    ):
        res_bad_url = preflight._round_trip_http(bad_proxy_url, KEY, model_name, "preflight-r167-bad-url", preflight.Deadline(5))
        assert res_bad_url["ok"] is False, (bad_proxy_url, res_bad_url)
    for bad_url in (
        "https://proxy.invalid/v1/\x0bresponses",
        "https://proxy.invalid/v1/\x7fresponses",
        "https://proxy.invalid/v1/responses?a=\x1fb",
    ):
        req = preflight.urllib.request.Request(bad_url, data=b"{}", headers={"Authorization": "Bearer k"}, method="POST")
        with pytest.raises(preflight.urllib.error.URLError):
            preflight._open_http(req, timeout=1.0)
    assert dialed == []

    # 5. Astra P2 #3 (PR #2280 R171): declared oversized Content-Length or chunk size MUST fail
    # fast as http_error_body_too_large before blocking on fp.read() when the body stalls.
    monkeypatch.undo()
    import socket as _sock

    for case_name, hdr_wire in (
        (
            "stalled_oversized_cl",
            b"HTTP/1.1 500 Internal Server Error\r\nContent-Length: 999999\r\nConnection: close\r\n\r\n",
        ),
        (
            "stalled_oversized_chunk",
            b"HTTP/1.1 500 Internal Server Error\r\nTransfer-Encoding: chunked\r\nConnection: close\r\n\r\n20000\r\n",
        ),
    ):
        srv = _sock.socket(_sock.AF_INET, _sock.SOCK_STREAM)
        srv.setsockopt(_sock.SOL_SOCKET, _sock.SO_REUSEADDR, 1)
        srv.bind(("127.0.0.1", 0))  # DevSkim: ignore DS162092 本地超限头快失败回归
        srv.listen(1)
        port = srv.getsockname()[1]
        release = threading.Event()

        def _serve_stall(s=srv, payload=hdr_wire, ev=release):
            try:
                conn, _ = s.accept()
                try:
                    conn.settimeout(2)
                    buf = b""
                    while b"\r\n\r\n" not in buf:
                        ch = conn.recv(4096)
                        if not ch:
                            break
                        buf += ch
                    conn.sendall(payload)
                    ev.wait(timeout=4.0)
                except OSError:
                    pass
                finally:
                    conn.close()
            finally:
                s.close()

        th = threading.Thread(target=_serve_stall, daemon=True)
        th.start()
        t_start = time.monotonic()
        try:
            res_big = preflight._round_trip_http(
                "http" + f"://127.0.0.1:{port}",  # DevSkim: ignore DS162092 本地超限头快失败回归
                KEY,
                model_name,
                f"preflight-r172-{case_name}",
                preflight.Deadline(5.0),
            )
        finally:
            release.set()
            th.join(timeout=3)
        elapsed = time.monotonic() - t_start
        assert res_big["ok"] is False and res_big["http_status"] == 500, (case_name, res_big)
        assert res_big["error"]["class"] == "http_error_body_too_large", (case_name, res_big)
        assert elapsed < 2.0, (case_name, elapsed)


def test_round_trip_http_rejects_telemetry_frames_with_transcript_partial_image_or_annotation(monkeypatch):
    """Astra P2 #2 (PR #2280 R173): telemetry events must reject transcript, partial_image_b64,
    partial_image_index, annotation, annotation_index, and summary_index fields."""
    completed = (
        b'data: {"type":"response.completed","response":{"id":"resp_r173","status":"completed",'
        b'"model":"gpt-6.2-sol","output":[{"id":"msg_1","type":"message","role":"assistant",'
        b'"status":"completed","content":[{"type":"output_text","text":"OK"}]}]}}\n\n'
    )
    for ev_type, extra in (
        ("keepalive", '"transcript":"hidden"'),
        ("response.metadata", '"partial_image_b64":"AQID"'),
        ("codex.response.metadata", '"partial_image_index":0'),
        ("keepalive", '"Partial_Image_B64":"AQID"'),
        ("response.metadata", '"PARTIAL_IMAGE_INDEX":0'),
        ("codex.rate_limits", '"annotation":{"type":"url_citation"}'),
        ("keepalive", '"annotation_index":0'),
        ("response.metadata", '"summary_index":0'),
    ):
        payload = f'data: {{"type":"{ev_type}",{extra}}}\n\n'.encode("utf-8") + completed

        class _FakeResp:
            status = 200
            headers = {"Content-Type": "text/event-stream"}

            def __init__(self, body=payload):
                self._body = body
                self._sent = False

            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

            def read(self, n=-1):
                if self._sent:
                    return b""
                self._sent = True
                return self._body

        monkeypatch.setattr(preflight, "_open_http", lambda *a, _r=_FakeResp, **kw: _r())
        res = preflight._round_trip_http(
            "https://proxy.invalid",
            KEY,
            "gpt-6.2-sol",
            f"preflight-r173-{ev_type}",
            preflight.Deadline(5.0),
        )
        assert res["ok"] is False, (ev_type, extra, res)

    # Astra P2 #2 (PR #2280 R174): output_item status="queued" must be rejected identically to Go
    # (queued is response-level only, not a valid output item status).
    queued_item_payload = (
        b'event: response.output_item.added\n'
        b'data: {"type":"response.output_item.added","output_index":0,"item":{"id":"msg_q1","type":"message","role":"assistant","status":"queued","content":[]}}\n\n'
        + completed
    )

    class _QueuedItemResp:
        status = 200
        headers = {"Content-Type": "text/event-stream"}

        def __init__(self):
            self._sent = False

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            if self._sent:
                return b""
            self._sent = True
            return queued_item_payload

    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _QueuedItemResp())
    res_q = preflight._round_trip_http(
        "https://proxy.invalid",
        KEY,
        "gpt-6.2-sol",
        "preflight-r174-queued-item",
        preflight.Deadline(5.0),
    )
    assert res_q["ok"] is False, res_q


def test_round_trip_http_validates_explicit_model_field_type(monkeypatch):
    """Astra P2 #1 (PR #2280 R175): explicit response.model / event.model must be a non-empty
    trimmed string (rejecting arrays, numbers, null, empty, or intra-frame mismatch) without
    requiring equality with the requested alias."""
    class _OneShotResp:
        status = 200
        headers = {"Content-Type": "text/event-stream"}

        def __init__(self, body: bytes):
            self._body = body
            self._sent = False

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            if self._sent:
                return b""
            self._sent = True
            return self._body

    for bad_case, payload in (
        ("resp_model_list", b'data: {"type":"response.completed","response":{"id":"r1","status":"completed","model":["gpt-6.2-sol"]}}\n\n'),
        ("resp_model_int", b'data: {"type":"response.completed","response":{"id":"r1","status":"completed","model":123}}\n\n'),
        ("resp_model_null", b'data: {"type":"response.completed","response":{"id":"r1","status":"completed","model":null}}\n\n'),
        ("resp_model_empty", b'data: {"type":"response.completed","response":{"id":"r1","status":"completed","model":""}}\n\n'),
        ("resp_model_ws", b'data: {"type":"response.completed","response":{"id":"r1","status":"completed","model":" gpt-6.2-sol "}}\n\n'),
        ("ev_model_list", b'data: {"type":"response.completed","model":["gpt-6.2-sol"],"response":{"id":"r1","status":"completed"}}\n\n'),
        ("ev_resp_model_conflict", b'data: {"type":"response.completed","model":"m-a","response":{"id":"r1","status":"completed","model":"m-b"}}\n\n'),
    ):
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=payload, **kw: _OneShotResp(_p))
        res = preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", f"preflight-r176-{bad_case}", preflight.Deadline(5.0))
        assert res["ok"] is False, (bad_case, res)

    alias_ok = b'data: {"type":"response.completed","response":{"id":"r1","status":"completed","model":"upstream-versioned-alias"}}\n\n'
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _OneShotResp(alias_ok))
    res_ok = preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-r176-alias-ok", preflight.Deadline(5.0))
    assert res_ok["ok"] is True, res_ok

    # Astra P2 #1 (PR #2280 R176): conflicting response.model across lifecycle frames of the same response must fail.
    cross_conflict = (
        b'data: {"type":"response.created","response":{"id":"r1","status":"in_progress","model":"model-a"}}\n\n'
        b'data: {"type":"response.completed","response":{"id":"r1","status":"completed","model":"model-b"}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _OneShotResp(cross_conflict))
    res_cf = preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-r177-model-conflict", preflight.Deadline(5.0))
    assert res_cf["ok"] is False, res_cf

    cross_ok = (
        b'data: {"type":"response.created","response":{"id":"r1","status":"in_progress","model":"upstream-alias-v1"}}\n\n'
        b'data: {"type":"response.completed","response":{"id":"r1","status":"completed","model":"upstream-alias-v1"}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _OneShotResp(cross_ok))
    res_cok = preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-r177-model-ok", preflight.Deadline(5.0))
    assert res_cok["ok"] is True, res_cok

    # Astra P2 #2 (PR #2280 R176): response.incomplete.output may omit unfinished unkeyed audio,
    # but MUST reject explicit output_audio at the same content_index whose bytes/transcript contradict open deltas.
    inc_omit = (
        b'data: {"type":"response.audio.delta","content_index":0,"delta":"AQID"}\n\n'
        b'data: {"type":"response.incomplete","response":{"id":"r_aud1","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _OneShotResp(inc_omit))
    assert preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-r177-aud-omit", preflight.Deadline(5.0))["ok"] is True

    inc_prefix_ok = (
        b'data: {"type":"response.audio.delta","content_index":0,"delta":"AQID"}\n\n'
        b'data: {"type":"response.incomplete","response":{"id":"r_aud2","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","data":"AQIDBA=="}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _OneShotResp(inc_prefix_ok))
    assert preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-r177-aud-ok", preflight.Deadline(5.0))["ok"] is True

    inc_conflict = (
        b'data: {"type":"response.audio.delta","content_index":0,"delta":"AQID"}\n\n'
        b'data: {"type":"response.incomplete","response":{"id":"r_aud3","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","data":"//8="}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _OneShotResp(inc_conflict))
    assert preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-r177-aud-bad", preflight.Deadline(5.0))["ok"] is False

    inc_tr_ok = (
        b'data: {"type":"response.audio.transcript.delta","content_index":0,"delta":"hel"}\n\n'
        b'data: {"type":"response.incomplete","response":{"id":"r_aud4_ok","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","transcript":"hello"}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _OneShotResp(inc_tr_ok))
    assert preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-r179-tr-ok", preflight.Deadline(5.0))["ok"] is True

    inc_tr_conflict = (
        b'data: {"type":"response.audio.transcript.delta","content_index":0,"delta":"hel"}\n\n'
        b'data: {"type":"response.incomplete","response":{"id":"r_aud4","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","transcript":"bye"}]}]}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _OneShotResp(inc_tr_conflict))
    assert preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-r177-tr-bad", preflight.Deadline(5.0))["ok"] is False

    # Astra P2 #1 (PR #2280 R178): keyed (item_id / output_index) open audio/transcript deltas in
    # response.incomplete must check prefix while finalized (.done) channels and completed items keep exact match.
    for case_name, payload, want_ok in (
        (
            "keyed_id_open_audio_prefix_ok",
            b'data: {"type":"response.audio.delta","item_id":"m1","content_index":0,"delta":"AQID"}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_k1","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","data":"AQIDBA=="}]}]}}\n\n',
            True,
        ),
        (
            "keyed_idx_open_audio_prefix_ok",
            b'data: {"type":"response.audio.delta","output_index":0,"content_index":0,"delta":"AQID"}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_k2","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","data":"AQIDBA=="}]}]}}\n\n',
            True,
        ),
        (
            "keyed_id_open_audio_conflict_bad",
            b'data: {"type":"response.audio.delta","item_id":"m1","content_index":0,"delta":"AQID"}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_k3","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","data":"//8="}]}]}}\n\n',
            False,
        ),
        (
            "keyed_id_done_audio_extra_byte_bad",
            b'data: {"type":"response.audio.delta","item_id":"m1","content_index":0,"delta":"AQID"}\n\n'
            b'data: {"type":"response.audio.done","item_id":"m1","content_index":0}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_k4","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","data":"AQIDBA=="}]}]}}\n\n',
            False,
        ),
        (
            "keyed_id_completed_item_extra_byte_bad",
            b'data: {"type":"response.audio.delta","item_id":"m1","content_index":0,"delta":"AQID"}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_k5","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"AQIDBA=="}]}]}}\n\n',
            False,
        ),
        (
            "keyed_id_open_tr_prefix_ok",
            b'data: {"type":"response.audio.transcript.delta","item_id":"m1","content_index":0,"delta":"hel"}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_k6","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","transcript":"hello"}]}]}}\n\n',
            True,
        ),
        (
            "keyed_id_open_tr_conflict_bad",
            b'data: {"type":"response.audio.transcript.delta","item_id":"m1","content_index":0,"delta":"hel"}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_k7","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","transcript":"bye"}]}]}}\n\n',
            False,
        ),
        # Astra P2 #1 (PR #2280 R179): unkeyed audio deltas must enforce exact digest when candidate
        # parent output item is completed/finalized, allowing prefix growth only on unfinished items.
        (
            "unkeyed_completed_item_extra_byte_bad",
            b'data: {"type":"response.audio.delta","content_index":0,"delta":"AQID"}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_u1","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"AQIDBA=="}]}]}}\n\n',
            False,
        ),
        (
            "unkeyed_completed_item_exact_ok",
            b'data: {"type":"response.audio.delta","content_index":0,"delta":"AQID"}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_u2","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"AQID"}]}]}}\n\n',
            True,
        ),
        (
            "unkeyed_completed_item_tr_extra_bad",
            b'data: {"type":"response.audio.transcript.delta","content_index":0,"delta":"hel"}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_u3","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","transcript":"hello"}]}]}}\n\n',
            False,
        ),
        (
            "unkeyed_completed_and_incomplete_siblings_ok",
            b'data: {"type":"response.audio.delta","content_index":0,"delta":"AQID"}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_u4","status":"incomplete","output":['
            b'{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_audio","data":"AQIDBA=="}]},'
            b'{"id":"m2","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","data":"AQIDBA=="}]}'
            b']}}\n\n',
            True,
        ),
        # Astra P2 #1 & #2 (PR #2280 R180): unkeyed output_item.done matched position enforces exact
        # audio digest even when status is omitted; unfinished text deltas allow prefix growth while
        # finalized output_text.done retains exact comparison.
        (
            "unkeyed_done_omitted_status_extra_byte_bad",
            b'data: {"type":"response.audio.delta","content_index":0,"delta":"AQID"}\n\n'
            b'data: {"type":"response.output_item.done","item":{"type":"message","role":"assistant","content":[{"type":"output_audio","data":"AQIDBA=="}]}}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_u5","status":"incomplete","output":[{"type":"message","role":"assistant","content":[{"type":"output_audio","data":"AQIDBA=="}]}]}}\n\n',
            False,
        ),
        (
            "unkeyed_done_omitted_status_exact_ok",
            b'data: {"type":"response.audio.delta","content_index":0,"delta":"AQID"}\n\n'
            b'data: {"type":"response.output_item.done","item":{"type":"message","role":"assistant","content":[{"type":"output_audio","data":"AQID"}]}}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_u6","status":"incomplete","output":[{"type":"message","role":"assistant","content":[{"type":"output_audio","data":"AQID"}]}]}}\n\n',
            True,
        ),
        (
            "incomplete_in_progress_text_prefix_ok",
            b'data: {"type":"response.output_text.delta","item_id":"m1","content_index":0,"delta":"hel"}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_t1","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_text","text":"hello"}]}]}}\n\n',
            True,
        ),
        (
            "incomplete_status_incomplete_text_prefix_ok",
            b'data: {"type":"response.output_text.delta","item_id":"m1","content_index":0,"delta":"hel"}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_t2","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_text","text":"hello"}]}]}}\n\n',
            True,
        ),
        (
            "incomplete_done_text_extra_char_bad",
            b'data: {"type":"response.output_text.delta","item_id":"m1","content_index":0,"delta":"hel"}\n\n'
            b'data: {"type":"response.output_text.done","item_id":"m1","content_index":0,"text":"hel"}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_t3","status":"incomplete","output":[{"id":"m1","type":"message","role":"assistant","status":"in_progress","content":[{"type":"output_text","text":"hello"}]}]}}\n\n',
            False,
        ),
        # Sol P2 #1 (PR #2280 R181): unnamed empty/whitespace data: events (both closed and unclosed)
        # must fail closed while blank separator lines and SSE comments stay allowed.
        (
            "blank_sep_and_comment_ok",
            b'\n: keepalive\n\nid\nretry\ndata\n\n'
            b'data: {"type":"response.completed","response":{"id":"r_e0","status":"completed"}}\n\n'
            b'\n: tail\n\n',
            True,
        ),
        (
            "post_terminal_closed_empty_data_bad",
            b'data: {"type":"response.completed","response":{"id":"r_e2","status":"completed"}}\n\n'
            b'data:\n\n',
            False,
        ),
        (
            "post_terminal_closed_ws_data_bad",
            b'data: {"type":"response.completed","response":{"id":"r_e3","status":"completed"}}\n\n'
            b'data:   \n\n',
            False,
        ),
        (
            "post_terminal_unclosed_empty_data_bad",
            b'data: {"type":"response.completed","response":{"id":"r_e4","status":"completed"}}\n\n'
            b'data:\n',
            False,
        ),
        (
            "post_terminal_unclosed_ws_data_bad",
            b'data: {"type":"response.completed","response":{"id":"r_e5","status":"completed"}}\n\n'
            b'data:   \n',
            False,
        ),
        # Astra P1 (PR #2280 R182): assistant message content and content_part.* events MUST reject
        # request-only input_* and unknown part types even when mixed with a valid output_text part.
        (
            "mixed_output_text_and_input_text_bad",
            b'data: {"type":"response.completed","response":{"id":"r_p1","status":"completed","output":[{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"},{"type":"input_text","text":"spoof"}]}]}}\n\n',
            False,
        ),
        (
            "mixed_output_text_and_input_image_bad",
            b'data: {"type":"response.completed","response":{"id":"r_p2","status":"completed","output":[{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"},{"type":"input_image"}]}]}}\n\n',
            False,
        ),
        (
            "mixed_output_text_and_unknown_part_bad",
            b'data: {"type":"response.completed","response":{"id":"r_p3","status":"completed","output":[{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"},{"type":"unknown_part","text":"x"}]}]}}\n\n',
            False,
        ),
        (
            "content_part_added_input_text_bad",
            b'data: {"type":"response.content_part.added","item_id":"m1","content_index":0,"part":{"type":"input_text","text":"x"}}\n\n'
            b'data: {"type":"response.completed","response":{"id":"r_p4","status":"completed","output":[{"id":"m1","type":"message","role":"assistant","status":"completed","content":[{"type":"output_text","text":"ok"}]}]}}\n\n',
            False,
        ),
    ):
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=payload, **kw: _OneShotResp(_p))
        res_k = preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", f"preflight-r179-{case_name}", preflight.Deadline(5.0))
        assert res_k["ok"] is want_ok, (case_name, res_k)

    # Sol P2 #1 (PR #2280 R177): multi-candidate output_audio at same content_index — an omitting
    # sibling candidate must NOT mask a contradicting explicit candidate.
    inc_multi_bad = (
        b'data: {"type":"response.audio.delta","content_index":0,"delta":"AQID"}\n\n'
        b'data: {"type":"response.incomplete","response":{"id":"r_aud5","status":"incomplete","output":['
        b'{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio"}]},'
        b'{"id":"m2","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","data":"//8="}]}'
        b']}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _OneShotResp(inc_multi_bad))
    assert preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-r178-aud-mbad", preflight.Deadline(5.0))["ok"] is False

    inc_multi_ok = (
        b'data: {"type":"response.audio.delta","content_index":0,"delta":"AQID"}\n\n'
        b'data: {"type":"response.incomplete","response":{"id":"r_aud6","status":"incomplete","output":['
        b'{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio"}]},'
        b'{"id":"m2","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","data":"AQIDBA=="}]}'
        b']}}\n\n'
    )
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _OneShotResp(inc_multi_ok))
    assert preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-r178-aud-mok", preflight.Deadline(5.0))["ok"] is True

    # Astra P2 #1 (PR #2280 R177): response.object must equal "response" when explicitly present.
    obj_ok = b'data: {"type":"response.completed","response":{"id":"r_obj0","object":"response","status":"completed"}}\n\n'
    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _OneShotResp(obj_ok))
    assert preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", "preflight-r178-obj-ok", preflight.Deadline(5.0))["ok"] is True
    for bad_obj_name, bad_obj_payload in (
        ("chat_completion", b'data: {"type":"response.completed","response":{"id":"r_obj1","object":"chat.completion","status":"completed"}}\n\n'),
        ("empty", b'data: {"type":"response.completed","response":{"id":"r_obj2","object":"","status":"completed"}}\n\n'),
        ("null", b'data: {"type":"response.completed","response":{"id":"r_obj3","object":null,"status":"completed"}}\n\n'),
        ("case_spoof", b'data: {"type":"response.completed","response":{"id":"r_obj4","Object":"chat.completion","status":"completed"}}\n\n'),
    ):
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=bad_obj_payload, **kw: _OneShotResp(_p))
        res_obj = preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", f"preflight-r178-obj-{bad_obj_name}", preflight.Deadline(5.0))
        assert res_obj["ok"] is False, (bad_obj_name, res_obj)

    # Sol P2 #1 (PR #2280 R183): unkeyed audio with one done channel and one open channel in
    # response.incomplete must compute require_data/require_tr across all candidates (before
    # filtering to _done_cands) so an omitting candidate cannot mask a contradicting sibling.
    for mix_name, mix_payload, want_ok in (
        (
            "done_data_open_tr_masked_bad",
            b'data: {"type":"response.audio.delta","content_index":0,"delta":"AQID"}\n\n'
            b'data: {"type":"response.audio.done","content_index":0}\n\n'
            b'data: {"type":"response.audio.transcript.delta","content_index":0,"delta":"hello"}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_m1","status":"incomplete","output":['
            b'{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","data":"AQID"}]},'
            b'{"id":"m2","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","data":"BAUG","transcript":"wrong"}]}'
            b']}}\n\n',
            False,
        ),
        (
            "done_tr_open_data_masked_bad",
            b'data: {"type":"response.audio.transcript.delta","content_index":0,"delta":"hello"}\n\n'
            b'data: {"type":"response.audio.transcript.done","content_index":0,"transcript":"hello"}\n\n'
            b'data: {"type":"response.audio.delta","content_index":0,"delta":"AQID"}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_m2","status":"incomplete","output":['
            b'{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","transcript":"hello"}]},'
            b'{"id":"m2","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","data":"BAUG","transcript":"wrong"}]}'
            b']}}\n\n',
            False,
        ),
        (
            "done_data_open_tr_explicit_prefix_ok",
            b'data: {"type":"response.audio.delta","content_index":0,"delta":"AQID"}\n\n'
            b'data: {"type":"response.audio.done","content_index":0}\n\n'
            b'data: {"type":"response.audio.transcript.delta","content_index":0,"delta":"hello"}\n\n'
            b'data: {"type":"response.incomplete","response":{"id":"r_m3","status":"incomplete","output":['
            b'{"id":"m1","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","data":"AQID","transcript":"hello world"}]},'
            b'{"id":"m2","type":"message","role":"assistant","status":"incomplete","content":[{"type":"output_audio","data":"BAUG","transcript":"wrong"}]}'
            b']}}\n\n',
            True,
        ),
    ):
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=mix_payload, **kw: _OneShotResp(_p))
        res_mix = preflight._round_trip_http("https://proxy.invalid", KEY, "gpt-6.2-sol", f"preflight-r184-{mix_name}", preflight.Deadline(5.0))
        assert res_mix["ok"] is want_ok, (mix_name, res_mix)
