"""#1742 CLIProxy Go 生产者收据与 Python `_review_preflight_log` / `review_preflight` 跨语言契约回归。"""
import hashlib
import io
import json
import os
import subprocess
import sys
import threading
import time
from pathlib import Path

import pytest

import _review_preflight_log as log_mod
import review_preflight as preflight

SOL = "gpt-6.2-sol"
ASTRA = "gpt-6.2-astra"
PREFLIGHT_SESSION = "preflight-12345678-1234-4234-8234-123456789abc"


def _write_private_receipt(root: Path, subdir: str, payload: dict) -> tuple[Path, str]:
    os.chmod(root, 0o700)
    directory = root / subdir
    directory.mkdir(exist_ok=True, mode=0o700)
    os.chmod(directory, 0o700)
    path = directory / "receipt.json"
    raw = json.dumps(payload).encode("utf-8")
    path.write_bytes(raw)
    os.chmod(path, 0o600)
    return path, hashlib.sha256(raw).hexdigest()


@pytest.mark.parametrize("model", [SOL, ASTRA])
def test_preflight_receipt_accepts_codex_model_scoped_routes_via_preflight_entrypoint(tmp_path: Path, model: str):
    """Astra P2 #2: 经由实际 review_preflight.route_from_host_receipt 入口读取带模型名 Codex 路由，不得映射为 other。"""
    now = time.time_ns()
    payload = {
        "schema": "cliproxy-preflight-v1",
        "session": PREFLIGHT_SESSION,
        "started_ns": now - 1_000_000,
        "finished_ns": now,
        "complete": True,
        "routes": [f"codex:{model}@chatgpt.com"],
    }
    _write_private_receipt(tmp_path, PREFLIGHT_SESSION, payload)
    expected = [(f"codex:{model}", "chatgpt.com")]
    assert log_mod.route_from_receipt(tmp_path, PREFLIGHT_SESSION, time.time() - 2, 0) == expected
    assert preflight.route_from_host_receipt(
        str(tmp_path), PREFLIGHT_SESSION, time.time() - 2, 1, preflight.Deadline(3)
    ) == expected


@pytest.mark.parametrize("model", [SOL, ASTRA])
def test_formal_review_receipt_and_preflight_receipt_cli_separation(tmp_path: Path, model: str):
    """Sol P2: 正式验收 --review-receipt 必须核验独立响应 ID、输出摘要与请求数；预检探针走 --review-preflight-receipt 且限定命名空间。"""
    formal_launch = "review-12345678-1234-4234-8234-123456789ab1"
    preflight_launch = "review-preflight-12345678-1234-4234-8234-123456789ab1"
    session = "019d0000-0000-7000-8000-000000000ab1"
    now = time.time_ns()
    rid1, rid2, out_sha = "1" * 64, "a" * 64, "b" * 64
    base = {
        "schema": "cliproxy-review-v1",
        "session": session,
        "started_ns": now - 2_000_000,
        "finished_ns": now - 1_000_000,
        "sealed_at_ns": now,
        "complete": True,
        "sealed": True,
        "tainted": False,
        "requests": 2,
        "routes": [f"codex:{model}@chatgpt.com"],
        "response_id_sha256s": [rid1, rid2],
        "last_response_id_sha256": rid2,
        "last_output_sha256": out_sha,
    }
    _, formal_sha = _write_private_receipt(tmp_path, formal_launch, {**base, "launch": formal_launch})
    _, preflight_sha = _write_private_receipt(
        tmp_path, preflight_launch, {**base, "launch": preflight_launch, "last_output_sha256": ""}
    )
    known = json.dumps([[f"codex:{model}", "chatgpt.com"]])
    script = str(Path(log_mod.__file__).resolve())

    # 1. Formal --review-receipt succeeds with full 11 args (receipt_sha + rid + out_sha + min_requests).
    got = log_mod.review_from_receipt(
        tmp_path, formal_launch, session, time.time() - 5, 0,
        expected_receipt_sha256=formal_sha,
        expected_response_id_sha256=rid2, expected_output_sha256=out_sha, min_requests=2,
    )
    assert got == {
        "routes": [(f"codex:{model}", "chatgpt.com")],
        "requests": 2,
        "sealed": True,
        "response_id_sha256s": [rid1, rid2],
        "last_response_id_sha256": rid2,
        "last_output_sha256": out_sha,
    }
    proc = subprocess.run(
        [
            sys.executable, "-I", script,
            "--review-receipt", str(tmp_path), formal_launch, session,
            str(time.time() - 5), str(time.time() + 5), "10", known, formal_sha, rid2, out_sha, "2",
        ],
        capture_output=True, text=True, timeout=10, check=False,
    )
    assert proc.returncode == 0 and proc.stderr == ""
    assert json.loads(proc.stdout) == {
        "launch": formal_launch,
        "session": session,
        "complete_stable": True,
        "sealed": True,
        "routes": [f"codex:{model}@chatgpt.com"],
        "requests": 2,
        "response_id_sha256s": [rid1, rid2],
        "last_response_id_sha256": rid2,
        "last_output_sha256": out_sha,
    }

    # 2. Short 8-arg --review-receipt is rejected (rc=2); empty rid/out_sha or tool-only receipt fails closed.
    short_proc = subprocess.run(
        [
            sys.executable, "-I", script,
            "--review-receipt", str(tmp_path), formal_launch, session,
            str(time.time() - 5), str(time.time() + 5), "10", known, formal_sha,
        ],
        capture_output=True, text=True, timeout=10, check=False,
    )
    assert short_proc.returncode == 2
    assert log_mod.review_from_receipt(
        tmp_path, formal_launch, session, time.time() - 5, 0,
        expected_receipt_sha256=formal_sha,
    ) is None
    assert log_mod.review_from_receipt(
        tmp_path, preflight_launch, session, time.time() - 5, 0,
        expected_receipt_sha256=preflight_sha,
        expected_response_id_sha256=rid2, expected_output_sha256="", min_requests=1,
    ) is None

    # 3. Formal --review-receipt MUST reject review-preflight-<uuid4> even when text & all hashes match.
    _, preflight_with_text_sha = _write_private_receipt(
        tmp_path, preflight_launch, {**base, "launch": preflight_launch}
    )
    assert log_mod.review_from_receipt(
        tmp_path, preflight_launch, session, time.time() - 5, 0,
        expected_receipt_sha256=preflight_with_text_sha,
        expected_response_id_sha256=rid2, expected_output_sha256=out_sha, min_requests=2,
        require_content_match=True,
    ) is None
    formal_on_pf_proc = subprocess.run(
        [
            sys.executable, "-I", script,
            "--review-receipt", str(tmp_path), preflight_launch, session,
            str(time.time() - 5), str(time.time() + 5), "10", known, preflight_with_text_sha, rid2, out_sha, "2",
        ],
        capture_output=True, text=True, timeout=10, check=False,
    )
    assert formal_on_pf_proc.returncode == 0
    formal_on_pf_out = json.loads(formal_on_pf_proc.stdout)
    assert formal_on_pf_out["complete_stable"] is False and formal_on_pf_out["sealed"] is False

    # Restore tool-only preflight receipt and verify --review-preflight-receipt accepts review-preflight-<uuid4>
    # (returns preflight_sealed, NOT complete_stable) and refuses formal review-<uuid4> launches.
    _, preflight_sha = _write_private_receipt(
        tmp_path, preflight_launch, {**base, "launch": preflight_launch, "last_output_sha256": ""}
    )
    pf_proc = subprocess.run(
        [
            sys.executable, "-I", script,
            "--review-preflight-receipt", str(tmp_path), preflight_launch, session,
            str(time.time() - 5), str(time.time() + 5), "10", known, preflight_sha,
        ],
        capture_output=True, text=True, timeout=10, check=False,
    )
    assert pf_proc.returncode == 0 and pf_proc.stderr == ""
    pf_out = json.loads(pf_proc.stdout)
    assert "complete_stable" not in pf_out and pf_out["preflight_sealed"] is True and pf_out["routes"] == [f"codex:{model}@chatgpt.com"]

    pf_formal_proc = subprocess.run(
        [
            sys.executable, "-I", script,
            "--review-preflight-receipt", str(tmp_path), formal_launch, session,
            str(time.time() - 5), str(time.time() + 5), "10", known, formal_sha,
        ],
        capture_output=True, text=True, timeout=10, check=False,
    )
    assert pf_formal_proc.returncode == 0 and json.loads(pf_formal_proc.stdout)["preflight_sealed"] is False


def test_review_receipt_rejects_mismatched_hashes_min_requests_and_unconfirmed_seal(tmp_path: Path):
    """Sol P1 #1/#2 & Astra P1 #1/#3: 已封存收据若响应 ID/输出摘要/请求数不符，或缺少/不匹配封存确认摘要，立即拒绝。"""
    launch = "review-12345678-1234-4234-8234-123456789ab3"
    session = "019d0000-0000-7000-8000-000000000ab3"
    now = time.time_ns()
    rid1, rid2, out_sha = "1" * 64, "a" * 64, "b" * 64
    payload = {
        "schema": "cliproxy-review-v1",
        "launch": launch,
        "session": session,
        "started_ns": now - 2_000_000,
        "finished_ns": now - 1_000_000,
        "sealed_at_ns": now,
        "complete": True,
        "sealed": True,
        "tainted": False,
        "requests": 2,
        "routes": [f"codex:{SOL}@chatgpt.com"],
        "response_id_sha256s": [rid1, rid2],
        "last_response_id_sha256": rid2,
        "last_output_sha256": out_sha,
    }
    _, receipt_sha = _write_private_receipt(tmp_path, launch, payload)
    known = json.dumps([[f"codex:{SOL}", "chatgpt.com"]])

    # 1. Missing or mismatched expected_receipt_sha256 (e.g. disk visible after SealUnavailable) MUST fail closed.
    assert log_mod.review_from_receipt(
        tmp_path, launch, session, time.time() - 5, 0,
        expected_response_id_sha256=rid2, expected_output_sha256=out_sha, min_requests=2,
    ) is None
    assert log_mod.review_from_receipt(
        tmp_path, launch, session, time.time() - 5, 0,
        expected_receipt_sha256="0" * 64,
        expected_response_id_sha256=rid2, expected_output_sha256=out_sha, min_requests=2,
    ) is None

    # 2. Mismatched response_id, mismatched output_sha256, or insufficient requests MUST fail closed (even at wait=0).
    for exp_rid, exp_out, min_reqs in (
        ("c" * 64, out_sha, 2),
        (rid2, "d" * 64, 2),
        (rid2, out_sha, 3),
        ("", out_sha, 2),
        (rid2, "", 2),
    ):
        assert log_mod.review_from_receipt(
            tmp_path, launch, session, time.time() - 5, 0,
            expected_receipt_sha256=receipt_sha,
            expected_response_id_sha256=exp_rid,
            expected_output_sha256=exp_out,
            min_requests=min_reqs,
        ) is None
        started = time.monotonic()
        assert log_mod.review_from_receipt(
            tmp_path, launch, session, time.time() - 5, 1.0,
            expected_receipt_sha256=receipt_sha,
            expected_response_id_sha256=exp_rid,
            expected_output_sha256=exp_out,
            min_requests=min_reqs,
        ) is None
        assert time.monotonic() - started < 0.3
        proc = subprocess.run(
            [
                sys.executable, "-I", str(Path(log_mod.__file__).resolve()),
                "--review-receipt", str(tmp_path), launch, session,
                str(time.time() - 5), str(time.time() + 5), "10", known, receipt_sha,
                exp_rid, exp_out, str(min_reqs),
            ],
            capture_output=True, text=True, timeout=10, check=False,
        )
        assert proc.returncode == 0 and proc.stderr == ""
        out = json.loads(proc.stdout)
        assert out["complete_stable"] is False and out["sealed"] is False and out["routes"] == []


def test_review_receipt_reader_waits_on_initial_reservation_placeholder_and_rejects_bad_states(tmp_path: Path):
    """Sol P2 & Astra P2 #1: 正确等待 Go 初始预留占位（session=""/complete=false/requests=0）与未封存中间态，拒绝污染与坏权限。"""
    launch = "review-12345678-1234-4234-8234-123456789ab2"
    session = "019d0000-0000-7000-8000-000000000ab2"
    now = time.time_ns()
    rid, out_sha = "a" * 64, "b" * 64
    base = {
        "schema": "cliproxy-review-v1",
        "launch": launch,
        "session": session,
        "started_ns": now - 1_000_000,
        "finished_ns": now,
        "sealed_at_ns": now,
        "complete": True,
        "sealed": True,
        "tainted": False,
        "requests": 1,
        "routes": [f"codex:{SOL}@chatgpt.com"],
        "response_id_sha256s": [rid],
        "last_response_id_sha256": rid,
        "last_output_sha256": out_sha,
    }
    sealed_bytes = json.dumps(base).encode("utf-8")
    sealed_sha = hashlib.sha256(sealed_bytes).hexdigest()

    # 1. Go ReserveReview initial placeholder: session="", complete=False, sealed=False, requests=0, routes=["other"].
    placeholder = {
        "schema": "cliproxy-review-v1",
        "launch": launch,
        "session": "",
        "started_ns": now - 2_000_000,
        "finished_ns": now - 2_000_000,
        "sealed_at_ns": 0,
        "complete": False,
        "sealed": False,
        "tainted": False,
        "requests": 0,
        "routes": ["other"],
        "response_id_sha256s": [],
        "last_response_id_sha256": "",
        "last_output_sha256": "",
    }
    path, _ = _write_private_receipt(tmp_path, launch, placeholder)
    assert log_mod.review_from_receipt(
        tmp_path, launch, session, time.time() - 5, 0,
        expected_receipt_sha256=sealed_sha,
        expected_response_id_sha256=rid, expected_output_sha256=out_sha,
    ) is None

    def seal_later() -> None:
        pending = path.parent / "pending"
        pending.write_bytes(sealed_bytes)
        os.chmod(pending, 0o600)
        pending.replace(path)

    timer = threading.Timer(0.03, seal_later)
    timer.start()
    try:
        got = log_mod.review_from_receipt(
            tmp_path, launch, session, time.time() - 5, 0.5,
            expected_receipt_sha256=sealed_sha,
            expected_response_id_sha256=rid, expected_output_sha256=out_sha,
        )
        assert got is not None and got["sealed"] is True
    finally:
        timer.join()

    # 2. Unsealed progress state also waits cleanly until sealed.
    unsealed = {**base, "sealed": False, "sealed_at_ns": 0}
    _write_private_receipt(tmp_path, launch, unsealed)
    assert log_mod.review_from_receipt(
        tmp_path, launch, session, time.time() - 5, 0,
        expected_receipt_sha256=sealed_sha,
        expected_response_id_sha256=rid, expected_output_sha256=out_sha,
    ) is None

    timer2 = threading.Timer(0.03, seal_later)
    timer2.start()
    try:
        assert log_mod.review_from_receipt(
            tmp_path, launch, session, time.time() - 5, 0.5,
            expected_receipt_sha256=sealed_sha,
            expected_response_id_sha256=rid, expected_output_sha256=out_sha,
        ) is not None
    finally:
        timer2.join()

    for bad in (
        {"tainted": True},
        {"complete": False},
        {"sealed": False, "sealed_at_ns": 0},
        {"sealed_at_ns": now - 2_000_000},
        {"routes": ["claude@api.anthropic.com"]},
        {"routes": ["other"]},
        {"requests": 0},
        {"extra": True},
    ):
        _, bad_sha = _write_private_receipt(tmp_path, launch, {**base, **bad})
        assert log_mod.review_from_receipt(
            tmp_path, launch, session, time.time() - 5, 0,
            expected_receipt_sha256=bad_sha,
            expected_response_id_sha256=rid, expected_output_sha256=out_sha,
        ) is None

    # Permissive root/dir/file modes and symlinks MUST fail closed.
    path, receipt_sha = _write_private_receipt(tmp_path, launch, base)
    os.chmod(path, 0o644)
    assert log_mod.review_from_receipt(
        tmp_path, launch, session, time.time() - 5, 0,
        expected_receipt_sha256=receipt_sha, expected_response_id_sha256=rid, expected_output_sha256=out_sha,
    ) is None
    os.chmod(path, 0o600)
    os.chmod(path.parent, 0o755)
    assert log_mod.review_from_receipt(
        tmp_path, launch, session, time.time() - 5, 0,
        expected_receipt_sha256=receipt_sha, expected_response_id_sha256=rid, expected_output_sha256=out_sha,
    ) is None
    os.chmod(path.parent, 0o700)
    os.chmod(tmp_path, 0o755)
    assert log_mod.review_from_receipt(
        tmp_path, launch, session, time.time() - 5, 0,
        expected_receipt_sha256=receipt_sha, expected_response_id_sha256=rid, expected_output_sha256=out_sha,
    ) is None
    os.chmod(tmp_path, 0o700)

    target = tmp_path / "other.json"
    target.write_bytes(sealed_bytes)
    os.chmod(target, 0o600)
    path.unlink()
    path.symlink_to(target)
    assert log_mod.review_from_receipt(
        tmp_path, launch, session, time.time() - 5, 0,
        expected_receipt_sha256=receipt_sha, expected_response_id_sha256=rid, expected_output_sha256=out_sha,
    ) is None


def test_generated_go_codex_and_review_receipts_consumed_by_python():
    root_env = os.environ.get("CLIPROXY_OFFLINE_RECEIPTS")
    if not root_env:
        pytest.skip("需要 cliproxy/build.py 导出的离线生产者收据")
    root = Path(root_env)

    for name, session, model in (
        ("native-codex-sol", "preflight-12345678-1234-4234-8234-123456789abd", SOL),
        ("native-codex-astra", "preflight-12345678-1234-4234-8234-123456789abe", ASTRA),
    ):
        payload = json.loads((root / name / session / "receipt.json").read_text(encoding="utf-8"))
        since = payload["started_ns"] / 1e9
        expected = [(f"codex:{model}", "chatgpt.com")]
        assert log_mod.route_from_receipt(root / name, session, since, 0.5) == expected
        assert preflight.route_from_host_receipt(
            str(root / name), session, since, 1, preflight.Deadline(3)
        ) == expected

    for name, launch, session, model in (
        ("review-codex-sol", "review-12345678-1234-4234-8234-123456789aa1", "019d0000-0000-7000-8000-000000000aa1", SOL),
        ("review-codex-astra", "review-12345678-1234-4234-8234-123456789aa2", "019d0000-0000-7000-8000-000000000aa2", ASTRA),
    ):
        raw = (root / name / launch / "receipt.json").read_bytes()
        payload = json.loads(raw)
        seal_resp = json.loads((root / name / launch / "seal-response.json").read_text(encoding="utf-8"))
        assert seal_resp == {
            "status": "sealed",
            "launch": launch,
            "session": session,
            "receipt_sha256": hashlib.sha256(raw).hexdigest(),
        }
        # Derive expected response_id & output_text digests independently from client-observed SSE
        # (never circularly copying them from receipt.json).
        client_sse = (root / name / launch / "client-sse.txt").read_text(encoding="utf-8")
        completed_ev = None
        for line in client_sse.splitlines():
            if line.startswith("data: "):
                obj = json.loads(line[6:])
                if obj.get("type") == "response.completed":
                    completed_ev = obj
        assert completed_ev is not None
        client_resp = completed_ev["response"]
        client_resp_id_sha = hashlib.sha256(client_resp["id"].encode("utf-8")).hexdigest()
        commentary_items = [
            item
            for item in client_resp["output"]
            if item.get("type") == "message" and item.get("role") == "assistant" and item.get("phase") == "commentary"
        ]
        assert commentary_items, "fixture SSE must include a commentary message to verify final_answer isolation"
        all_out_parts = [
            part["text"]
            for item in client_resp["output"]
            if item.get("type") == "message" and item.get("role") == "assistant"
            for part in item.get("content", [])
            if part.get("type") == "output_text"
        ]
        output_items = client_resp["output"]
        assert output_items, "fixture SSE must include at least one output item"
        last_item = output_items[-1]
        is_final_last = (
            last_item.get("type") == "message"
            and last_item.get("role") == "assistant"
            and last_item.get("phase") in (None, "", "final_answer")
            and last_item.get("status") in (None, "", "completed")
        )
        assert is_final_last, f"fixture last item must be final assistant message: {last_item}"
        final_out_text = "".join(
            part["text"]
            for part in last_item.get("content", [])
            if part.get("type") == "output_text"
        )
        assert final_out_text.strip()
        client_out_sha = hashlib.sha256(final_out_text.encode("utf-8")).hexdigest()
        all_out_sha = hashlib.sha256("".join(all_out_parts).encode("utf-8")).hexdigest()
        assert client_out_sha != all_out_sha
        assert payload["sealed"] is True
        since = payload["started_ns"] / 1e9
        got = log_mod.review_from_receipt(
            root / name, launch, session, since, 0.5,
            expected_receipt_sha256=seal_resp["receipt_sha256"],
            expected_response_id_sha256=client_resp_id_sha,
            expected_output_sha256=client_out_sha,
            min_requests=2,
        )
        assert got is not None and got["routes"] == [(f"codex:{model}", "chatgpt.com")]
        assert got["requests"] == 2 and got["sealed"] is True
        assert len(got["response_id_sha256s"]) == 2 and got["response_id_sha256s"][-1] == client_resp_id_sha
        assert got["last_output_sha256"] == client_out_sha
        # Commentary concatenated with final_answer MUST NOT match the sealed final-answer digest.
        assert log_mod.review_from_receipt(
            root / name, launch, session, since, 0,
            expected_receipt_sha256=seal_resp["receipt_sha256"],
            expected_response_id_sha256=client_resp_id_sha,
            expected_output_sha256=all_out_sha,
            min_requests=2,
        ) is None
        assert log_mod.review_from_receipt(
            root / name, launch, session, since, 0,
            expected_receipt_sha256=seal_resp["receipt_sha256"],
            expected_response_id_sha256=hashlib.sha256(b"wrong-resp-id").hexdigest(),
            expected_output_sha256=client_out_sha,
            min_requests=2,
        ) is None
        assert log_mod.review_from_receipt(
            root / name, launch, "019d0000-0000-7000-8000-000000000fff", since, 0,
            expected_receipt_sha256=seal_resp["receipt_sha256"],
            expected_response_id_sha256=client_resp_id_sha,
            expected_output_sha256=client_out_sha,
            min_requests=2,
        ) is None
        # 缺省封存摘要或封存摘要不匹配均须失败闭合。
        assert log_mod.review_from_receipt(
            root / name, launch, session, since, 0,
            expected_receipt_sha256="",
            expected_response_id_sha256=client_resp_id_sha,
            expected_output_sha256=client_out_sha,
            min_requests=2,
        ) is None
        assert log_mod.review_from_receipt(
            root / name, launch, session, since, 0,
            expected_receipt_sha256=hashlib.sha256(b"wrong-receipt-digest").hexdigest(),
            expected_response_id_sha256=client_resp_id_sha,
            expected_output_sha256=client_out_sha,
            min_requests=2,
        ) is None

    tainted_launch = "review-12345678-1234-4234-8234-123456789aa3"
    tainted_session = "019d0000-0000-7000-8000-000000000aa3"
    tainted_raw = (root / "review-codex-tainted" / tainted_launch / "receipt.json").read_bytes()
    tainted_payload = json.loads(tainted_raw)
    assert tainted_payload["tainted"] is True and tainted_payload["complete"] is False and tainted_payload["sealed"] is False
    assert log_mod.review_from_receipt(
        root / "review-codex-tainted", tainted_launch, tainted_session, tainted_payload["started_ns"] / 1e9, 0,
        expected_receipt_sha256=hashlib.sha256(tainted_raw).hexdigest(),
        expected_response_id_sha256="a" * 64,
        expected_output_sha256="b" * 64,
    ) is None

    # Sol #2 (PR #2280 R126): when a trailing tool call follows a final_answer assistant message,
    # Go MUST clear last_output_sha256 (""), and hashing the earlier assistant message MUST NOT match.
    trail_dir = root / "review-codex-sol-trailing-tool"
    trail_launch = "review-12345678-1234-4234-8234-123456789aa8"
    trail_session = "019d0000-0000-7000-8000-000000000aa8"
    trail_raw = (trail_dir / trail_launch / "receipt.json").read_bytes()
    trail_payload = json.loads(trail_raw)
    trail_seal = json.loads((trail_dir / trail_launch / "seal-response.json").read_text(encoding="utf-8"))
    trail_sse = (trail_dir / trail_launch / "client-sse.txt").read_text(encoding="utf-8")
    trail_comp = next(
        json.loads(line[6:])
        for line in trail_sse.splitlines()
        if line.startswith("data: ") and json.loads(line[6:]).get("type") == "response.completed"
    )
    trail_out = trail_comp["response"]["output"]
    assert len(trail_out) >= 2 and trail_out[0]["type"] == "message" and trail_out[-1]["type"] == "function_call"
    earlier_text = "".join(p["text"] for p in trail_out[0]["content"] if p.get("type") == "output_text")
    earlier_sha = hashlib.sha256(earlier_text.encode("utf-8")).hexdigest()
    trail_rid_sha = hashlib.sha256(trail_comp["response"]["id"].encode("utf-8")).hexdigest()
    assert trail_payload["sealed"] is True
    assert trail_seal["receipt_sha256"] == hashlib.sha256(trail_raw).hexdigest()
    assert trail_payload["last_response_id_sha256"] == trail_rid_sha
    assert trail_payload["last_output_sha256"] == ""
    trail_since = trail_payload["started_ns"] / 1e9
    # A formal launch whose last output item is a trailing tool call clears last_output_sha256 ("")
    # and MUST NOT pass formal review acceptance under either empty output or the earlier assistant text.
    assert log_mod.review_from_receipt(
        trail_dir, trail_launch, trail_session, trail_since, 0,
        expected_receipt_sha256=trail_seal["receipt_sha256"],
        expected_response_id_sha256=trail_rid_sha,
        expected_output_sha256="",
        min_requests=1,
    ) is None
    assert log_mod.review_from_receipt(
        trail_dir, trail_launch, trail_session, trail_since, 0,
        expected_receipt_sha256=trail_seal["receipt_sha256"],
        expected_response_id_sha256=trail_rid_sha,
        expected_output_sha256=earlier_sha,
        min_requests=1,
    ) is None


def test_round_trip_http_accepts_multiline_sse_json_event(monkeypatch):
    """Go 严格 SSE 支持按空行拼接多行 JSON data，Python 往返探针必须保持同构。"""
    payload = (
        b"event: response.completed\n"
        b'data: {"type":"response.completed",\n'
        b'data: "response":{"status":"completed"}}\n'
        b"\n"
    )

    class _FakeResp:
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __init__(self):
            self._buf = io.BytesIO(payload)

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            return self._buf.read(n)

    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _FakeResp())
    result = preflight._round_trip_http("https://proxy.invalid", "k", SOL, "preflight-multiline", preflight.Deadline(5))
    assert result["ok"] is True
    assert result["terminal"] == "response.completed"
    assert result["status"] == "completed"


def test_round_trip_http_rejects_unclosed_multiline_sse_event(monkeypatch):
    payload = (
        b"event: response.completed\n"
        b'data: {"type":"response.completed",\n'
        b'data: "response":{"status":"completed"}}\n'
    )

    class _FakeResp:
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __init__(self):
            self._buf = io.BytesIO(payload)

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            return self._buf.read(n)

    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _FakeResp())
    result = preflight._round_trip_http("https://proxy.invalid", "k", SOL, "preflight-unclosed", preflight.Deadline(5))
    assert result["ok"] is False
    assert result["terminal"] is None


def test_round_trip_http_rejects_unclosed_trailing_event_after_completed(monkeypatch):
    payload = (
        b"event: response.completed\n"
        b'data: {"type":"response.completed","response":{"status":"completed"}}\n'
        b"\n"
        b'data: {"type":"response.failed","response":{"status":"failed"}}\n'
    )

    class _FakeResp:
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __init__(self):
            self._buf = io.BytesIO(payload)

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            return self._buf.read(n)

    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _FakeResp())
    result = preflight._round_trip_http("https://proxy.invalid", "k", SOL, "preflight-unclosed-tail", preflight.Deadline(5))
    assert result["ok"] is False


def test_round_trip_http_rejects_mismatched_event_header_and_orphan_event_at_eof(monkeypatch):
    """Sol P2 #3 + Astra P2 #4 (PR #2280 R12): 显式 event: 与 JSON type 冲突、或终态后残留未闭合 event: 头均拒绝。"""
    for payload in (
        (
            b"event: response.failed\n"
            b'data: {"type":"response.completed",\n'
            b'data: "response":{"status":"completed"}}\n\n'
        ),
        (
            b"event: response.completed\n"
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
            b"event: response.failed\n"
        ),
        (
            b"event: response.completed\n"
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
            b"event: response.failed\n"
            b"data: [DONE]\n\n"
        ),
        (
            b"event: response.completed\n"
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
            b"event: response.output_text.delta\n"
            b'data: {"type":"response.output_text.delta","delta":"trailing"}\n\n'
        ),
        (
            b"event: response.completed\n"
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
            b"data: [1]\n\n"
        ),
        (
            b"event: response.completed\n"
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
            b"data: extra\n\n"
        ),
        (
            b"event: response.completed\n"
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
            b'{"type":"error","error":{"message":"bare json tail"}}\n'
        ),
        (
            b"data: garbage-before-completed\n\n"
            b"event: response.completed\n"
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
        ),
        (
            b"data: [1]\n\n"
            b"event: response.completed\n"
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
        ),
        (
            b"data: [DONE]\n\n"
            b"event: response.completed\n"
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
        ),
        (
            b'data: {"type":"response.failed","type":"response.completed","response":{"status":"completed"}}\n\n'
        ),
        (
            b'data: {"type":"response.completed","response":{"status":"failed","status":"completed"}}\n\n'
        ),
        (
            b'data: {"type":"response.in_progress","score":NaN}\n\n'
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
        ),
        (
            b'data: {"type":"response.completed","response":{"status":"completed","score":Infinity}}\n\n'
        ),
        (
            b'data: {"type":"response.completed","response":{"status":"completed"}}\r\n\r\n'
            b': keepalive\rdata: {"type":"error","error":{"message":"cr-smuggled"}}\r\r'
        ),
        (
            b'data: {"type":"response.cancelled","response":{"status":"cancelled"}}\n\n'
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
        ),
        (
            b'data: {"type":"response.canceled","response":{"status":"canceled"}}\n\n'
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
        ),
        b'data: {"type":"response.completed","response":{"status":"in_progress"}}\n\n',
        b'data: {"type":"response.completed","response":{"status":"queued"}}\n\n',
        b'data: {"type":"response.completed","response":{"status":"unexpected"}}\n\n',
        b'data: {"type":"response.completed"}\n\n',
        b'data: {"type":"response.incomplete","response":{"status":"in_progress"}}\n\n',
        b'data: {"type":"response.completed","response":{"status":"completed","error":{}}}\n\n',
        b'data: {"type":"response.completed","error":{},"response":{"status":"completed"}}\n\n',
        b'data: {"type":"response.completed","response":{"status":"completed","error":""}}\n\n',
        (
            b'data: {"type":"response.in_progress","response":{"status":"in_progress","error":{}}}\n\n'
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
        ),
        (
            b'data: {"type":"response.in_progress","error":{"message":"mid-stream"},"response":{"status":"in_progress"}}\n\n'
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
        ),
        (
            b'data: {"type":"response.in_progress","response":{"status":"failed"}}\n\n'
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
        ),
        (
            b'data: {"type":"response.in_progress","response":{"status":"incomplete"}}\n\n'
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
        ),
        (
            b'data: {"type":"response.in_progress","response":{"status":"queued"}}\n\n'
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
        ),
        (
            b'data: {"type":"response.created","response":{"status":"completed"}}\n\n'
            b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
        ),
    ):
        class _FakeResp:
            status = 200
            headers = [("Content-Type", "text/event-stream")]

            def __init__(self, _p=payload):
                self._buf = io.BytesIO(_p)

            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

            def read(self, n=-1):
                return self._buf.read(n)

        monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _FakeResp())
        result = preflight._round_trip_http("https://proxy.invalid", "k", SOL, "preflight-ev-mismatch", preflight.Deadline(5))
        assert result["ok"] is False, payload

    # 允许合法 SSE 注释、id:、retry: 行
    valid_meta = (
        b": keepalive\n"
        b"id: 1\n"
        b"retry: 1000\n"
        b"event: response.completed\n"
        b'data: {"type":"response.completed","response":{"status":"completed"}}\n\n'
    )

    class _ValidMetaResp:
        status = 200
        headers = [("Content-Type", "text/event-stream")]

        def __init__(self):
            self._buf = io.BytesIO(valid_meta)

        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

        def read(self, n=-1):
            return self._buf.read(n)

    monkeypatch.setattr(preflight, "_open_http", lambda *a, **kw: _ValidMetaResp())
    assert preflight._round_trip_http("https://proxy.invalid", "k", SOL, "preflight-valid-meta", preflight.Deadline(5))["ok"] is True


def test_receipt_readers_reject_symlinked_ancestor_directory(tmp_path):
    """Astra P2 #4 (PR #2280 R37): Python 收据读取端须与 Go 生产端一致，逐段 O_NOFOLLOW 拒绝祖先符号链接。"""
    import time

    real_parent = tmp_path / "real-parent"
    real_parent.mkdir(mode=0o700)
    real_root = real_parent / "receipts"
    real_root.mkdir(mode=0o700)
    os.chmod(real_root, 0o700)

    sym_parent = tmp_path / "sym-parent"
    sym_parent.symlink_to(real_parent)
    sym_root = sym_parent / "receipts"

    now_ns = time.time_ns()
    since = now_ns / 1e9 - 5.0

    # 1. Legacy preflight receipt: succeeds via real_root, rejected via sym_root.
    pf_session = "preflight-aaaaaaaa-bbbb-4ccc-8ddd-eeeeeeeeeee1"
    pf_dir = real_root / pf_session
    pf_dir.mkdir(mode=0o700)
    os.chmod(pf_dir, 0o700)
    pf_path = pf_dir / "receipt.json"
    pf_path.write_bytes(json.dumps({
        "schema": log_mod.SCHEMA,
        "session": pf_session,
        "started_ns": now_ns,
        "finished_ns": now_ns,
        "complete": True,
        "routes": ["codex:gpt-6.2-sol@chatgpt.com"],
    }).encode("utf-8"))
    os.chmod(pf_path, 0o600)

    assert log_mod.route_from_receipt(real_root, pf_session, since, 0) == [("codex:gpt-6.2-sol", "chatgpt.com")]
    assert log_mod.route_from_receipt(sym_root, pf_session, since, 0) is None

    # 2. Sealed review receipt: succeeds via real_root, rejected via sym_root.
    rev_launch = "review-aaaaaaaa-bbbb-4ccc-8ddd-eeeeeeeeeee2"
    rev_session = "019d0000-0000-7000-8000-aaaaaaaaaaa2"
    resp_sha = hashlib.sha256(b"resp-sym-test").hexdigest()
    out_sha = hashlib.sha256(b"VERDICT: PASS").hexdigest()
    rev_dir = real_root / rev_launch
    rev_dir.mkdir(mode=0o700)
    os.chmod(rev_dir, 0o700)
    rev_raw = json.dumps({
        "schema": log_mod.REVIEW_SCHEMA,
        "launch": rev_launch,
        "session": rev_session,
        "started_ns": now_ns,
        "finished_ns": now_ns,
        "sealed_at_ns": now_ns,
        "complete": True,
        "sealed": True,
        "tainted": False,
        "requests": 1,
        "routes": ["codex:gpt-6.2-sol@chatgpt.com"],
        "response_id_sha256s": [resp_sha],
        "last_response_id_sha256": resp_sha,
        "last_output_sha256": out_sha,
    }).encode("utf-8")
    rev_path = rev_dir / "receipt.json"
    rev_path.write_bytes(rev_raw)
    os.chmod(rev_path, 0o600)
    rev_sha = hashlib.sha256(rev_raw).hexdigest()

    assert log_mod.review_from_receipt(
        real_root, rev_launch, rev_session, since, 0,
        expected_receipt_sha256=rev_sha,
        expected_response_id_sha256=resp_sha,
        expected_output_sha256=out_sha,
    ) is not None
    assert log_mod.review_from_receipt(
        sym_root, rev_launch, rev_session, since, 0,
        expected_receipt_sha256=rev_sha,
        expected_response_id_sha256=resp_sha,
        expected_output_sha256=out_sha,
    ) is None


def test_route_from_host_receipt_accepts_relative_path_and_rejects_symlink_ancestor(tmp_path, monkeypatch):
    """Astra P2 #4 (PR #2280 R38): --proxy-receipt-dir 传入 ./receipts 相对路径须正常工作，仍拒绝符号链接祖先。"""
    import time

    real_parent = tmp_path / "real-parent"
    real_parent.mkdir(mode=0o700)
    real_root = real_parent / "receipts"
    real_root.mkdir(mode=0o700)
    os.chmod(real_root, 0o700)

    sym_parent = tmp_path / "sym-parent"
    sym_parent.symlink_to(real_parent)

    now_ns = time.time_ns()
    since = now_ns / 1e9 - 5.0
    pf_session = "preflight-bbbbbbbb-bbbb-4ccc-8ddd-eeeeeeeeeee1"
    pf_dir = real_root / pf_session
    pf_dir.mkdir(mode=0o700)
    os.chmod(pf_dir, 0o700)
    pf_path = pf_dir / "receipt.json"
    pf_path.write_bytes(json.dumps({
        "schema": log_mod.SCHEMA,
        "session": pf_session,
        "started_ns": now_ns,
        "finished_ns": now_ns,
        "complete": True,
        "routes": ["codex:gpt-6.2-sol@chatgpt.com"],
    }).encode("utf-8"))
    os.chmod(pf_path, 0o600)

    monkeypatch.chdir(real_parent)
    assert preflight.route_from_host_receipt(
        "./receipts", pf_session, since, 1.0, preflight.Deadline(5)
    ) == [("codex:gpt-6.2-sol", "chatgpt.com")]
    # Astra P2 #5 (PR #2280 R41): relative paths containing .. MUST be rejected before expansion
    # even when the bypassed segment does not exist, matching absolute paths and the Go producer.
    assert preflight.route_from_host_receipt(
        "missing/../receipts", pf_session, since, 1.0, preflight.Deadline(5)
    ) is None
    assert preflight.route_from_host_receipt(
        "./missing/../receipts", pf_session, since, 1.0, preflight.Deadline(5)
    ) is None
    assert log_mod.route_from_receipt(Path("missing/../receipts"), pf_session, since, 0) is None

    monkeypatch.chdir(tmp_path)
    assert preflight.route_from_host_receipt(
        "./sym-parent/receipts", pf_session, since, 1.0, preflight.Deadline(5)
    ) is None
    assert preflight.route_from_host_receipt(
        "./sym-parent/../real-parent/receipts", pf_session, since, 1.0, preflight.Deadline(5)
    ) is None


def test_receipt_readers_allow_execute_only_ancestor_and_handle_deep_json(tmp_path, monkeypatch):
    """Astra P2 #3 & #4 (PR #2280 R61): 仅具遍历权限(0111)的祖先目录仍可打开私有收据根；
    低于 64 KiB 上限的深层嵌套畸形 JSON 须返回 None 而非抛出 RecursionError。"""
    import time

    exec_only_parent = tmp_path / "exec-only-ancestor"
    exec_only_parent.mkdir(mode=0o700)
    real_root = exec_only_parent / "receipts"
    real_root.mkdir(mode=0o700)
    os.chmod(real_root, 0o700)

    now_ns = time.time_ns()
    since = now_ns / 1e9 - 5.0
    pf_session = "preflight-cccccccc-bbbb-4ccc-8ddd-eeeeeeeeeee1"
    pf_dir = real_root / pf_session
    pf_dir.mkdir(mode=0o700)
    os.chmod(pf_dir, 0o700)
    pf_path = pf_dir / "receipt.json"
    pf_path.write_bytes(json.dumps({
        "schema": log_mod.SCHEMA,
        "session": pf_session,
        "started_ns": now_ns,
        "finished_ns": now_ns,
        "complete": True,
        "routes": ["codex:gpt-6.2-sol@chatgpt.com"],
    }).encode("utf-8"))
    os.chmod(pf_path, 0o600)

    # 1. Remove read bit on ancestor (0111 execute-only): reader must still traverse and verify private root,
    # even on macOS Python builds that do not expose os.O_SEARCH.
    os.chmod(exec_only_parent, 0o111)
    try:
        got = log_mod.route_from_receipt(real_root, pf_session, since, 0)
        assert got == [("codex:gpt-6.2-sol", "chatgpt.com")]
        if sys.platform == "darwin":
            monkeypatch.delattr(os, "O_SEARCH", raising=False)
            assert (log_mod._ancestor_open_flags() & log_mod._DARWIN_O_SEARCH) == log_mod._DARWIN_O_SEARCH
            got_fallback = log_mod.route_from_receipt(real_root, pf_session, since, 0)
            assert got_fallback == [("codex:gpt-6.2-sol", "chatgpt.com")]
    finally:
        os.chmod(exec_only_parent, 0o700)

    # 2. Deeply nested JSON (< 64 KiB) must return None cleanly without leaking RecursionError.
    deep_raw = (b"[" * 10000) + (b"]" * 10000)
    deep_sha = hashlib.sha256(deep_raw).hexdigest()
    deep_launch = "review-cccccccc-bbbb-4ccc-8ddd-eeeeeeeeeee2"
    deep_session = "019d0000-0000-7000-8000-eeeeeeeeeee2"
    deep_dir = real_root / deep_launch
    deep_dir.mkdir(mode=0o700)
    os.chmod(deep_dir, 0o700)
    deep_path = deep_dir / "receipt.json"
    deep_path.write_bytes(deep_raw)
    os.chmod(deep_path, 0o600)
    assert log_mod.review_from_receipt(
        real_root, deep_launch, deep_session, since, 0,
        expected_receipt_sha256=deep_sha,
        expected_response_id_sha256="a" * 64,
        expected_output_sha256="b" * 64,
    ) is None

    deep_pf = "preflight-cccccccc-bbbb-4ccc-8ddd-eeeeeeeeeee3"
    deep_pf_dir = real_root / deep_pf
    deep_pf_dir.mkdir(mode=0o700)
    os.chmod(deep_pf_dir, 0o700)
    deep_pf_path = deep_pf_dir / "receipt.json"
    deep_pf_path.write_bytes((b"[" * 4000) + (b"]" * 4000))
    os.chmod(deep_pf_path, 0o600)
    assert log_mod.route_from_receipt(real_root, deep_pf, since, 0) is None


def test_review_preflight_requires_matching_response_status_on_terminal_events(monkeypatch):
    """Sol P2 #3 (R65) + Astra P2 #5 (R66): 验证 Python review_preflight 消费端对终态事件内层
    response.status 的显式加固校验（与 Go 旧预检路由收集器职责分离，Go 仅验路由与 SSE/JSON 结构）。"""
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

    for payload, expected_ok, expected_status in (
        (
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"resp_ok","status":"completed"}}\n\ndata: [DONE]\n\n',
            True,
            "completed",
        ),
        (
            b'event: response.incomplete\ndata: {"type":"response.incomplete","response":{"id":"resp_inc","status":"incomplete"}}\n\n',
            True,
            "incomplete",
        ),
        (
            b'event: response.completed\ndata: {"type":"response.completed","response":{"id":"resp_missing_status"}}\n\n',
            False,
            None,
        ),
        (
            b'data: {"type":"response.completed"}\n\n',
            False,
            None,
        ),
    ):
        monkeypatch.setattr(preflight, "_open_http", lambda *a, _p=payload, **kw: _Resp(_p))
        res = preflight._round_trip_http("https://proxy.invalid", "k", SOL, "preflight-status-parity", preflight.Deadline(5))
        assert res["ok"] is expected_ok, (payload, res)
        assert res["status"] == expected_status, (payload, res)


def test_review_receipt_rejects_duplicate_response_id_sha256s(tmp_path: Path):
    """Astra P1 (PR #2280 R125): response_id_sha256s 中包含重复响应 ID 时，即使 requests==2 且末项一致也须拒收。"""
    root = tmp_path / "receipts"
    root.mkdir(mode=0o700)
    os.chmod(root, 0o700)
    launch = "review-dddddddd-bbbb-4ccc-8ddd-eeeeeeeeeee1"
    session = "11111111-2222-4333-8444-555555551251"
    now_ns = time.time_ns()
    since = (now_ns / 1e9) - 2
    rid = hashlib.sha256(b"resp_dup").hexdigest()
    out_sha = hashlib.sha256(b"final-answer").hexdigest()
    ldir = root / launch
    ldir.mkdir(mode=0o700)
    os.chmod(ldir, 0o700)
    raw = json.dumps({
        "schema": "cliproxy-review-v1",
        "launch": launch,
        "session": session,
        "started_ns": now_ns - 5000,
        "finished_ns": now_ns - 2000,
        "sealed_at_ns": now_ns - 1000,
        "complete": True,
        "sealed": True,
        "tainted": False,
        "requests": 2,
        "routes": ["codex:gpt-6.2-sol@chatgpt.com"],
        "response_id_sha256s": [rid, rid],
        "last_response_id_sha256": rid,
        "last_output_sha256": out_sha,
    }).encode("utf-8")
    rpath = ldir / "receipt.json"
    rpath.write_bytes(raw)
    os.chmod(rpath, 0o600)
    rsha = hashlib.sha256(raw).hexdigest()
    assert log_mod.review_from_receipt(
        root, launch, session, since, 0,
        expected_receipt_sha256=rsha,
        expected_response_id_sha256=rid,
        expected_output_sha256=out_sha,
        min_requests=2,
    ) is None
    rid_other = hashlib.sha256(b"resp_first").hexdigest()
    raw_ok = json.dumps({
        "schema": "cliproxy-review-v1",
        "launch": launch,
        "session": session,
        "started_ns": now_ns - 5000,
        "finished_ns": now_ns - 2000,
        "sealed_at_ns": now_ns - 1000,
        "complete": True,
        "sealed": True,
        "tainted": False,
        "requests": 2,
        "routes": ["codex:gpt-6.2-sol@chatgpt.com"],
        "response_id_sha256s": [rid_other, rid],
        "last_response_id_sha256": rid,
        "last_output_sha256": out_sha,
    }).encode("utf-8")
    rpath.write_bytes(raw_ok)
    os.chmod(rpath, 0o600)
    rsha_ok = hashlib.sha256(raw_ok).hexdigest()
    got_ok = log_mod.review_from_receipt(
        root, launch, session, since, 0,
        expected_receipt_sha256=rsha_ok,
        expected_response_id_sha256=rid,
        expected_output_sha256=out_sha,
        min_requests=2,
    )
    assert got_ok is not None and got_ok["requests"] == 2 and got_ok["response_id_sha256s"] == [rid_other, rid]


def test_r154_cliproxy_build_reads_patch_once_and_pipes_same_bytes(monkeypatch, tmp_path: Path):
    """PR #2280 R154 Astra P2: cliproxy/build.py 须单次读取补丁字节并把同一份字节喂给 patch，避免 PATCH_REV 与实际应用内容 TOCTOU。"""
    import importlib.util
    import io
    import sys
    import tarfile

    build_py = Path(__file__).resolve().parents[1] / "cliproxy" / "build.py"
    spec = importlib.util.spec_from_file_location("cliproxy_build_r154", build_py)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)

    assets_dir = tmp_path / "assets"
    assets_dir.mkdir()
    patch_v1 = b"diff --git a/x b/x\n--- a/x\n+++ b/x\n"
    (assets_dir / "preflight-v1.patch").write_bytes(patch_v1)
    (assets_dir / "Dockerfile").write_text("FROM scratch\n", encoding="utf-8")
    monkeypatch.setattr(mod, "ASSETS", assets_dir)

    tar_buf = io.BytesIO()
    rev = mod.SOURCE_URL.rsplit("/", 1)[1]
    with tarfile.open(fileobj=tar_buf, mode="w:gz") as tf:
        info = tarfile.TarInfo(name=f"CLIProxyAPI-{rev}/README.md")
        info.size = 2
        tf.addfile(info, io.BytesIO(b"hi"))
    tar_bytes = tar_buf.getvalue()

    class _FakeResp(io.BytesIO):
        def __enter__(self):
            return self

        def __exit__(self, *args):
            return False

    monkeypatch.setattr(mod.urllib.request, "urlopen", lambda *a, **kw: _FakeResp(tar_bytes))

    calls = []

    def _fake_run(cmd, **kwargs):
        calls.append((list(cmd), kwargs))
        # Mutate the on-disk patch file during `patch` call to prove build.py never re-reads it by path.
        if cmd and cmd[0] == "patch":
            (assets_dir / "preflight-v1.patch").write_bytes(b"TAMPERED-ON-DISK")

    monkeypatch.setattr(mod.subprocess, "run", _fake_run)
    out_dir = tmp_path / "out"
    monkeypatch.setattr(sys, "argv", ["build.py", "--docker-context", "orbstack", "--output", str(out_dir)])
    mod.main()

    assert len(calls) == 2
    patch_cmd, patch_kw = calls[0]
    docker_cmd, _ = calls[1]
    assert patch_cmd[0] == "patch"
    assert "-i" not in patch_cmd
    assert patch_kw.get("input") == patch_v1
    want_rev = f"PATCH_REV=preflight-v2-{hashlib.sha256(patch_v1).hexdigest()[:12]}"
    assert want_rev in docker_cmd


def test_r166_corrupt_unsealed_progress_receipt_fails_fast(tmp_path, monkeypatch):
    """PR #2280 R166–R167 (Sol P2 #1/#2 & Astra P2 #3/#4)：
    1) 损坏的 complete=true, sealed=false 中间收据必须被实际打开读取一次并立即失败（零 sleep）；
    2) 时间窗外的预留占位文件同样立即失败（零 sleep）；
    3) 合法的可恢复失败中间态（complete=false, tainted=false, requests>=1, routes=['other']）进入轮询并在后续封存后成功验收。
    """
    import time

    import _review_preflight_log as rlog

    open_calls = 0
    sleep_calls = 0
    orig_open = os.open

    def _spy_open_root(root):
        nonlocal open_calls
        open_calls += 1
        return orig_open(root, os.O_RDONLY | os.O_DIRECTORY)

    monkeypatch.setattr(rlog, "_trusted_fd", lambda fd, *, is_dir: os.fstat(fd))
    monkeypatch.setattr(rlog, "_open_trusted_root_dir", _spy_open_root)

    root = tmp_path / "receipts"
    launch = "review-a1660001-2222-4333-8444-555555550001"
    session = "11111111-2222-4333-8444-555555550166"
    ldir = root / launch
    ldir.mkdir(parents=True)
    now_ns = time.time_ns()
    want_rid = hashlib.sha256(b"resp_final").hexdigest()
    want_out = hashlib.sha256(b"VERDICT: PASS").hexdigest()

    # Case 1: corrupt complete=True, sealed=False (requests=2 vs response_id_sha256s=[]) -> read once, zero sleep, None.
    monkeypatch.setattr(rlog.time, "sleep", lambda _s: (_ for _ in ()).throw(AssertionError("unexpected sleep")))
    corrupt = {
        "schema": rlog.REVIEW_SCHEMA,
        "launch": launch,
        "session": session,
        "started_ns": now_ns - 10_000_000,
        "finished_ns": now_ns - 5_000_000,
        "sealed_at_ns": 0,
        "complete": True,
        "sealed": False,
        "tainted": False,
        "requests": 2,
        "routes": ["codex:gpt-6.2-sol@chatgpt.com"],
        "response_id_sha256s": [],
        "last_response_id_sha256": "",
        "last_output_sha256": "",
    }
    raw_corrupt = json.dumps(corrupt).encode("utf-8")
    (ldir / "receipt.json").write_bytes(raw_corrupt)
    got1 = rlog.review_from_receipt(
        root,
        launch,
        session,
        since=time.time() - 5.0,
        wait=3.0,
        expected_receipt_sha256=hashlib.sha256(raw_corrupt).hexdigest(),
        expected_response_id_sha256=want_rid,
        expected_output_sha256=want_out,
    )
    assert got1 is None
    assert open_calls == 1

    # Case 2: out-of-window reservation placeholder -> read once, zero sleep, None.
    open_calls = 0
    stale_placeholder = {
        "schema": rlog.REVIEW_SCHEMA,
        "launch": launch,
        "session": "",
        "started_ns": now_ns - 60_000_000_000,
        "finished_ns": now_ns - 59_000_000_000,
        "sealed_at_ns": 0,
        "complete": False,
        "sealed": False,
        "tainted": False,
        "requests": 0,
        "routes": ["other"],
        "response_id_sha256s": [],
        "last_response_id_sha256": "",
        "last_output_sha256": "",
    }
    raw_stale = json.dumps(stale_placeholder).encode("utf-8")
    (ldir / "receipt.json").write_bytes(raw_stale)
    got2 = rlog.review_from_receipt(
        root,
        launch,
        session,
        since=time.time() - 5.0,
        wait=3.0,
        expected_receipt_sha256=hashlib.sha256(raw_stale).hexdigest(),
        expected_response_id_sha256=want_rid,
        expected_output_sha256=want_out,
    )
    assert got2 is None
    assert open_calls == 1

    # Case 3: valid Go retryable-failure state (complete=False, requests=1, routes=["other"]) waits and succeeds on seal!
    open_calls = 0
    rid1 = hashlib.sha256(b"resp_turn1").hexdigest()
    retry_in_progress = {
        "schema": rlog.REVIEW_SCHEMA,
        "launch": launch,
        "session": session,
        "started_ns": now_ns - 10_000_000,
        "finished_ns": now_ns - 5_000_000,
        "sealed_at_ns": 0,
        "complete": False,
        "sealed": False,
        "tainted": False,
        "requests": 1,
        "routes": ["other"],
        "response_id_sha256s": [],
        "last_response_id_sha256": "",
        "last_output_sha256": "",
    }
    sealed_final = {
        "schema": rlog.REVIEW_SCHEMA,
        "launch": launch,
        "session": session,
        "started_ns": now_ns - 10_000_000,
        "finished_ns": now_ns - 2_000_000,
        "sealed_at_ns": now_ns - 1_000_000,
        "complete": True,
        "sealed": True,
        "tainted": False,
        "requests": 2,
        "routes": ["codex:gpt-6.2-sol@chatgpt.com"],
        "response_id_sha256s": [rid1, want_rid],
        "last_response_id_sha256": want_rid,
        "last_output_sha256": want_out,
    }
    raw_final = json.dumps(sealed_final).encode("utf-8")
    (ldir / "receipt.json").write_bytes(json.dumps(retry_in_progress).encode("utf-8"))

    def _advance_on_sleep(_s):
        nonlocal sleep_calls
        sleep_calls += 1
        (ldir / "receipt.json").write_bytes(raw_final)

    monkeypatch.setattr(rlog.time, "sleep", _advance_on_sleep)
    got3 = rlog.review_from_receipt(
        root,
        launch,
        session,
        since=time.time() - 5.0,
        wait=3.0,
        expected_receipt_sha256=hashlib.sha256(raw_final).hexdigest(),
        expected_response_id_sha256=want_rid,
        expected_output_sha256=want_out,
    )
    assert got3 is not None and got3["sealed"] is True and got3["requests"] == 2
    assert open_calls == 2 and sleep_calls == 1


def test_receipt_reader_loops_os_read_to_eof_and_verifies_fstat_size(tmp_path, monkeypatch):
    """Astra P2 #2 (PR #2280 R172): formal & legacy receipt readers must loop os.read to EOF
    within max_bytes and check actual byte count against fstat st_size."""
    import _review_preflight_log as rlog

    orig_open = os.open
    monkeypatch.setattr(rlog, "_trusted_fd", lambda fd, *, is_dir: os.fstat(fd))
    monkeypatch.setattr(rlog, "_open_trusted_root_dir", lambda p: orig_open(p, os.O_RDONLY | os.O_DIRECTORY))

    root = tmp_path / "receipts-short-read"
    root.mkdir(mode=0o700)
    now_ns = time.time_ns()

    launch = "review-e1730001-2222-4333-8444-555555550001"
    session = "019d0000-0000-7000-8000-e17300010001"
    want_rid = hashlib.sha256(b"resp_short_read_1").hexdigest()
    want_out = hashlib.sha256(b"VERDICT: PASS").hexdigest()
    ldir = root / launch
    ldir.mkdir(mode=0o700)
    review_payload = {
        "schema": rlog.REVIEW_SCHEMA,
        "launch": launch,
        "session": session,
        "started_ns": now_ns - 2_000_000_000,
        "finished_ns": now_ns - 1_000_000_000,
        "sealed_at_ns": now_ns - 500_000_000,
        "complete": True,
        "sealed": True,
        "tainted": False,
        "requests": 1,
        "routes": ["codex:gpt-6.2-sol@chatgpt.com"],
        "response_id_sha256s": [want_rid],
        "last_response_id_sha256": want_rid,
        "last_output_sha256": want_out,
    }
    raw_review = json.dumps(review_payload).encode("utf-8")
    digest_review = hashlib.sha256(raw_review).hexdigest()
    (ldir / "receipt.json").write_bytes(raw_review)
    os.chmod(ldir / "receipt.json", 0o600)

    pf_session = "preflight-e1730001-2222-4333-8444-555555550002"
    pf_dir = root / pf_session
    pf_dir.mkdir(mode=0o700)
    pf_payload = {
        "schema": rlog.SCHEMA,
        "session": pf_session,
        "started_ns": now_ns - 2_000_000_000,
        "finished_ns": now_ns - 1_000_000_000,
        "complete": True,
        "routes": ["codex:gpt-6.2-sol@chatgpt.com"],
    }
    (pf_dir / "receipt.json").write_bytes(json.dumps(pf_payload).encode("utf-8"))
    os.chmod(pf_dir / "receipt.json", 0o600)

    real_read = os.read
    read_calls = 0

    def _short_read(fd, n):
        nonlocal read_calls
        read_calls += 1
        return real_read(fd, min(n, 17))

    monkeypatch.setattr(rlog.os, "read", _short_read)
    got_review = rlog.review_from_receipt(
        root,
        launch,
        session,
        since=time.time() - 5.0,
        wait=0.0,
        expected_receipt_sha256=digest_review,
        expected_response_id_sha256=want_rid,
        expected_output_sha256=want_out,
    )
    assert got_review is not None and got_review["sealed"] is True and read_calls > 3
    got_pf = rlog.route_from_receipt(root, pf_session, since=time.time() - 5.0, wait=0.0)
    assert got_pf == [("codex:gpt-6.2-sol", "chatgpt.com")]

    # Short read that lands right on valid JSON end while trailing bytes exist in the file must fail.
    (ldir / "receipt.json").write_bytes(raw_review + b"   ")
    os.chmod(ldir / "receipt.json", 0o600)
    split_calls = 0

    def _boundary_short_read(fd, n):
        nonlocal split_calls
        split_calls += 1
        return real_read(fd, len(raw_review) if split_calls == 1 else n)

    monkeypatch.setattr(rlog.os, "read", _boundary_short_read)
    assert rlog.review_from_receipt(
        root,
        launch,
        session,
        since=time.time() - 5.0,
        wait=0.0,
        expected_receipt_sha256=digest_review,
        expected_response_id_sha256=want_rid,
        expected_output_sha256=want_out,
    ) is None
    assert split_calls >= 2

    # File size changed after fstat (truncated or grown): reader must reject.
    (ldir / "receipt.json").write_bytes(raw_review)
    os.chmod(ldir / "receipt.json", 0o600)
    real_trusted = rlog._trusted_fd

    def _shrunk_fstat(fd, *, is_dir):
        info = real_trusted(fd, is_dir=is_dir)
        if info is None or is_dir:
            return info
        return type("FakeStat", (), {"st_size": info.st_size + 5})()

    monkeypatch.setattr(rlog.os, "read", real_read)
    monkeypatch.setattr(rlog, "_trusted_fd", _shrunk_fstat)
    assert rlog.review_from_receipt(
        root,
        launch,
        session,
        since=time.time() - 5.0,
        wait=0.0,
        expected_receipt_sha256=digest_review,
        expected_response_id_sha256=want_rid,
        expected_output_sha256=want_out,
    ) is None
    assert rlog.route_from_receipt(root, pf_session, since=time.time() - 5.0, wait=0.0) is None
