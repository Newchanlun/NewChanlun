"""Journal.converge 写后读回的退避补读：只补读，不重发（#2027/#2028 状态读回滞后）。"""
import json
import os
import stat

import pytest

from pilot1742.delivery import READBACK_DELAYS, EffectPending, Journal
from pilot1742.github_app import OutcomeUnknown


class Remote:
    """第 visible_from 次读回起才看得见效果；visible_from=None 表示一直看不见。"""

    def __init__(self, visible_from: int | None, *, fault: Exception | None = None):
        self.visible_from, self.fault = visible_from, fault
        self.probes = 0
        self.sends = 0

    def probe(self):
        self.probes += 1
        if self.sends and self.visible_from is not None and self.probes >= self.visible_from:
            return {"id": 7}
        return None

    def send(self):
        self.sends += 1
        if self.fault is not None:
            raise self.fault


def journal(tmp_path, slept):
    return Journal(tmp_path / "effects", sleep=slept.append)


def test_late_readback_converges_with_one_send(tmp_path):
    slept: list[float] = []
    remote = Remote(visible_from=4)  # 发前 1 次 + 写后第 1、2 次读回空，第 3 次读到
    result = journal(tmp_path, slept).converge("status-pending", remote.probe, remote.send,
                                               idempotent=False, what={})
    assert result == {"id": 7}
    assert remote.sends == 1 and remote.probes == 4
    assert slept == list(READBACK_DELAYS[:2])
    assert json.loads((tmp_path / "effects" / "status-pending.json").read_text())["state"] == "done"


def test_readback_never_visible_stays_pending_with_one_send(tmp_path):
    slept: list[float] = []
    remote = Remote(visible_from=None)
    with pytest.raises(EffectPending, match="已发出"):
        journal(tmp_path, slept).converge("status-pending", remote.probe, remote.send,
                                          idempotent=False, what={})
    assert remote.sends == 1 and remote.probes == 2 + len(READBACK_DELAYS)
    assert slept == list(READBACK_DELAYS) and sum(slept) <= 15
    assert json.loads((tmp_path / "effects" / "status-pending.json").read_text())["state"] == "pending"
    with pytest.raises(EffectPending, match="不自动重发"):
        journal(tmp_path, slept).converge("status-pending", remote.probe, remote.send,
                                          idempotent=False, what={})
    assert remote.sends == 1


def test_outcome_unknown_reads_back_once_without_backoff(tmp_path):
    slept: list[float] = []
    remote = Remote(visible_from=3, fault=OutcomeUnknown("模拟 5xx"))
    with pytest.raises(EffectPending, match="已发出"):
        journal(tmp_path, slept).converge("status-pending", remote.probe, remote.send,
                                          idempotent=False, what={})
    assert remote.sends == 1 and remote.probes == 2 and slept == []


@pytest.mark.parametrize("fault", [None, "file-fsync", "parent-fsync"])
def test_r42_intent_and_receipt_are_durable_across_send(tmp_path, monkeypatch, fault):
    journal = Journal(tmp_path / "effects")
    journal.folder.mkdir()
    folder = journal.folder.stat()
    calls = []
    sync, replace = os.fsync, os.replace

    def traced_sync(fd):
        info = os.fstat(fd)
        if stat.S_ISREG(info.st_mode):
            at = "file-fsync"
            # 直接读背后的 inode：在 fsync 前已 flush 完整 JSON。
            tmp, = journal.folder.glob("status-success.json.*.tmp")
            state = json.loads(tmp.read_text())["state"]
            assert state == ("done" if "send" in calls else "pending")
        elif (info.st_dev, info.st_ino) == (folder.st_dev, folder.st_ino):
            at = "parent-fsync"
        else:
            return sync(fd)
        calls.append(at)
        if at == fault:
            raise OSError(f"injected {at}")
        return sync(fd)

    def traced_replace(source, target):
        assert target == journal.path("status-success")
        calls.append("replace")
        return replace(source, target)

    remote = Remote(visible_from=2)

    def send():
        assert calls == ["file-fsync", "replace", "parent-fsync"]
        assert journal.load("status-success")["state"] == "pending"
        calls.append("send")
        remote.send()

    monkeypatch.setattr(os, "fsync", traced_sync)
    monkeypatch.setattr(os, "replace", traced_replace)
    if fault:
        with pytest.raises(OSError, match=fault):
            journal.converge("status-success", remote.probe, send, idempotent=False, what={})
        assert calls == (["file-fsync"] if fault == "file-fsync"
                         else ["file-fsync", "replace", "parent-fsync"])
        assert remote.sends == 0
    else:
        assert journal.converge("status-success", remote.probe, send, idempotent=False, what={}) == {"id": 7}
        assert calls == ["file-fsync", "replace", "parent-fsync", "send", "file-fsync", "replace", "parent-fsync"]
        assert journal.load("status-success")["state"] == "done"
