"""#1742 外部 PR 的宿主独审入口。候选内容不持有发布权限。

沿用（不调用模型）：新登记的 run 若在同 PR 找到已发布 success、未派核实器的正式双 PASS，且 patch_id、policy_version、
review_contract 全部相同，就在当前 head 上直接发布 success，outcome.json 的 reused_from 记录原 run 与原审结论。
同补丁只考虑最新的真实重审，不在证据失效时回退到旧 PASS。任一条件不符、同补丁出现过 BLOCK，
或当前 head 上已有别的 run（显式重审）时照常双审。

patch_id 是 merge_base..head 每个改动路径的（路径、前后 mode、前后 blob）清单的 sha256，
即补丁内容逐字相同时才相等。不用 `git patch-id`：它忽略空白，缩进改动会被误判为同一补丁。
main 前进而 PR 改动的文件在 main 侧未变时 patch_id 不变；冲突解决或 main 也改了同一文件时会变，必须重审。
残余风险：同一补丁在新 base 上语义可能不同（例如 main 改了被调用方）。重审时模型会读新 base 上的相关源码，
沿用时不读。CI 会在新 head 上重跑；汇总门 ci-ok 是 main 的必需检查（#1742 裁定），CI 失败会拦住合入。
"""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import io
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import threading
import time
import uuid
from collections.abc import Callable, Collection, Generator, Sequence
from concurrent.futures import ThreadPoolExecutor, wait
from contextlib import contextmanager, nullcontext
from dataclasses import asdict, dataclass, replace
from itertools import combinations
from pathlib import Path
from typing import Any, BinaryIO, Literal, TypeGuard, cast

from .delivery import EffectPending, Journal, RepoGateway, Stale
from .domain import MODEL_FAMILY, parse_run_id, parse_sha
from .github_app import (
    INSTALLATION_PERMISSIONS,
    AppIdentity,
    GitHubAppClient,
    IdentityError,
)
from .patch_read import FrozenPatch, reads_candidate_patch
from .review_policy import (
    GradedFinding,
    PolicyProtocolError,
    RoundDecision,
    evaluate_round,
    important_candidates,
    merge_and_dedupe_findings,
    parse_finder_findings,
    parse_verifier_judgments,
)
from .review_round import (
    FINDER_PROMPT,
    SINGLE_ROUND,
    VERIFIER_PROMPT,
    normalize_graded_round,
    serialize_graded_round,
    verifier_prompt,
)
from .run import DEFAULT_HOME, SOURCE_REPO, supervisor_alive
from .vm_trim import DOCKER_ENV, trim_vm_disk

# 宿主准入与监督需识别起草模型；Docker 回收仍使用原白名单。
REVIEW_WORKER_ENV = (*DOCKER_ENV, "SANDCASTLE_MAIN_MODEL", "SANDCASTLE_CONFIG_FILE")

# Codex 上游额度耗尽期间的临时组合（EXTERNAL-REVIEW.md「Codex 额度耗尽时的临时组合」）；
# 两位发现者须属不同家族。
MODELS = ("kimi-k3.1-pro", "claude-opus-5-5")
VERIFIER_MODEL = "grok-4.7"
_VERIFIER_SLOT_PREFIX = "verifier-"
POLICY = "external-pr-v2-verified"
_EVIDENCE_FILES = ("launch.json", "receipt.json", "events.jsonl", "session.jsonl")
_DISPATCH_MARKERS = (
    "launch.json", "process.json", "receipt.json", "events.jsonl",
    "session.jsonl", "supervisor.json", "supervisor.lock", "supervisor.log",
)
_TARGET_RECEIPT_FIELDS = ("run_id", "pr_number", "head_sha", "base_sha", "merge_base_sha", "controller_code_head")
_RECEIPT_TERMINAL_STATUSES = frozenset({"completed", "failed", "cancelled"})
_TERMINAL_VERDICTS = {"success": "PASS", "failure": "BLOCK", "error": "FAILED"}
_JOURNAL_STATES = frozenset({"pending", "done", "reconciled_not_applied"})
CONTEXT = "deepagents/review"
TOKEN_PERMISSIONS = {"metadata": "read", "contents": "read", "pull_requests": "read", "statuses": "write"}
REPOSITORY_ID = 1150335160
REPOSITORY = "Newchanlun/NewChanlun"
# IDENTITY_CONFIG 不存在时沿用执行器 App；HOST 换审查专用 App 的步骤见 EXTERNAL-REVIEW.md「换用审查专用 App」。
DEFAULT_IDENTITY = {"app_id": 5486877, "installation_id": 179444545, "app_slug": "newchanlun-deepagents-1742",
                    "installation_permissions": INSTALLATION_PERMISSIONS}
STATE_ROOT = DEFAULT_HOME / "external-review"
# 发布 deepagents/review 的 App 身份的唯一来源。手动 review-pr、migrate-stale 与 review_sweep 派出的审查都读它，
# 没有命令行开关可漏传。
IDENTITY_CONFIG = STATE_ROOT / "app-identity.json"
STATUS_LOCKS = STATE_ROOT / "status-locks"
CHECKOUT_ROOT = DEFAULT_HOME / "checkouts" / "external-review"
SPACE_RESERVE = 256 * 1024 * 1024
ADOPTED_EXIT_GRACE_SECONDS = 90.0
PS_TIMEOUT_SECONDS = 15.0
GIT_CHECK_TIMEOUT_SECONDS = 15.0
# #1986：监督把 checkout 经 docker cp 灌进 VM 内的命名卷再只读挂载（不经 virtiofs），卷名与 worker 的 reviewVolumeName 一致。
REVIEW_VOLUME_PREFIX = "newchanlun-external-review-"
# worker 给每次 launch 起的卷和容器（辅助、快照、df）都打这个标签，值是 launch_id；reaper 按它回收孤儿。
REVIEW_LABEL = "newchanlun.external-review.launch"
# 每日额度闸：近 24 小时各 reviewer 回执记下的输入 token 合计超过此值时，新派发暂停并显式报出（不发 pending、不调模型）。
# 实测（2026-11-01..08）正常一天 0.06–0.43 G；未设环境变量时不启用，取值由用户按订阅额度定。
DAILY_INPUT_CAP_ENV = "NEWCHANLUN_REVIEW_DAILY_INPUT_CAP"
# 被关停的独审（触顶、超时、取消）没有收到 turn.completed，用量未报（usage.reported=false）。按命令数估算，
# 每条命令计一次请求：用窗口内报了用量的回执的「输入/命令」均值，没有可用样本时取实测每请求约 10 万 token
# （COST-AUDIT.md §1.1：每个请求重发约 10 万 token 上下文）。
UNREPORTED_TOKENS_PER_COMMAND = 100_000
PROMPT = FINDER_PROMPT
REVIEW_CONTRACT = "sha256:" + hashlib.sha256(
    json.dumps([POLICY, MODELS, VERIFIER_MODEL, PROMPT, VERIFIER_PROMPT]).encode()).hexdigest()
ReviewRole = Literal["finder", "verifier"]


def _verifier_slot(model: str | None = None) -> str:
    return _VERIFIER_SLOT_PREFIX + (VERIFIER_MODEL if model is None else model)


def _slot_model(slot: str) -> str:
    if slot.startswith(_VERIFIER_SLOT_PREFIX) and len(slot) > len(_VERIFIER_SLOT_PREFIX):
        return slot[len(_VERIFIER_SLOT_PREFIX):]
    return slot


def _worker_dispatched(worker: Path) -> bool:
    return any(os.path.lexists(worker / name) for name in _DISPATCH_MARKERS)


def _sent_terminal_states(folder: Path) -> list[str]:
    return [state for state in _TERMINAL_VERDICTS
            if (record := _load_journal_record(folder, f"status-{state}")) is not None
            and record["state"] in ("pending", "done")]


def _verifier_is_independent() -> bool:
    # 与 MODELS 发现者同口径：MODEL_FAMILY 只校验配置和派发请求的模型家族。
    # external-review-worker.mts 回执不记录上游路由；review_preflight.py 只探测发现者。
    # CLIProxyLocal 映射属宿主受信边界；启用前由部署负责人核对本机配置与受控验收的上游路由日志，
    # 确认 grok-4.7 送往与两位发现者不同的上游家族。核实器自动预检与代理封签回执留待后续切片（#2280）。
    family = MODEL_FAMILY.get(VERIFIER_MODEL)
    return family is not None and family not in {MODEL_FAMILY.get(model) for model in MODELS}


@dataclass(frozen=True)
class ReviewTarget:
    repository_id: int
    pr_number: int
    base_repository_id: int
    base_ref: str
    base_sha: str
    head_repository_id: int
    head_ref: str
    head_sha: str
    merge_base_sha: str
    run_id: str
    attempt: int
    policy_version: str
    controller_code_head: str
    registered_at_ns: int
    patch_id: str = ""
    review_contract: str = ""
    reuse_planned: bool = False  # 登记时判定可沿用（因而跳过总空间准入）；派发时只在此为真时才考虑沿用

    @property
    def key(self) -> str:
        return (f"r{self.repository_id}-p{self.pr_number}-{self.base_sha}-{self.head_sha}"
                f"-{self.policy_version}-a{self.attempt}")


def _resume_binding(target: ReviewTarget) -> dict[str, str | int]:
    return {"run_id": target.run_id, "pr_number": target.pr_number, "attempt": target.attempt,
            "head_sha": target.head_sha, "base_sha": target.base_sha}


def _resume_record_matches(record: dict, target: ReviewTarget) -> bool:
    return (all(type(record.get(key)) is type(value) and record[key] == value
                for key, value in _resume_binding(target).items())
            and type(record.get("at_ns")) is int and record["at_ns"] > 0)


@dataclass(frozen=True)
class FrozenReviewInput:
    checkout: Path
    changed_files: tuple[str, ...]
    prompt: str


@dataclass(frozen=True)
class ReviewOutcome:
    model: str
    verdict: str
    session_id: str | None
    reason: str
    findings: tuple[str, ...] = ()
    container_id: str | None = None
    evidence_digests: tuple[tuple[str, str], ...] = ()


def _target_from_record(raw: Any) -> ReviewTarget | None:
    if not isinstance(raw, dict):
        return None
    try:
        return ReviewTarget(**raw)
    except TypeError:
        return None


def _graded_contract(target: ReviewTarget) -> bool:
    return target.policy_version == POLICY and target.review_contract == REVIEW_CONTRACT


def _valid_target_contract(target: ReviewTarget) -> bool:
    """登记字段有效后，才可把不匹配的契约视为历史契约。"""
    try:
        _validated_run_id(target)
    except IdentityError:
        return False
    ids = (target.repository_id, target.pr_number, target.base_repository_id, target.head_repository_id)
    refs = (target.base_ref, target.head_ref)
    shas = (target.base_sha, target.head_sha, target.merge_base_sha, target.controller_code_head)
    return (all(type(value) is int and value > 0 for value in ids)
            and all(isinstance(ref, str) and bool(ref) for ref in refs)
            and all(isinstance(sha, str) and re.fullmatch(r"[0-9a-f]{40}", sha, re.ASCII) is not None for sha in shas)
            and isinstance(target.policy_version, str) and bool(target.policy_version)
            and isinstance(target.review_contract, str)
            and (re.fullmatch(r"sha256:[0-9a-f]{64}", target.review_contract, re.ASCII) is not None
                 or (target.policy_version != POLICY and target.review_contract == ""))
            and isinstance(target.patch_id, str)
            and (re.fullmatch(r"sha256:[0-9a-f]{64}", target.patch_id, re.ASCII) is not None
                 or (not _graded_contract(target) and target.patch_id == ""))
            and type(target.attempt) is int and target.attempt > 0
            and type(target.registered_at_ns) is int and target.registered_at_ns > 0
            and type(target.reuse_planned) is bool)


def _same_valid_target(raw: Any, target: ReviewTarget) -> bool:
    parsed = _target_from_record(raw)
    return (parsed is not None and _valid_target_contract(parsed) and _valid_target_contract(target)
            and parsed == target)


def _validated_run_id(target: ReviewTarget) -> str:
    if isinstance(target.run_id, str):
        try:
            return parse_run_id(target.run_id)
        except ValueError:
            pass
    raise IdentityError("冻结目标的 run-id 无效")


def _checkout_run_dir(checkout_root: Path, target: ReviewTarget) -> Path:
    run_dir = checkout_root / _validated_run_id(target)
    try:
        root, resolved = checkout_root.resolve(), run_dir.resolve()
        if (root == checkout_root.absolute() and not checkout_root.is_symlink() and not run_dir.is_symlink()
                and resolved != root and resolved.is_relative_to(root)):
            return run_dir
    except (OSError, RuntimeError) as error:
        raise IdentityError("无法核查审阅 checkout 根目录") from error
    raise IdentityError("审阅 checkout 根目录或 run 目录含符号链接或越界")


def _expected_dispatched_slots(saved: dict) -> set[str]:
    """读取已登记的派发槽位，并兼容未显式记录槽位的历史裁决。"""
    def dispatched(row: dict) -> bool:
        return row.get("verdict") != "FAILED" or bool(row.get("session_id") or row.get("container_id"))

    digests = saved.get("worker_digests")
    slots = {slot for slot in digests if _valid_id(slot) is not None} if isinstance(digests, dict) else set()
    if "dispatched_slots" in saved:
        recorded = saved["dispatched_slots"]
        if not isinstance(recorded, list) or any(
                _valid_id(slot) is None or Path(slot).name != slot or slot == ".." for slot in recorded):
            raise EffectPending("outcome.dispatched_slots 格式无效，须人工对账")
        slots.update(recorded)
    reviews = saved.get("reviews")
    if isinstance(reviews, list):
        slots.update(model for row in reviews if isinstance(row, dict) and dispatched(row)
                     and (model := _valid_id(row.get("model"))) is not None)
    verifier = saved.get("verifier")
    if isinstance(verifier, dict) and dispatched(verifier) and (model := _valid_id(verifier.get("model"))) is not None:
        slots.add(_verifier_slot(model))
    target = _target_from_record(saved.get("target"))
    if (target is not None and _graded_contract(target) and "reused_from" not in saved
            and (saved.get("verdict") in ("PASS", "BLOCK") or saved.get("stale_from_verdict") in ("PASS", "BLOCK"))):
        slots.update(MODELS)
    return slots


def _validated_slots(outcomes: Sequence[ReviewOutcome], verifier: ReviewOutcome | None = None) -> set[str]:
    slots = {o.model for o in outcomes if o.verdict in ("PASS", "BLOCK")}
    if verifier is not None and verifier.verdict == "VERIFIED":
        slots.add(_verifier_slot())
    return slots


def _verify_validated_digests(outcomes: Sequence[ReviewOutcome], verifier: ReviewOutcome | None,
                              disk_digests: dict[str, dict[str, str]]) -> None:
    validated = [(o.model, o) for o in outcomes if o.verdict in ("PASS", "BLOCK")]
    if verifier is not None and verifier.verdict == "VERIFIED":
        validated.append((_verifier_slot(), verifier))
    for slot, outcome in validated:
        expected = dict(outcome.evidence_digests)
        if set(expected) != set(_EVIDENCE_FILES) or disk_digests.get(slot) != expected:
            raise IdentityError("工蜂证据在校验后发生变化")


_CONTAINER_ID_RE = re.compile(r"[a-f0-9]{12,64}", re.ASCII)
_SESSION_ID_RE = re.compile(r"[a-zA-Z0-9-]{1,100}", re.ASCII)


def _valid_container_id(value: Any) -> bool:
    return isinstance(value, str) and _CONTAINER_ID_RE.fullmatch(value) is not None


def _valid_session_id(value: Any) -> bool:
    return isinstance(value, str) and _SESSION_ID_RE.fullmatch(value) is not None


def _containers_distinct(containers: Sequence[str]) -> bool:
    ids = (container.lower() for container in containers)
    return not any(a.startswith(b) or b.startswith(a) for a, b in combinations(ids, 2))


def _merged_findings(outcomes: Sequence[ReviewOutcome]) -> tuple[GradedFinding, ...]:
    if any(o.verdict == "FAILED" for o in outcomes):
        raise PolicyProtocolError("发现者审阅失败")
    if tuple(o.model for o in outcomes) != MODELS or any(not _valid_session_id(o.session_id) for o in outcomes):
        raise PolicyProtocolError("发现者或 session 缺失或格式不符")
    if len({o.session_id for o in outcomes}) != len(outcomes):
        raise PolicyProtocolError("两独审复用了 session")
    containers = [o.container_id for o in outcomes if o.container_id is not None and _valid_container_id(o.container_id)]
    if len(containers) != len(outcomes) or not _containers_distinct(containers):
        raise PolicyProtocolError("发现者容器缺失、格式不符或两独审复用了容器")
    groups = []
    for outcome in outcomes:
        verdict = outcome.verdict
        if verdict not in ("PASS", "BLOCK"):
            raise PolicyProtocolError("发现者结论必须为 PASS 或 BLOCK")
        findings = parse_finder_findings(outcome.model, cast(Literal["PASS", "BLOCK"], verdict), outcome.findings)
        if bool(important_candidates(findings)) != (verdict == "BLOCK"):
            raise PolicyProtocolError("发现者的 VERDICT 与重要发现不一致")
        groups.append(findings)
    return merge_and_dedupe_findings(groups)


def _important_for_verifier(outcomes: Sequence[ReviewOutcome]) -> tuple[GradedFinding, ...]:
    try:
        return important_candidates(_merged_findings(outcomes))
    except PolicyProtocolError:
        return ()  # 协议无效时不派模型；裁决保留实际错误。


def _adjudicate_round(
    outcomes: Sequence[ReviewOutcome], verifier: ReviewOutcome | None,
) -> tuple[str, str, RoundDecision | None, str | None]:
    try:
        merged = _merged_findings(outcomes)
        important = important_candidates(merged)
        judgments = {}
        if important:
            if verifier is None or verifier.model != VERIFIER_MODEL or verifier.verdict != "VERIFIED":
                raise PolicyProtocolError("重要发现缺少有效的独立核实结论")
            if not _valid_session_id(verifier.session_id) or verifier.session_id in {o.session_id for o in outcomes}:
                raise PolicyProtocolError("核实器 session 缺失、格式不符或与发现者重复")
            if verifier.container_id is None or not _valid_container_id(verifier.container_id) or not _containers_distinct(
                [verifier.container_id, *(o.container_id for o in outcomes if o.container_id)]
            ):
                raise PolicyProtocolError("核实器容器缺失、格式不符或与发现者重复")
            judgments = parse_verifier_judgments([f.id for f in important], verifier.findings)
        elif verifier is not None:
            raise PolicyProtocolError("无重要发现却附有核实器回执")
        decision = evaluate_round(SINGLE_ROUND, merged, judgments)
        return decision.verdict, decision.state, decision, None
    except PolicyProtocolError as error:
        return "FAILED", "error", None, str(error)


def _saved_review_outcome(raw: Any) -> ReviewOutcome:
    """还原单个已保存的工蜂结论，不以默认值掩盖缺失字段。"""
    if not isinstance(raw, dict):
        raise ValueError("工蜂结论必须是对象")
    model, verdict, reason = raw["model"], raw["verdict"], raw["reason"]
    session, container, findings = raw["session_id"], raw["container_id"], raw["findings"]
    if (not all(isinstance(value, str) for value in (model, verdict, reason))
            or (session is not None and not _valid_session_id(session))
            or (container is not None and not _valid_container_id(container))
            or not isinstance(findings, list) or any(not isinstance(finding, str) for finding in findings)):
        raise ValueError("工蜂结论字段类型或格式不符")
    return ReviewOutcome(model, verdict, session, reason, tuple(findings), container)


def _saved_round_matches(saved: dict, expected_verdict: str, expected_state: str, graded_round: dict) -> bool:
    try:
        reviews, verifier = saved.get("reviews"), saved.get("verifier")
        if not isinstance(reviews, list):
            return False
        verdict, state, decision, failure = _adjudicate_round(
            [_saved_review_outcome(row) for row in reviews],
            None if verifier is None else _saved_review_outcome(verifier),
        )
        return (verdict == expected_verdict and state == expected_state and decision is not None and failure is None
                and serialize_graded_round(decision) == graded_round)
    except (ValueError, KeyError, TypeError, AttributeError):
        return False


def _round_evidence(outcomes: Sequence[ReviewOutcome], verifier: ReviewOutcome | None,
                    decision: RoundDecision | None, failure_reason: str | None,
                    worker_digests: dict[str, dict[str, str]] | None) -> dict[str, Any]:
    def record(outcome: ReviewOutcome) -> dict[str, Any]:
        return {"model": outcome.model, "verdict": outcome.verdict, "session_id": outcome.session_id,
                "reason": outcome.reason, "findings": list(outcome.findings), "container_id": outcome.container_id}

    return {"reviews": [record(o) for o in outcomes], "verifier": record(verifier) if verifier else None,
            "graded_round": serialize_graded_round(decision) if decision else None,
            **({"failure_reason": failure_reason} if failure_reason else {}),
            **({"worker_digests": worker_digests} if worker_digests is not None else {})}


def _reuse_graded_round(source: dict) -> dict[str, Any]:
    graded_round = normalize_graded_round(source.get("graded_round"), "PASS")
    if source.get("verifier") is not None or graded_round["verified"] != {}:
        raise PolicyProtocolError("带核实器结论的 PASS 不能沿用")
    return graded_round


def _reuse_outcome_has_dispatch_evidence(outcome: dict) -> bool:
    return (outcome.get("reviews") != [] or outcome.get("verifier") is not None
            or outcome.get("dispatched_slots", []) != [] or "worker_digests" in outcome)


def _reuse_dispatch_conflict(outcome: dict, folder: Path, target: ReviewTarget, checkout_root: Path) -> str | None:
    if _reuse_outcome_has_dispatch_evidence(outcome):
        return "沿用 PASS 记录存在工蜂派发或摘要证据"
    if any(entry.is_symlink() for entry in folder.iterdir() if entry.name != "effects"):
        return "沿用目录含符号链接"
    slots = dict.fromkeys([*ExternalReview._reviewers(folder), _verifier_slot()])
    if any(_worker_dispatched(folder / slot) for slot in slots):
        return "沿用目录存在已派发工蜂"
    if any(os.path.lexists(folder / slot / "prepare.json") for slot in slots):
        return "沿用目录存在准备记录"
    # 已退役槽位的 checkout 可能没有对应的工蜂目录。
    checkouts = _checkout_run_dir(checkout_root, target)
    try:
        if next(checkouts.iterdir(), None) is not None:
            return "沿用 run 已有审阅 checkout"
    except FileNotFoundError:
        pass
    return None


_REUSE_PATCH_FIELDS = ("head_sha", "base_sha", "merge_base_sha", "patch_id")


def _valid_reuse_admission(admission: Any, controller: str) -> TypeGuard[dict[str, Any]]:
    return (isinstance(admission, dict) and admission.get("controller_code_head") == controller
            and isinstance(image := admission.get("image_id"), str)
            and re.fullmatch(r"sha256:[a-f0-9]{64}", image) is not None
            and isinstance(contract := admission.get("isolation_contract"), str)
            and re.fullmatch(r"[a-f0-9]{64}", contract) is not None)


def _reused_from_matches_source(reused: Any, source_target: ReviewTarget, source_outcome: dict, *,
                                controller_code_head: str | None = None) -> bool:
    return (isinstance(reused, dict) and isinstance(old := source_outcome.get("target"), dict)
            and all(key in reused and key in source_outcome and reused[key] == source_outcome[key]
                    for key in ("run_id", "reviews", "publication"))
            and _matching_success_publication(source_target, reused["publication"], source_outcome["publication"], None)
            and all(key in reused and key in old and reused[key] == old[key] == getattr(source_target, key)
                    for key in _REUSE_PATCH_FIELDS)
            and (controller_code_head is None or _valid_reuse_admission(reused.get("admission"), controller_code_head)))


def _reuse_outcome(target: ReviewTarget, source: dict, admission: dict) -> dict[str, Any]:
    graded_round = _reuse_graded_round(source)
    old = source["target"]
    reused_from = {"run_id": source["run_id"], "reviews": source["reviews"],
                   "publication": source["publication"], "admission": admission,
                   **{k: old[k] for k in _REUSE_PATCH_FIELDS}}
    return {"run_id": target.run_id, "verdict": "PASS", "state": "success",
            "target": asdict(target), "reviews": [], "reused_from": reused_from,
            "verifier": None, "graded_round": graded_round}


def _message_blocks(text: str) -> bool:
    """最终消息是否为 BLOCK：能解析成结果对象就按 status 与 summary 首行判定（与 validate_review 同口径，
    说明里引用「VERDICT: BLOCK」不算）；解析不了才退回整段文本匹配（fail closed）。"""
    try:
        value = json.loads(unwrap_json_fence(text))
    except (ValueError, RecursionError):
        return re.search(r"VERDICT:\s*BLOCK", text) is not None
    if not isinstance(value, dict):
        return re.search(r"VERDICT:\s*BLOCK", text) is not None
    summary = value.get("summary")
    first = summary.splitlines()[:1] if isinstance(summary, str) else []
    return value.get("status") == "blocked" or first == ["VERDICT: BLOCK"]


def _read(path: Path) -> dict:
    if path.parent.resolve() != path.parent.absolute():
        raise IdentityError("宿主回执目录含符号链接")
    descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    return _read_json_record(descriptor)


def _read_json_record(descriptor: int) -> dict:
    try:
        info = os.fstat(descriptor)
        if not stat.S_ISREG(info.st_mode) or info.st_uid != os.getuid() or info.st_mode & 0o022:
            raise IdentityError("宿主回执文件类型、持有人或权限不符")
        with os.fdopen(descriptor, closefd=False) as stream:
            value = json.load(stream)
    except RecursionError as error:
        raise ValueError("宿主回执 JSON 嵌套过深") from error
    finally:
        os.close(descriptor)
    if not isinstance(value, dict):
        raise IdentityError("宿主回执不是对象")
    return value


@contextmanager
def _open_effects_directory(folder: Path, *, create: bool = False) -> Generator[int | None, None, None]:
    try:
        resolved = folder.resolve()
    except (OSError, RuntimeError) as error:
        raise EffectPending("run 目录含符号链接，须人工对账") from error
    if resolved != folder.absolute():
        raise EffectPending("run 目录含符号链接，须人工对账")
    effects = folder / "effects"
    flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    message = "effects 目录不能是符号链接、权限不符或非目录，须人工对账"
    dir_fd = None
    try:
        try:
            try:
                dir_fd = os.open(effects, flags)
            except FileNotFoundError:
                if create:
                    folder.mkdir(mode=0o700, parents=True, exist_ok=True)
                    try:
                        os.mkdir(effects, 0o700)
                    except FileExistsError:
                        pass
                    dir_fd = os.open(effects, flags)
            if dir_fd is not None:
                info = os.fstat(dir_fd)
                if not stat.S_ISDIR(info.st_mode) or info.st_uid != os.getuid() or info.st_mode & 0o022:
                    raise EffectPending(message)
        except OSError as error:
            raise EffectPending(message) from error
        yield dir_fd
    finally:
        if dir_fd is not None:
            os.close(dir_fd)


def _load_journal_file(dir_fd: int, effect: str) -> dict | None:
    try:
        try:
            descriptor = os.open(f"{effect}.json", os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=dir_fd)
        except FileNotFoundError:
            return None
        record = _read_json_record(descriptor)
        state = record.get("state")
        if not isinstance(state, str) or state not in _JOURNAL_STATES:
            raise ValueError("状态 journal 的 state 无效")
    except (OSError, ValueError, IdentityError) as error:
        raise EffectPending(f"状态 journal 不可读或不是常规文件（{effect}），须人工对账") from error
    return record


def _load_journal_record(folder: Path, effect: str) -> dict | None:
    with _open_effects_directory(folder) as dir_fd:
        return None if dir_fd is None else _load_journal_file(dir_fd, effect)


class _StatusJournal(Journal):
    def __init__(self, folder: Path):
        super().__init__(folder / "effects")

    def load(self, effect: str) -> dict[str, Any] | None:
        # converge 和人工对账重新读取时也走同一校验。
        return _load_journal_record(self.folder.parent, effect)

    def _save(self, effect: str, record: dict[str, Any]) -> None:
        name = f"{effect}.json"
        tmp = f"{name}.{uuid.uuid4().hex}.tmp"
        with _open_effects_directory(self.folder.parent, create=True) as dir_fd:
            assert dir_fd is not None
            try:
                fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600, dir_fd=dir_fd)
                try:
                    with os.fdopen(fd, "w") as stream:
                        if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode):
                            raise EffectPending("状态 journal 的临时文件不是常规文件，须人工对账")
                        os.fchmod(stream.fileno(), 0o600)
                        json.dump(record, stream, ensure_ascii=False, indent=2)
                        stream.write("\n")
                        stream.flush()
                        os.fsync(stream.fileno())
                    os.replace(tmp, name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
                finally:
                    try:
                        os.unlink(tmp, dir_fd=dir_fd)
                    except FileNotFoundError:
                        pass
            except (OSError, ValueError, RecursionError) as error:
                raise EffectPending(f"无法写入状态 journal（{effect}），须人工对账") from error

    def _restore(self, effect: str, previous: dict[str, Any] | None) -> None:
        if previous is not None:
            self._save(effect, previous)
            return
        with _open_effects_directory(self.folder.parent) as dir_fd:
            if dir_fd is not None:
                try:
                    os.unlink(f"{effect}.json", dir_fd=dir_fd)
                except FileNotFoundError:
                    pass
                except OSError as error:
                    raise EffectPending(f"无法撤销状态 journal（{effect}），须人工对账") from error


def _read_worker_record(path: Path) -> dict | None:
    try:
        return _read(path)
    except (OSError, ValueError, IdentityError):
        return None


def _matches_registered_outcome(folder: Path, target: ReviewTarget, outcome: dict) -> bool:
    return (isinstance(outcome, dict) and outcome.get("run_id") == target.run_id
            and _same_valid_target(outcome.get("target"), target) and folder == folder.parent / target.key
            and _same_valid_target(_read(folder / "target.json"), target)
            and _read(folder / "outcome.json") == outcome)


def _valid_id(value: Any) -> str | None:
    return value if isinstance(value, str) and bool(value) else None


def _ps_rows() -> list[tuple[int, int, str, str]]:
    out = subprocess.run(["ps", "-axww", "-o", "pid=,pgid=,stat=,command="], check=True, capture_output=True,
                         text=True, timeout=PS_TIMEOUT_SECONDS).stdout
    rows = []
    for line in out.splitlines():
        parts = line.split(None, 3)
        if len(parts) == 4:
            rows.append((int(parts[0]), int(parts[1]), parts[2], parts[3]))
    return rows


class _ProcessTableUnavailable(EffectPending):
    """进程表不可读时保留本轮 checkout，交由后续对账。"""


class _SourceObjectsMissing(IdentityError):
    """源对象不全时保留原裁决，补齐对象后重试。"""


def _checked_ps_rows() -> list[tuple[int, int, str, str]]:
    try:
        return _ps_rows()
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        raise _ProcessTableUnavailable("无法核查监督进程表，须人工对账") from error


def _receipt_matches_target(record: dict, target: ReviewTarget) -> bool:
    return all(key in record and type(record[key]) is type(expected := getattr(target, key))
               and record[key] == expected for key in _TARGET_RECEIPT_FIELDS)


def _dispatch_target_conflicts(record: dict, target: ReviewTarget, model: str) -> bool:
    return (("model" in record and (type(record["model"]) is not str or record["model"] != model))
            or any(key in record and (type(record[key]) is not type(expected := getattr(target, key))
                                      or record[key] != expected) for key in _TARGET_RECEIPT_FIELDS))


def _read_dispatch_records(worker: Path, launch: dict | None) -> tuple[dict, dict] | None:
    """缺失记录返回空对象；已有记录不可读、缺派发 ID 或 PID 无效时拒绝。"""
    if launch is None:
        if os.path.lexists(worker / "launch.json"):
            return None
        launch = {}
    elif _valid_id(launch.get("launch_id")) is None:
        return None
    process_path = worker / "process.json"
    if not os.path.lexists(process_path):
        return launch, {}
    process = _read_worker_record(process_path)
    if (process is None or type(pid := process.get("pid")) is not int or pid <= 0
            or _valid_id(process.get("launch_id")) is None):
        return None
    return launch, process


def _read_terminal_receipt(worker: Path, target: ReviewTarget, *, require_dispatch_binding: bool = False,
                           rows: list[tuple[int, int, str, str]] | None = None) -> dict | None:
    """读取本槽位的终态回执；生产路径要求回执绑定本次派发。"""
    receipt = _read_worker_record(worker / "receipt.json")
    if receipt is None:
        return None
    status, launch_id = receipt.get("status"), _valid_id(receipt.get("launch_id"))
    if not isinstance(status, str) or status not in _RECEIPT_TERMINAL_STATUSES:
        return None
    expected_model = _slot_model(worker.name)
    if launch_id is None or receipt.get("model") != expected_model or not _receipt_matches_target(receipt, target):
        return None
    records = _read_dispatch_records(worker, _read_worker_record(worker / "launch.json"))
    if records is None:
        return None
    launch, process = records
    launch_lid = _valid_id(launch.get("launch_id"))
    process_lid = _valid_id(process.get("launch_id"))
    if (launch_lid not in (None, launch_id) or process_lid not in (None, launch_id)
            or any(_dispatch_target_conflicts(record, target, expected_model) for record in (launch, process))):
        return None
    bound = (launch_lid is not None and launch.get("model") == expected_model) or process_lid is not None
    supervisor_path = worker / "supervisor.json"
    if os.path.lexists(supervisor_path):
        supervisor = _read_worker_record(supervisor_path)
        if (supervisor is None or supervisor.get("launch_id") != launch_id
                or supervisor.get("model") != expected_model or not _receipt_matches_target(supervisor, target)):
            return None
        bound = True
    if not bound and (require_dispatch_binding or supervisor_alive(worker, _checked_ps_rows() if rows is None else rows)):
        return None
    return receipt


def _read_unbound_launch_failure_receipt(worker: Path, receipt: Path) -> dict | None:
    """只识别监督尚未读入 launch、未取得锁时保存的失败回执。"""
    if any(os.path.lexists(worker / name) for name in ("supervisor.lock", "supervisor.json")):
        return None
    raw = _read_worker_record(receipt)
    if raw is None or any(key in raw for key in (
            "launch_id", "model", "volume", "container_id", *_TARGET_RECEIPT_FIELDS)):
        return None
    if (raw.get("status") == "failed" and raw.get("phase") == "launch" and raw.get("mode") == "review"
            and raw.get("sandbox") == "docker-read-only"
            and all(key in raw and raw[key] is None for key in ("exit_code", "session_id", "result"))
            and raw.get("turn_completed") is False and raw.get("container_closed") is True
            and type(pid := raw.get("process_pid")) is int and pid > 0
            and _valid_id(raw.get("failure_reason")) is not None):
        return raw
    return None


def _host_observed_exit(record: dict | None) -> bool:
    return (record is not None and record.get("status") == "failed"
            and (record.get("failure_reason") == "SupervisorExitedWithoutReceipt"
                 or record.get("host_observed_exit") is True))


def _recorded_supervisor_pids(worker: Path, target: ReviewTarget,
                              launch: dict | None) -> tuple[tuple[int, ...] | None, dict | None]:
    """返回已绑定 PID 和补记回执所需的派发身份。None 表示身份冲突或监督记录不可信，空元组表示无绑定 PID。"""
    dispatch = _read_dispatch_records(worker, launch)
    if dispatch is None:
        return None, None
    launch, process = dispatch
    supervisor_path = worker / "supervisor.json"
    supervisor_present = os.path.lexists(supervisor_path)
    supervisor = _read_worker_record(supervisor_path) if supervisor_present else {}
    if supervisor is None:
        return None, None
    model = _slot_model(worker.name)
    records = (launch, process, supervisor)
    if any(_dispatch_target_conflicts(record, target, model) for record in records):
        return None, None
    launch_lid, process_lid, supervisor_lid = (_valid_id(record.get("launch_id")) for record in records)
    if len({lid for lid in (launch_lid, process_lid, supervisor_lid) if lid is not None}) > 1:
        return None, None
    pid, supervisor_pid = process.get("pid"), supervisor.get("process_pid")
    bound_pids: list[int] = []
    binding_extra = None
    if type(pid) is int and pid > 0 and process_lid is not None:
        bound_pids.append(pid)
        binding_extra = {"launch_id": process_lid, "model": model}
    if supervisor_present:
        if (type(supervisor_pid) is not int or supervisor_pid <= 0 or supervisor_lid is None
                or supervisor.get("model") != model or not _receipt_matches_target(supervisor, target)):
            return None, None
        bound_pids.append(supervisor_pid)
        binding_extra = {"launch_id": supervisor_lid, "model": model}
    return tuple(dict.fromkeys(bound_pids)), binding_extra


def _read_registered_target(folder: Path) -> ReviewTarget:
    try:
        target = _target_from_record(_read(folder / "target.json"))
    except (OSError, ValueError, RuntimeError) as error:
        raise IdentityError("无法读取冻结目标登记") from error
    if (target is not None and _valid_target_contract(target) and target.repository_id == REPOSITORY_ID
            and folder.name == target.key):
        return target
    raise IdentityError("冻结目标登记字段无效或与目录不符")


def _read_valid_registered_target(folder: Path) -> ReviewTarget | None:
    try:
        return _read_registered_target(folder)
    except IdentityError:
        return None


def _reaper_supervisor_state(worker: Path, launch: dict, live_pids: Collection[int]) -> Literal[
        "dead", "live", "supervisor_identity_conflict", "supervisor_state_unknown"]:
    if worker.resolve() != worker.absolute():
        return "supervisor_state_unknown"
    target = _read_valid_registered_target(worker.parent)
    if target is None:
        return "supervisor_state_unknown"
    pids, _ = _recorded_supervisor_pids(worker, target, launch)
    if pids is None:
        return "supervisor_identity_conflict"
    if any(pid in live_pids for pid in pids):
        return "live"
    return "dead" if pids else "supervisor_state_unknown"


@contextmanager
def _open_evidence_directory(worker: Path) -> Generator[int, None, None]:
    directory = os.open(worker, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    try:
        yield directory
    finally:
        os.close(directory)


@contextmanager
def _open_supervisor_log(worker: Path) -> Generator[BinaryIO, None, None]:
    with _open_evidence_directory(worker) as directory:
        fd = os.open("supervisor.log", os.O_WRONLY | os.O_APPEND | os.O_CREAT | os.O_NOFOLLOW | os.O_NONBLOCK,
                     0o600, dir_fd=directory)
    try:
        if not stat.S_ISREG(os.fstat(fd).st_mode):
            raise IdentityError("监督日志必须是常规文件")
        fcntl.fcntl(fd, fcntl.F_SETFL, fcntl.fcntl(fd, fcntl.F_GETFL) & ~os.O_NONBLOCK)
        log = os.fdopen(fd, "ab")
    except BaseException:
        os.close(fd)
        raise
    with log:
        yield log


def _read_evidence_file(dir_fd: int, name: str) -> bytes:
    fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=dir_fd)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        if not stat.S_ISREG(info.st_mode):
            raise IdentityError("工蜂证据必须是常规文件")
        if name in ("launch.json", "receipt.json") and (info.st_uid != os.getuid() or info.st_mode & 0o022):
            raise IdentityError("宿主回执持有人或权限不符")
        return stream.read()


def _evidence_digest(raw: bytes) -> str:
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def _save(path: Path, value: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    # mkstemp 独占创建 0600 文件，不会打开预置的同名文件或符号链接。
    fd, tmp = tempfile.mkstemp(dir=path.parent, prefix=f".{path.name}.")
    try:
        with os.fdopen(fd, "w") as stream:
            json.dump(value, stream, ensure_ascii=False, indent=2)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(tmp, path)
    finally:
        Path(tmp).unlink(missing_ok=True)


@contextmanager
def _lock(folder: Path, *, create: bool = True):
    if create:
        folder.mkdir(parents=True, exist_ok=True, mode=0o700)
    if folder.is_symlink() or folder.resolve() != folder.absolute():
        raise IdentityError("宿主状态目录不能经过符号链接")
    info = folder.stat()
    if info.st_uid != os.getuid() or info.st_mode & 0o077:
        raise IdentityError("宿主状态目录必须归当前用户且权限为 0700")
    fd = os.open(folder / "owner.lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
    try:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise EffectPending("已有宿主控制进程持锁") from None
        yield
    finally:
        os.close(fd)


@dataclass(frozen=True)
class HeadOwnership:
    path: Path

    def owner(self) -> dict | None:
        return _read(self.path) if os.path.lexists(self.path) else None

    def take(self, run_id: str, target: dict) -> None:
        _save(self.path, {"run_id": run_id, "target": target})


@contextmanager
def head_status(locks: Path, repository_id: int, head_sha: str) -> Generator[HeadOwnership, None, None]:
    folder = locks / f"r{repository_id}-{head_sha}"
    with _lock(folder):
        yield HeadOwnership(folder / "publisher.json")


def latest_status(gateway: RepoGateway, sha: str) -> dict | None:
    """GitHub 返回最新在前。"""
    return next((s for s in gateway.statuses(sha) if s.get("context") == CONTEXT), None)


def git_environment() -> dict[str, str]:
    env = {k: os.environ[k] for k in ("PATH", "LANG", "LC_ALL", "TMPDIR") if k in os.environ}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, GIT_TERMINAL_PROMPT="0",
               GIT_OPTIONAL_LOCKS="0", GIT_NO_REPLACE_OBJECTS="1", GIT_NO_LAZY_FETCH="1")
    return env


def _git(root: Path, *args: str, data: bytes | None = None, timeout: float | None = None,
         stdin: BinaryIO | None = None, stdout: BinaryIO | None = None) -> bytes:
    done = subprocess.run(["git", "-c", "core.hooksPath=/dev/null", "-c", "core.fsmonitor=false",
                           "-C", str(root), *args], env=git_environment(), input=data, stdin=stdin,
                          stdout=subprocess.PIPE if stdout is None else stdout, stderr=subprocess.PIPE,
                          check=True, timeout=timeout)
    return done.stdout if stdout is None else b""


def check_controller(expected: str | None = None, *, timeout: float | None = None) -> str:
    """正在执行的 controller 代码身份：本模块所在仓库的 HEAD，且 .sandcastle 干净。不可由参数替换。"""
    head = _git(SOURCE_REPO, "rev-parse", "HEAD", timeout=timeout).decode().strip()
    if _git(SOURCE_REPO, "status", "--porcelain", "--", ".sandcastle", timeout=timeout).strip():
        raise IdentityError("controller .sandcastle 有未提交改动")
    if expected is not None and head != expected:
        raise IdentityError("controller 代码 head 已漂移")
    return head


def load_target(gateway: RepoGateway, pr_number: int) -> dict[str, Any]:
    if type(pr_number) is not int or pr_number <= 0:
        raise ValueError("PR 号必须是正整数")
    return parse_target(gateway, gateway.get_pr(pr_number), pr_number)


def parse_target(gateway: RepoGateway, pr: dict[str, Any], pr_number: int) -> dict[str, Any]:
    """从已读到的 PR 内容得出冻结目标；这里的不符是内容漂移，与读取时的认证或传输故障分开。"""
    try:
        base, head = pr["base"], pr["head"]
        repository_id = gateway.client.identity.repository_id
        if pr["number"] != pr_number or pr["state"] != "open":
            raise IdentityError("PR 必须仍然 open 且号码相符")
        if base["repo"]["id"] != repository_id or base["ref"] != "main":
            raise IdentityError("PR 目标必须是本仓库 main")
        if head["repo"]["id"] != repository_id:
            raise IdentityError("unsupported_head_repository")
        if type(pr["draft"]) is not bool or not all(isinstance(x, str) and x for x in (base["ref"], head["ref"])):
            raise IdentityError("PR 字段不完整")
        return dict(repository_id=repository_id, pr_number=pr_number,
                    base_repository_id=repository_id, base_ref=base["ref"], base_sha=str(parse_sha(base["sha"])),
                    head_repository_id=repository_id, head_ref=head["ref"], head_sha=str(parse_sha(head["sha"])))
    except (KeyError, TypeError, ValueError):
        raise IdentityError("PR 身份、分支或 SHA 字段不完整") from None


def _patch_metadata(source: Path, merge_base: str, head: str, timeout: float | None) -> tuple[bytes, str]:
    # plumbing：不受 diff.ignoreSubmodules、diff.orderFile 等本地配置影响。
    raw = _git(source, "diff-tree", "-r", "--raw", "-z", "--no-renames", "--no-abbrev",
               merge_base, head, timeout=timeout)
    return raw, "sha256:" + hashlib.sha256(raw).hexdigest()


def patch_identity(source: Path, merge_base: str, head: str, *, timeout: float | None = None) -> str:
    return _patch_metadata(source, merge_base, head, timeout)[1]


def _patch_identity_and_check_blobs(source: Path, merge_base: str, head: str, *,
                                    timeout: float | None = None) -> str:
    """按改动清单批量检查对象类型，不读取 blob 内容。"""
    raw, identity = _patch_metadata(source, merge_base, head, timeout)
    fields = iter(raw.split(b"\0")[:-1])
    blobs = set()
    for entry, _ in zip(fields, fields, strict=True):
        old_mode, new_mode, old_oid, new_oid, _ = entry[1:].split()
        for mode, oid in ((old_mode, old_oid), (new_mode, new_oid)):
            if mode != b"160000" and oid != b"0" * 40:
                blobs.add(oid)
    if blobs:
        types = _git(source, "cat-file", "--batch-check=%(objecttype)",
                     data=b"\n".join(blobs) + b"\n", timeout=timeout).splitlines()
        if types != [b"blob"] * len(blobs):
            raise _SourceObjectsMissing("needs_source_sync")
    return identity


def _snapshot_tip_objects(source: Path, base: str, merge_base: str, head: str, *,
                          timeout: float | None = None) -> set[bytes]:
    return set(_git(source, "rev-list", "--objects", "--no-object-names", "--no-walk",
                    base, head, merge_base, timeout=timeout).splitlines())


def _check_snapshot_objects(source: Path, base: str, merge_base: str, head: str, *,
                            timeout: float | None = None) -> None:
    """巡检只核实建快照所需的本地对象类型，不读取 blob 内容。"""
    try:
        tips = _snapshot_tip_objects(source, base, merge_base, head, timeout=timeout)
        with tempfile.TemporaryFile() as ids, tempfile.TemporaryFile() as types:
            # rev-list 已去重，且其历史含三个快照提交；历史和类型输出走临时文件，内存只随快照大小增长。
            tips.difference_update(sha.encode() for sha in (base, merge_base, head))
            _git(source, "rev-list", base, head, stdout=ids, timeout=timeout)
            ids.seek(0)
            expected = sum(1 for _ in ids) + len(tips)
            if not expected:
                raise _SourceObjectsMissing("needs_source_sync")
            ids.writelines(oid + b"\n" for oid in tips)
            ids.seek(0)
            _git(source, "cat-file", "--batch-check=%(objecttype)", stdin=ids, stdout=types, timeout=timeout)
            types.seek(0)
            actual = 0
            for kind in types:
                if kind not in (b"commit\n", b"tree\n", b"blob\n", b"tag\n"):
                    raise _SourceObjectsMissing("needs_source_sync")
                actual += 1
            if actual != expected:
                raise _SourceObjectsMissing("needs_source_sync")
    except subprocess.CalledProcessError:
        raise _SourceObjectsMissing("needs_source_sync") from None


def snapshot_plan(source: Path, target: ReviewTarget) -> tuple[bytes, int]:
    """单份审阅快照的对象清单与所需字节：对象未压缩大小 + head 文件大小 + SPACE_RESERVE。"""
    try:
        for sha in (target.base_sha, target.head_sha, target.merge_base_sha):
            _git(source, "cat-file", "-e", f"{sha}^{{commit}}")
        objects = _snapshot_tip_objects(source, target.base_sha, target.merge_base_sha, target.head_sha)
        # merge-base 需要祖先 commit，不需要祖先版本的树和 blob。
        objects.update(_git(source, "rev-list", target.base_sha, target.head_sha).splitlines())
        if not objects:
            raise _SourceObjectsMissing("needs_source_sync")
        object_ids = b"\n".join(sorted(objects)) + b"\n"
        sizes = _git(source, "cat-file", "--batch-check=%(objectsize)", data=object_ids).splitlines()
        head_files = _git(source, "ls-tree", "-rl", target.head_sha).splitlines()
    except subprocess.CalledProcessError:
        raise _SourceObjectsMissing("needs_source_sync") from None
    if len(sizes) != object_ids.count(b"\n") or any(not size.isdigit() for size in sizes):
        raise _SourceObjectsMissing("needs_source_sync")
    worktree_bytes = 0
    for line in head_files:
        fields = line.split(b"\t", 1)[0].split()
        if fields[1] == b"blob":
            if not fields[-1].isdigit():
                raise _SourceObjectsMissing("needs_source_sync")
            worktree_bytes += int(fields[-1])
    return object_ids, sum(int(size) for size in sizes) + worktree_bytes + SPACE_RESERVE


def _changed_files(source: Path, target: ReviewTarget) -> tuple[str, ...]:
    try:
        raw = _git(source, "diff-tree", "-r", "-M", "--name-only", "-z", target.merge_base_sha, target.head_sha)
    except subprocess.CalledProcessError:
        raise _SourceObjectsMissing("needs_source_sync") from None
    return tuple(name.decode() for name in raw.split(b"\0") if name)


def prepare_review(target: ReviewTarget, source: Path, checkout: Path, *, prompt: str | None = None) -> FrozenReviewInput:
    if os.path.lexists(checkout):
        raise IdentityError("review checkout 已存在，不覆盖旧证据")
    object_ids, required = snapshot_plan(source, target)
    checkout.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    free = shutil.disk_usage(checkout.parent).free
    if free < required:
        raise IdentityError(f"空间不足：快照需要 {required} bytes，可用 {free} bytes；未启动模型")
    checkout.mkdir(mode=0o700)
    _git(checkout, "init", "-q", "--template=", "-b", "review")
    with tempfile.TemporaryFile(dir=checkout.parent) as ids:
        ids.write(object_ids)
        ids.seek(0)
        with subprocess.Popen(["git", "-C", str(source), "pack-objects", "--stdout"],
                              env=git_environment(), stdin=ids, stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL) as pack:
            assert pack.stdout is not None
            try:
                indexed = subprocess.run(["git", "-C", str(checkout), "index-pack", "--stdin"],
                                         env=git_environment(), stdin=pack.stdout, capture_output=True)
            finally:
                pack.stdout.close()
            if pack.wait() != 0 or indexed.returncode != 0:
                raise _SourceObjectsMissing("needs_source_sync：审阅快照对象不完整")
    _git(checkout, "checkout", "-q", "--detach", target.head_sha)
    if (checkout / ".codex" / "config.toml").exists():
        raise IdentityError("候选含项目 .codex/config.toml，不能加载其工具或权限配置")
    merge_base = _git(checkout, "merge-base", target.base_sha, target.head_sha).decode().strip()
    if merge_base != target.merge_base_sha:
        raise IdentityError("merge-base 不符")
    names = _changed_files(source, target)
    return FrozenReviewInput(checkout, names, review_prompt(target, names) if prompt is None else prompt)


def _review_worker_env(extra: tuple[str, ...] = ()) -> dict[str, str]:
    env = {k: os.environ[k] for k in (*REVIEW_WORKER_ENV, *extra) if k in os.environ}
    if "SANDCASTLE_CONFIG_FILE" in env and not Path(env["SANDCASTLE_CONFIG_FILE"]).is_absolute():
        raise IdentityError("SANDCASTLE_CONFIG_FILE 必须为绝对路径")
    return env


def docker_cli(args: list[str]) -> subprocess.CompletedProcess:
    """跑一条 docker 命令；docker 不可用或超时记 returncode=125，不抛错。"""
    env = {k: os.environ[k] for k in DOCKER_ENV if k in os.environ}
    try:
        return subprocess.run(["docker", *args], env=env, capture_output=True, text=True, timeout=120)
    except (OSError, subprocess.TimeoutExpired):
        return subprocess.CompletedProcess(["docker", *args], 125, "", "docker unavailable")


def review_prompt(target: ReviewTarget, names: tuple[str, ...]) -> str:
    return PROMPT.format(pr=target.pr_number, base=target.base_sha, merge_base=target.merge_base_sha,
                         head=target.head_sha, names=json.dumps(names, ensure_ascii=False))


def unwrap_json_fence(text: str) -> str:
    """与 codex-child.ts unwrapJsonFence 同一规则：只剥整段一个 ```json 围栏，围栏外有其他文字原样返回。"""
    fenced = re.fullmatch(r"```(?:json)?[ \t]*\r?\n(.*?)\r?\n```", text.strip(), re.DOTALL)
    return fenced[1] if fenced else text


def frozen_patch(source: Path, target: ReviewTarget) -> FrozenPatch:
    """controller 自己从对象库取冻结补丁（不跑审查员的命令）：关掉外部 diff 与 textconv，固定 a/ b/ 前缀。"""
    diff = _git(source, "diff", "--no-ext-diff", "--no-textconv", "--no-color", "-U0", "--src-prefix=a/",
                "--dst-prefix=b/", target.merge_base_sha, target.head_sha)
    return FrozenPatch.from_diff(target.head_sha, target.merge_base_sha, target.base_sha,
                                 diff.decode(errors="replace"))


def _require_frozen_patch(source: Path, target: ReviewTarget) -> FrozenPatch:
    try:
        return frozen_patch(source, target)
    except subprocess.CalledProcessError:
        raise _SourceObjectsMissing("needs_source_sync") from None


def _jsonl_lines(raw: bytes) -> list[str]:
    return [line for line in io.StringIO(raw.decode(), newline=None) if line.strip()]


def validate_review(target: ReviewTarget, launch: dict, receipt: dict, folder: Path, source: Path, *,
                    role: ReviewRole = "finder", patch: FrozenPatch | None = None,
                    raise_missing: bool = False) -> ReviewOutcome:
    model = VERIFIER_MODEL if role == "verifier" else ""

    def failed(reason: str) -> ReviewOutcome:
        return ReviewOutcome(model, "FAILED", None, reason)

    try:
        launch_model = _valid_id(launch.get("model"))
        launch_id = _valid_id(launch.get("launch_id"))
        if launch_model is None:
            return failed("缺日志、解析失败或日志不符")
        model = launch_model
        if (launch_id is None or receipt.get("launch_id") != launch_id
                or receipt.get("model") != model or not _receipt_matches_target(receipt, target)):
            return failed("监督回执与本次 launch intent 不符")
        if role == "verifier" and (model != VERIFIER_MODEL or not _verifier_is_independent()):
            return failed("核实器模型不符或不是异家族")
        if role == "finder" and _graded_contract(target):
            if model not in MODELS or launch.get("prompt") != review_prompt(target, _changed_files(source, target)):
                return failed("发现者模型或派发提示词与当前合同不符")
        image_id, container_id = receipt.get("image_id"), receipt.get("container_id")
        if (receipt.get("status") != "completed" or receipt.get("mode") != "review"
                or receipt.get("sandbox") != "docker-read-only" or receipt.get("exit_code") != 0
                or not receipt.get("turn_completed")
                or not isinstance(image_id, str) or not re.fullmatch(r"sha256:[a-f0-9]{64}", image_id)
                or not _valid_container_id(container_id)):
            details = ", ".join(f"{key}={value}" for key in ("failure_code", "failure_reason")
                                if isinstance(value := receipt.get(key), str) and value)
            details.encode("utf-8")
            return failed("监督失败、取消或证据不完整" + (f"（{details}）" if details else ""))
        for phase in ("before", "after"):
            snapshot = receipt.get(phase) or {}
            if (snapshot.get("head") != target.head_sha or snapshot.get("status") != ""
                    or snapshot.get("branch") != "HEAD"):
                return failed("review checkout 发生漂移或写入")
        fs = receipt.get("filesystem") or {}
        if (fs.get("source_write") != "EROFS" or fs.get("git_write") != "EROFS"
                or fs.get("host_read") not in ("ENOENT", "EACCES")
                or fs.get("state_write") not in ("ENOENT", "EACCES", "EROFS")):
            return failed("文件隔离物理探针缺失或未通过")
        session = receipt.get("session_id")
        if not _valid_session_id(session):
            return failed("缺少独立 session")
        with _open_evidence_directory(folder) as directory:
            session_raw = _read_evidence_file(directory, "session.jsonl")
            events_raw = _read_evidence_file(directory, "events.jsonl")
        with io.TextIOWrapper(io.BytesIO(session_raw), encoding="utf-8") as stream:
            first = json.loads(stream.readline())
        if first.get("type") != "session_meta" or first.get("payload", {}).get("id") != session:
            return failed("session 日志与 stdout 身份不符")
        events = [json.loads(line) for line in _jsonl_lines(events_raw)]
        turn_completed = False
        final_text = None
        patch_read = False
        patch_evidence = frozen_patch(source, target) if patch is None else patch
        for event in events:
            kind = event.get("type")
            if kind == "error":
                reconnect = re.fullmatch(
                    r"Reconnecting\.\.\. ([1-9]\d*)/([1-9]\d*) \([^\r\n]+\)",  # 原因可为限流、401 等（#1913 run f19adb21）
                    event.get("message", ""), re.ASCII)
                if not reconnect or int(reconnect[1]) > int(reconnect[2]):
                    return failed("stdout 有失败终态")
                turn_completed, final_text = False, None
            elif kind in ("turn.failed", "turn.cancelled"):
                return failed("stdout 有失败终态")
            elif kind == "turn.completed":
                turn_completed = True
            elif kind == "item.completed" and event.get("item", {}).get("type") == "agent_message":
                text = event["item"].get("text")
                final_text = text if isinstance(text, str) else None  # 非字符串最终消息不可比对，按不符失败
            elif kind == "item.completed" and event.get("item", {}).get("type") == "command_execution":
                item = event["item"]
                command, output = item.get("command"), item.get("aggregated_output")
                if (item.get("status") == "completed" and item.get("exit_code") == 0
                        and isinstance(command, str) and isinstance(output, str)):
                    patch_read = patch_read or reads_candidate_patch(command, output, patch_evidence)
        if not turn_completed:
            return failed("stdout 缺少重连后 turn.completed")
        sessions = {e.get("thread_id") for e in events if e.get("type") == "thread.started"}
        if sessions != {session}:
            return failed("stdout session 不符")
        # #1968：两种角色共用取证门。只读 git diff 或 git show 须指向冻结候选并输出真实补丁行，
        # 防零调用编造与外部 diff/textconv 伪造。不从自然语言发现静态判断涉事文件是否已读；
        # 执行层的专用补丁读取工具见 #1971。
        if not patch_read:
            if role == "verifier":
                return failed("核实器未读取冻结候选补丁（无成功的 git diff/show 指名 head 并在输出里出现冻结补丁内容），核实结论不采信")
            return failed("审查员未读取冻结候选补丁（无成功的 git diff/show 指名 head 并在输出里出现冻结补丁内容），"
                          "PASS/BLOCK 均不采信")
        output = receipt["result"]
        if final_text is None or json.loads(unwrap_json_fence(final_text)) != output:
            return failed("结果与监督 stdout 不符")
        if (not isinstance(output, dict) or set(output) != {"status", "summary", "findings", "validation"}
                or not isinstance(output["summary"], str)
                or not all(isinstance(output[k], list) and all(isinstance(x, str) for x in output[k])
                           for k in ("findings", "validation"))):
            return failed("结果不符合协议")
        # JSON 允许孤立代理码点，UTF-8 的 outcome.json 不允许。
        for value in (output["summary"], *output["findings"], *output["validation"]):
            value.encode("utf-8")
        line, findings = output["summary"].splitlines()[0], tuple(output["findings"])
        evidence_digests = (("session.jsonl", _evidence_digest(session_raw)), ("events.jsonl", _evidence_digest(events_raw)))
        if role == "verifier":
            if output["status"] == "completed" and line == "VERDICT: VERIFIED":
                return ReviewOutcome(model, "VERIFIED", session, output["summary"], findings, container_id, evidence_digests)
            return failed("核实未完成或 VERDICT 不符")
        if output["status"] == "completed" and line == "VERDICT: PASS":
            return ReviewOutcome(model, "PASS", session, output["summary"], findings, container_id, evidence_digests)
        if line == "VERDICT: BLOCK" and (output["status"] == "blocked"
                or (not _graded_contract(target) and output["status"] == "completed")):
            return ReviewOutcome(model, "BLOCK", session, output["summary"], findings, container_id, evidence_digests)
        return failed("审阅未完成或 VERDICT 不符")
    except _SourceObjectsMissing:
        raise  # 文件清单读不到是源对象问题，不能归咎于已派发工蜂。
    except subprocess.CalledProcessError:
        if patch is not None or raise_missing:
            raise _SourceObjectsMissing("needs_source_sync") from None
        # 直接校验（含旧契约恢复）保留取不到冻结补丁时的 FAILED 语义。
        return failed("取不出冻结候选补丁，无法核验审查员是否读取")
    except (OSError, KeyError, ValueError, RecursionError, TypeError, IndexError, AttributeError, IdentityError):
        return failed("缺日志、解析失败或日志不符")


def _status_binding(target: ReviewTarget) -> str:
    return f"run={target.run_id} b={target.base_sha[:12]} h={target.head_sha[:12]}"


def _status_description(target: ReviewTarget, state: str, reused_from: str | None = None) -> str:
    description = f"{_status_binding(target)} {state}"
    if reused_from:
        description += f" reuse={reused_from} p={target.patch_id[7:19]}"
    return description


def _publication_id(target: ReviewTarget, result: Any, state: str, description: str) -> int | None:
    if (not isinstance(result, dict) or type(result.get("id")) is not int or result["id"] <= 0
            or result.get("sha") != target.head_sha or result.get("state") != state
            or result.get("description") != description):
        return None
    return result["id"]


def _success_publication_id(target: ReviewTarget, result: Any, description: str) -> int | None:
    return _publication_id(target, result, "success", description)


def _matching_success_publication(target: ReviewTarget, publication: Any, recorded: Any,
                                  reused_from: str | None) -> bool:
    description = _status_description(target, "success", reused_from)
    published_id = _success_publication_id(target, publication, description)
    return published_id is not None and published_id == _success_publication_id(target, recorded, description)


def _has_valid_reuse_source_journal(folder: Path, target: ReviewTarget, saved: dict,
                                    reused_from: str | None = None) -> bool:
    """沿用历史只认唯一已发送的 success，其 done 回执须与裁决里的发布记录相符。"""
    try:
        if _sent_terminal_states(folder) != ["success"]:
            return False
        journal = _load_journal_record(folder, "status-success")
    except EffectPending:
        return False
    return (journal is not None and journal["state"] == "done"
            and _matching_success_publication(target, saved.get("publication"), journal.get("result"), reused_from))


def _head_owner_registered_at(owner: dict, target: ReviewTarget) -> int:
    """独审和执行器共用发布权文件，各按原有登记格式验明。"""
    raw = owner.get("target")
    run_id = owner.get("run_id")
    if not isinstance(raw, dict) or not isinstance(run_id, str) or not run_id:
        raise EffectPending("head 发布权记录损坏，无法确认登记先后，须人工对账")
    owner_target = _target_from_record(raw)
    review_owner = (owner_target is not None and owner_target.run_id == run_id
                    and owner_target.repository_id == target.repository_id and owner_target.head_sha == target.head_sha)
    executor_owner = (raw.keys() == {"ticket", "head_sha", "registered_at_ns"}
                      and type(raw["ticket"]) is int and raw["ticket"] > 0 and raw["head_sha"] == target.head_sha)
    registered = raw.get("registered_at_ns")
    if not (review_owner or executor_owner) or type(registered) is not int or registered <= 0:
        raise EffectPending("head 发布权记录损坏，无法确认登记先后，须人工对账")
    return registered


class StatusPublisher:
    def __init__(self, gateway: RepoGateway, target: ReviewTarget, folder: Path, locks: Path,
                 controller: str | None = None, *, checkout_root: Path = CHECKOUT_ROOT):
        """controller：发布者（正在执行的代码）应有的身份，默认就是本 run 登记时的 controller；
        受管迁移由新部署补发旧 run 时，传入已准入的当前 controller。"""
        self.gateway, self.target, self.folder, self.locks = gateway, target, folder, locks
        self.controller = controller or target.controller_code_head
        self.checkout_root = checkout_root

    def check_current(self) -> None:
        try:
            check_controller(self.controller)
        except IdentityError as error:
            raise Stale(str(error)) from error
        try:
            pr = self.gateway.get_pr(self.target.pr_number)
        except IdentityError as error:
            # 按出处分类：向 GitHub/App 读取 PR 时的任何失败（认证、token 刷新、安装、传输）都不是漂移。
            raise EffectPending(f"{error}；读取 PR 失败，未判定漂移，恢复后用同一 attempt 重跑以重验并补发") from error
        try:
            current = parse_target(self.gateway, pr, self.target.pr_number)
        except IdentityError as error:
            raise Stale(str(error)) from error
        if any(getattr(self.target, key) != value for key, value in current.items()):
            raise Stale("PR base、head 或目标已漂移")

    def _description(self, state: str, reused_from: str | None) -> str:
        return _status_description(self.target, state, reused_from)

    def _latest_app_status(self) -> dict | None:
        sha = self.target.head_sha
        return next((s for s in self.gateway.statuses(sha)
                     if s.get("context") == CONTEXT and isinstance(creator := s.get("creator"), dict)
                     and creator.get("login") == self.gateway.bot and creator.get("type") == "Bot"
                     and s.get("sha", sha) == sha), None)

    def _probe_status(self, state: str | None, reused_from: str | None) -> tuple[dict | None, dict | None]:
        sha = self.target.head_sha
        latest = self._latest_app_status()
        if latest is None:
            return None, None
        latest_state, description = latest.get("state"), latest.get("description")
        if not isinstance(latest_state, str) or not isinstance(description, str):
            return None, None
        exact = state is not None and latest_state == state and description == self._description(state, reused_from)
        prefix = _status_binding(self.target)
        terminal = latest_state in _TERMINAL_VERDICTS and (
            description == prefix or description.startswith(prefix + " "))
        if not (exact or terminal):
            return None, None
        latest_id = latest.get("id")
        if type(latest_id) is not int or latest_id <= 0:
            raise EffectPending("远端本 run 状态缺少有效正整数 ID，无法认领，须人工对账")
        result = {"id": latest_id, "sha": sha, "state": latest_state, "description": description}
        return result if exact else None, result if terminal else None

    def _probe_latest(self, state: str, reused_from: str | None = None) -> tuple[dict | None, dict | None]:
        """一次读回同时匹配所求状态和绑定本 run 的任意终态。"""
        return self._probe_status(state, reused_from)

    def probe_run_terminal(self) -> dict | None:
        """只读核对当前生效的终态是否绑定本 run。"""
        return self._probe_status(None, None)[1]

    def probe_published(self, state: str, reused_from: str | None = None) -> dict | None:
        """只读核对冻结 head 上当前生效的本 run 状态。"""
        return self._probe_latest(state, reused_from)[0]

    def _check_reconciled_conflict(self, remote_state: str) -> None:
        record = _load_journal_record(self.folder, f"status-{remote_state}")
        if record is not None and record["state"] == "reconciled_not_applied":
            raise EffectPending("远端本 run 终态已生效，与本地未生效对账记录冲突，须人工对账")

    def _check_outcome_identity(self, saved: dict) -> None:
        if saved.get("run_id") == self.target.run_id and _same_valid_target(saved.get("target"), self.target):
            return
        raise EffectPending("outcome 与当前 run 不符，须人工对账，不发送新终态")

    def _check_outcome_matches_terminal(self, saved: dict, terminal_state: str) -> None:
        expected_verdict = _TERMINAL_VERDICTS[terminal_state]
        verdict = saved.get("verdict")
        if verdict == "STALE":
            verdict = saved.get("stale_from_verdict")
        if ("state" in saved and saved["state"] != terminal_state) or verdict not in (None, expected_verdict):
            raise EffectPending("本 run 终态与 outcome 不符，须人工对账，不发送新终态")
        reused = "reused_from" in saved
        if reused:
            try:
                conflict = _reuse_dispatch_conflict(saved, self.folder, self.target, self.checkout_root)
            except (OSError, ValueError, RuntimeError) as error:
                raise EffectPending("沿用 PASS 的派发证据无法核查，须人工对账") from error
            if conflict:
                raise EffectPending(f"{conflict}，须人工对账")
        graded_round = saved.get("graded_round")
        current = _graded_contract(self.target)
        try:
            if graded_round is not None:
                if expected_verdict not in ("PASS", "BLOCK"):
                    raise PolicyProtocolError("非 PASS/BLOCK 终态不能有分级裁决明细")
                normalized = normalize_graded_round(graded_round, expected_verdict)
                if reused and (expected_verdict != "PASS" or normalized["verified"] != {}):
                    raise PolicyProtocolError("沿用只能是无核实结论的 PASS")
                if current and not reused and not _saved_round_matches(saved, expected_verdict, terminal_state, normalized):
                    raise PolicyProtocolError("工蜂结论与分级裁决不一致")
            elif expected_verdict in ("PASS", "BLOCK") and ("graded_round" in saved or current):
                raise PolicyProtocolError("PASS/BLOCK 缺少分级裁决明细")
        except PolicyProtocolError as error:
            raise EffectPending("本 run 终态与 graded_round 明细不符，须人工对账，不发送新终态") from error

    def _check_publication_matches(self, publication: Any, remote: dict | None,
                                   state: str, reused_from: str | None) -> None:
        if publication is None:
            return
        if (_publication_id(self.target, publication, state, self._description(state, reused_from)) is None
                or (remote is not None and (
                    type(remote.get("id")) is not int or remote["id"] != publication["id"]
                    or remote.get("sha", self.target.head_sha) != publication["sha"]
                    or remote.get("state") != publication["state"]
                    or remote.get("description") != publication["description"]))):
            raise EffectPending("outcome.publication 与远端终态不一致，须人工对账，不发送新终态")

    def claim_terminal(self, saved: dict) -> dict | None:
        """认领可能已经发送的终态；有发送证据但无法认领时，停止并等人工对账。"""
        self._check_outcome_identity(saved)
        has_publication = "publication" in saved
        publication = saved.get("publication")
        if has_publication and not isinstance(publication, dict):
            raise EffectPending("outcome.publication 格式无效，须人工对账，不发送新终态")
        reused_from = None
        if "reused_from" in saved:
            reuse = saved["reused_from"]
            reused_from = _valid_id(reuse.get("run_id")) if isinstance(reuse, dict) else None
            if reused_from is None:
                raise EffectPending("outcome.reused_from 来源无效，须人工对账，不发送新终态")
        sent = _sent_terminal_states(self.folder)
        if len(sent) > 1:
            raise EffectPending(f"存在多个已发送终态 journal（{', '.join(sent)}），须人工对账，不发送新终态")
        if not sent and not has_publication:
            remote = self.probe_run_terminal()
            if remote is not None:
                self._check_reconciled_conflict(remote["state"])
                if remote["description"] != self._description(remote["state"], reused_from):
                    raise EffectPending("远端本 run 终态与 outcome 不符，须人工对账，不发送新终态")
                self._check_outcome_matches_terminal(saved, remote["state"])
            return remote
        if sent:
            sent_state = sent[0]
            self._check_publication_matches(publication, None, sent_state, reused_from)
            self._check_outcome_matches_terminal(saved, sent_state)
            return self.publish(sent_state, reused_from, expected_publication=publication)
        state = publication.get("state") if isinstance(publication, dict) else None
        if isinstance(state, str) and state in _TERMINAL_VERDICTS:
            self._check_publication_matches(publication, None, state, reused_from)
            matched = self.probe_published(state, reused_from)
            if matched is not None:
                self._check_publication_matches(publication, matched, state, reused_from)
                self._check_reconciled_conflict(matched["state"])
                self._check_outcome_matches_terminal(saved, matched["state"])
                return matched
        raise EffectPending("outcome 已记录 publication 但终态 journal 缺失且远端未见对应终态，须人工对账，不发送新终态")

    def publish(self, state: str, reused_from: str | None = None, *,
                expected_publication: dict | None = None) -> dict:
        target = self.target
        description = self._description(state, reused_from)
        with head_status(self.locks, target.repository_id, target.head_sha) as ownership:
            self.check_current()
            journal = _StatusJournal(self.folder)
            effect = f"status-{state}"
            record = _load_journal_record(self.folder, effect)
            try:
                owner = ownership.owner()
            except (OSError, ValueError, IdentityError) as error:
                raise EffectPending("head 发布权记录不可读，须人工对账") from error
            owner_run_id = owner.get("run_id") if owner is not None else None
            if owner is not None and owner_run_id != target.run_id:
                registered = _head_owner_registered_at(owner, target)
                if state != "pending" or record is not None or registered >= target.registered_at_ns:
                    raise Stale("同一 head 已由更新的独审 run 接管，旧 run 不能覆盖其状态")
            needs_ownership = state == "pending" and owner_run_id != target.run_id

            def take_ownership() -> None:
                nonlocal needs_ownership
                if needs_ownership:
                    ownership.take(target.run_id, asdict(target))
                    needs_ownership = False

            if record is not None and record["state"] == "done":
                recorded = record.get("result")
                if recorded is None:
                    raise EffectPending("已完成的状态 journal 缺少 result，须人工对账")
                found = self.probe_published(state, reused_from)
                if found is None:
                    raise EffectPending("该 run 的状态已被覆盖，不能复用旧 done 或重写")
                self._check_publication_matches(recorded, found, state, reused_from)
                self._check_publication_matches(expected_publication, found, state, reused_from)
                result = found
            else:
                def probe() -> dict | None:
                    exact, terminal = self._probe_latest(state, reused_from)
                    if terminal is not None:
                        self._check_reconciled_conflict(terminal["state"])
                        if state not in _TERMINAL_VERDICTS:
                            raise EffectPending("远端已有本 run 的终态，须人工对账，不能写回 pending")
                        if exact is None:
                            raise EffectPending("远端已有本 run 的不同终态，须人工对账，不覆盖")
                    if exact is not None:
                        self._check_publication_matches(expected_publication, exact, state, reused_from)
                    return exact

                result = journal.converge(effect, probe,
                    lambda: self.gateway.set_status(target.head_sha, CONTEXT, state, description),
                    idempotent=False, what={"target": asdict(target), "context": CONTEXT, "state": state},
                    prepare=take_ownership)
            take_ownership()
            self.check_current()
            return result


class ExternalReview:
    def __init__(self, gateway: RepoGateway | None, *, state_root: Path = STATE_ROOT,
                 checkout_root: Path = CHECKOUT_ROOT, source: Path = SOURCE_REPO,
                 launcher: list[str] | None = None, poll_seconds: float = 1,
                 adopted_exit_timeout: float = ADOPTED_EXIT_GRACE_SECONDS,
                 docker: Callable[[list[str]], subprocess.CompletedProcess] | None = None,
                 vm_trim: Callable[[Path], dict] | None = None):
        self.gateway, self.state_root, self.checkout_root, self.source = gateway, state_root, checkout_root, source
        self.docker = docker if docker is not None else (lambda args: docker_cli(args))
        # #1986：删卷后对 Colima VM 跑 fstrim；与 TS 监督共用 checkout_root 下的节流锁与时间戳（见 vm_trim）。
        self.vm_trim = vm_trim if vm_trim is not None else (lambda root: trim_vm_disk(root))
        # worker 与 controller 同源：都取正在执行的代码所在仓库（SOURCE_REPO），不随对象来源 source 变化。
        self.launcher = launcher or [str(SOURCE_REPO / "node_modules" / ".bin" / "tsx"),
                                     str(SOURCE_REPO / ".sandcastle" / "external-review-worker.mts")]
        self.poll_seconds = poll_seconds
        self.adopted_exit_timeout = adopted_exit_timeout
        self._stop = threading.Event()

    def _source_sync_path(self, run_id: str) -> Path | None:
        try:
            name = parse_run_id(run_id)
            directory = self.state_root / "source-sync"
            if directory.resolve() != directory.absolute():
                return None
            try:
                info = directory.lstat()
            except FileNotFoundError:
                pass
            else:
                if not stat.S_ISDIR(info.st_mode) or info.st_uid != os.getuid() or info.st_mode & 0o022:
                    return None
            return directory / f"{name}.json"
        except (OSError, ValueError, TypeError, RuntimeError):
            return None

    def _record_source_sync_needed(self, run_id: str, pr_number: int, attempt: int,
                                   head_sha: str, base_sha: str) -> None:
        path = self._source_sync_path(run_id)
        if path is None:
            return
        try:
            _save(path, {"run_id": run_id, "pr_number": pr_number, "attempt": attempt,
                         "head_sha": parse_sha(head_sha), "base_sha": parse_sha(base_sha),
                         "at_ns": time.time_ns(), "reason": "needs_source_sync"})
        except (OSError, ValueError):
            pass  # 回执写不了时不恢复续跑名额，且不覆盖原缺对象异常。

    def _clear_source_sync_needed(self, run_id: str) -> None:
        path = self._source_sync_path(run_id)
        try:
            if path is not None and not path.is_symlink():
                path.unlink(missing_ok=True)
        except OSError:
            pass

    def _read_source_sync_needed(self, target: ReviewTarget) -> dict | None:
        path = self._source_sync_path(target.run_id)
        if path is None:
            return None
        try:
            record = _read(path)
        except (OSError, ValueError, IdentityError, RuntimeError):
            return None
        return record if record.get("reason") == "needs_source_sync" and _resume_record_matches(record, target) else None

    def target(self, number: int, attempt: int, *, expect_head: str | None = None,
               expect_base: str | None = None, expect_run_id: str | None = None) -> ReviewTarget:
        if type(attempt) is not int or attempt <= 0:
            raise ValueError("attempt 必须为正整数")
        if self.gateway is None:
            raise IdentityError("在线独审需要宿主 App 客户端")
        if expect_run_id is not None:
            try:
                parse_run_id(expect_run_id)
            except ValueError as error:
                raise IdentityError("预期续跑的 run-id 无效") from error
        data = load_target(self.gateway, number)
        if expect_head is not None and data["head_sha"] != expect_head:
            raise IdentityError("PR head 已变化，不登记或续跑")
        if expect_base is not None and data["base_sha"] != expect_base:
            raise IdentityError("PR base 已变化，不登记或续跑")
        target = self._frozen(data, attempt)
        folder = self.state_root / "runs" / target.key
        registration = folder / "target.json"
        if expect_run_id is not None and not os.path.lexists(registration):
            raise IdentityError("预期续跑的 target.json 不存在")

        def plan_registration() -> bool:
            planned = self.reusable(target) is not None
            if not planned:
                self.admit_space(target)
            return planned

        planned = None
        # 空目录或只有锁文件仍须准入；已有运行证据或目录异常时，直接交给持锁检查。
        if expect_run_id is None and not os.path.lexists(registration) and (
                not os.path.lexists(folder)
                or (not folder.is_symlink() and folder.is_dir()
                    and all(entry.name == "owner.lock" for entry in folder.iterdir()))):
            planned = plan_registration()
        with _lock(folder, create=expect_run_id is None):
            if os.path.lexists(registration):
                previous = _read_registered_target(folder)
                if expect_run_id is not None and previous.run_id != expect_run_id:
                    raise IdentityError("登记的 run-id 与预期续跑不符")
                if ((expect_head is not None and previous.head_sha != expect_head)
                        or (expect_base is not None and previous.base_sha != expect_base)):
                    raise IdentityError("登记的 head 或 base 与预期不符")
                if previous.controller_code_head != target.controller_code_head:
                    raise IdentityError("controller 已变更，请用新 attempt 保留旧证据")
                return previous
            if expect_run_id is not None:
                raise IdentityError("预期续跑的 target.json 不存在")
            if any(entry.name != "owner.lock" for entry in folder.iterdir()):
                raise EffectPending("该 attempt 目录已有运行证据但缺少 target.json，须人工对账，不生成新身份")
            if planned is None:
                # 锁外跳过准入的依据已消失；不能以此直接登记。
                planned = plan_registration()
            with self._pr_lock(target.pr_number):
                previous_max = 0
                for path in folder.parent.glob(f"r*-p{number}-*/target.json"):
                    try:
                        registered = _read(path).get("registered_at_ns")
                    except (OSError, ValueError, IdentityError):
                        continue
                    if type(registered) is int and registered > 0:
                        previous_max = max(previous_max, registered)
                target = replace(target, reuse_planned=planned, registered_at_ns=max(time.time_ns(), previous_max + 1))
                _save(registration, asdict(target))
        return target

    def _frozen(self, data: dict[str, Any], attempt: int, *, verify_blobs: bool = True,
                timeout: float | None = None) -> ReviewTarget:
        """按 load_target 的结果冻结出 ReviewTarget（merge-base、补丁身份、controller 身份），不登记。"""
        try:
            merge_base = _git(self.source, "merge-base", "--all", data["base_sha"], data["head_sha"],
                              timeout=timeout).decode().splitlines()
            if len(merge_base) != 1:
                raise IdentityError("merge-base 不唯一")
            identify = _patch_identity_and_check_blobs if verify_blobs else patch_identity
            patch = identify(self.source, merge_base[0], data["head_sha"], timeout=timeout)
        except subprocess.CalledProcessError:
            raise _SourceObjectsMissing("needs_source_sync") from None
        head = check_controller(timeout=timeout)
        return ReviewTarget(**data, merge_base_sha=str(parse_sha(merge_base[0])), run_id=str(uuid.uuid4()),
                            attempt=attempt, policy_version=POLICY, controller_code_head=head,
                            registered_at_ns=time.time_ns(), patch_id=patch, review_contract=REVIEW_CONTRACT)

    def would_reuse(self, data: dict[str, Any], *, rows: Sequence[tuple[int, int, str, str]] | None = None) -> bool:
        """只为派发排序筛选沿用候选。正式沿用仍由子进程重验，不在这里解析补丁。"""
        try:
            number = data["pr_number"]
            runs = self.state_root / "runs"
            candidate = False
            for path in runs.glob(f"r*-p{number}-*/target.json"):
                registered = _read(path)
                if registered["head_sha"] == data["head_sha"]:
                    return False
                if (registered.get("policy_version") == POLICY and registered.get("review_contract") == REVIEW_CONTRACT
                        and os.path.lexists(path.with_name("outcome.json"))):
                    candidate = True
            if not candidate:
                return False
            target = self._frozen(data, 0, verify_blobs=False, timeout=GIT_CHECK_TIMEOUT_SECONDS)
            folder = runs / target.key  # 排序使用的 attempt 0 从不登记。
            return (self._allows_reuse(folder)
                    and self._reuse_source_from_history(target, folder, rows=rows, verify_evidence=False) is not None)
        except (OSError, ValueError, KeyError, TypeError, AttributeError, RuntimeError, subprocess.SubprocessError):
            return False

    @contextmanager
    def _pr_lock(self, number: int, *, blocking: bool = True) -> Generator[None, None, None]:
        """串行化同一 PR 的登记、核实器派发和发布门，避免取代检查与后续动作之间插入新登记。"""
        folder = self.state_root / "pr-locks"
        folder.mkdir(parents=True, exist_ok=True, mode=0o700)
        fd = os.open(folder / f"p{number}.lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600)
        try:
            try:
                fcntl.flock(fd, fcntl.LOCK_EX if blocking else fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError as error:
                raise EffectPending("PR 登记锁正被占用") from error
            yield
        finally:
            os.close(fd)

    def recent_input_tokens(self, window_seconds: int = 86400) -> int:
        """近 window 内结束的 reviewer 回执里记下的输入 token 合计（worker 写入 receipt.usage）。读不了的回执跳过；
        没有 usage 字段的旧回执（本闸上线前）记 0。用量未报的（usage.reported 为 false：被关停的独审）按命令数估算，
        不记 0——额度闸最要拦的正是这类失控的独审。"""
        cutoff = time.time() - window_seconds
        reported, unreported_commands, reported_commands = 0, 0, 0
        for path in (self.state_root / "runs").glob("*/*/receipt.json"):
            try:
                if path.stat().st_mtime < cutoff:
                    continue
                usage = _read(path).get("usage")
                if not isinstance(usage, dict):
                    continue
                commands = max(int(usage.get("commands", 0)), 0)
                if usage.get("reported", True):  # 早期回执无 reported 字段，只在收到 turn.completed 时有数
                    reported += int(usage.get("input_tokens", 0))
                    reported_commands += commands
                else:
                    unreported_commands += max(commands, 1)
            except (OSError, ValueError, TypeError, IdentityError):
                continue
        rate = reported // reported_commands if reported_commands else UNREPORTED_TOKENS_PER_COMMAND
        return reported + unreported_commands * rate

    def admit_quota(self) -> None:
        """每日额度闸：超出即暂停（EffectPending，显式原因），同一 attempt 之后可原样续跑。
        配置写错（非正整数）同样不派发，并报出变量名，而不是原生 ValueError 文案。"""
        raw = os.environ.get(DAILY_INPUT_CAP_ENV, "").strip()
        if not raw:
            return
        try:
            cap = int(raw.replace("_", ""))
        except ValueError:
            cap = 0
        if cap <= 0:
            raise ValueError(f"{DAILY_INPUT_CAP_ENV} 必须是正整数 token 数（如 400000000），当前值无效；未派模型")
        used = self.recent_input_tokens()
        if used >= cap:
            raise EffectPending(f"quota-paused：近 24 小时独审输入 {used} tokens ≥ 上限 {cap}（{DAILY_INPUT_CAP_ENV}）；"
                                "本 run 未派新模型，额度回落后用同一 attempt 重跑")

    def admit_space(self, target: ReviewTarget) -> None:
        """登记前总准入：所有 reviewer 并发，各要一份快照。不够就不登记 attempt、不写状态。"""
        _, single = snapshot_plan(self.source, target)
        required = single * len(MODELS)
        volume = self.checkout_root
        while not volume.exists():
            volume = volume.parent
        available = shutil.disk_usage(volume).free
        if available < required:
            raise IdentityError(f"空间不足：{len(MODELS)} 份并发快照共需 {required} bytes（单份 {single}），"
                                f"{volume} 可用 {available} bytes；未登记 attempt，未启动模型")

    @staticmethod
    def _reviewers(folder: Path) -> list[str]:
        """run 目录下的全部 reviewer：当前 MODELS 加上目录里实有的 worker。换过审查员组合后，
        旧 run 里已退役 reviewer 的派发与 BLOCK 证据仍要算进完结与否决判断。"""
        present = {p.name for p in folder.iterdir() if p.name != "effects" and p.is_dir()} if folder.is_dir() else set()
        return [*MODELS, *sorted(present - set(MODELS))]

    def _dispatched_slots(self, folder: Path) -> list[str]:
        return sorted(slot for slot in self._reviewers(folder) if _worker_dispatched(folder / slot))

    @classmethod
    def _dispatched_unfinished(cls, folder: Path, slots: Sequence[str] | None = None, *,
                               target: ReviewTarget | None = None,
                               ignore_missing_receipt: Collection[str] = (),
                               expected_dispatched: Collection[str] = ()) -> list[str]:
        """可容许回执消失的槽位仍须凭绑定 PID 确认退出；有回执也核查监督活动和派发身份。"""
        unfinished = []
        rows = _checked_ps_rows()
        live_pids = {pid for pid, _, state, _ in rows if not state.startswith("Z")}
        folder_prefix = f" --output-dir {folder}/"
        active_slots = {suffix.split(maxsplit=1)[0] for _, _, state, command in rows
                        if not state.startswith("Z") and (suffix := f" {command}".partition(folder_prefix)[2]).strip()}
        # 未登记的在途监督可能属于目录已消失的旧槽位；不因本次只检查发现者而漏掉它。
        for model in dict.fromkeys([*(cls._reviewers(folder) if slots is None else slots), *expected_dispatched,
                                    *sorted(active_slots)]):
            check_exit = slots is None or model in slots or model in expected_dispatched
            if Path(model).name != model or model == "..":
                unfinished.append(model)
                continue
            worker = folder / model
            if model not in expected_dispatched and not _worker_dispatched(worker):
                if model in active_slots or supervisor_alive(worker, rows):
                    unfinished.append(model)
                continue
            if not check_exit:
                continue
            receipt = worker / "receipt.json"
            missing = not os.path.lexists(receipt)
            if missing and model not in ignore_missing_receipt:
                unfinished.append(model)
                continue
            record = None if missing else (
                _read_terminal_receipt(worker, target, require_dispatch_binding=True, rows=rows)
                if target is not None else _read_worker_record(receipt))
            if (not missing and record is None) or supervisor_alive(worker, rows):
                unfinished.append(model)
            elif target is not None:
                pids, _ = _recorded_supervisor_pids(worker, target, _read_worker_record(worker / "launch.json"))
                # 宿主补记回执前已确认监督退出；之后单凭 PID 复用不判在途。
                if (pids is None or (not _host_observed_exit(record) and any(pid in live_pids for pid in pids))
                        or (not pids and record is None)):
                    unfinished.append(model)
        return unfinished

    def _settled(self, row: dict, *, folder: Path | None = None,
                 rows: Sequence[tuple[int, int, str, str]] | None = None) -> bool:
        """沿用前确认历史 run 的已派发槽位都有绑定终态回执，且监督已退出。"""
        target = _target_from_record(row.get("target"))
        outcome = row.get("outcome")
        if target is None or not _valid_target_contract(target) or not isinstance(outcome, dict) or not outcome:
            return False
        registered = self.state_root / "runs" / target.key
        if folder is None:
            folder = registered
        if folder != registered:
            return False
        try:
            expected = _expected_dispatched_slots(outcome)
            if rows is None:
                rows = _ps_rows()
            elif not isinstance(rows, list):
                rows = list(rows)  # 监督检查接收列表；巡检传入的列表无需复制。
        except (EffectPending, OSError, subprocess.SubprocessError, ValueError):
            return False
        live_pids = {pid for pid, _, state, _ in rows if not state.startswith("Z")}
        folder_prefix = f" --output-dir {folder}/"
        if any(not state.startswith("Z") and folder_prefix in f" {command}" for _, _, state, command in rows):
            return False
        if any(entry.name != "effects" and entry.is_symlink() for entry in folder.iterdir()):
            return False

        verdict = outcome.get("verdict")
        effective = outcome.get("stale_from_verdict") if verdict == "STALE" else verdict
        finalized = effective in ("PASS", "BLOCK", "FAILED")
        slots = dict.fromkeys([*self._reviewers(folder), _verifier_slot(), *expected])
        for model in slots:
            if Path(model).name != model or model == "..":
                return False
            worker = folder / model
            if worker.is_symlink():
                return False
            if model in expected or _worker_dispatched(worker):
                record = _read_terminal_receipt(worker, target, require_dispatch_binding=True, rows=rows)
                if record is None or supervisor_alive(worker, rows):
                    return False
                pids, _ = _recorded_supervisor_pids(worker, target, _read_worker_record(worker / "launch.json"))
                observed_exit = (record.get("status") == "failed"
                                 and record.get("failure_reason") == "SupervisorExitedWithoutReceipt")
                if pids is None or (not finalized and not observed_exit and live_pids.intersection(pids)):
                    return False
        return True

    def _reviewer_blocked(self, row: dict, *, folder: Path | None = None) -> bool:
        """该 run 任一 reviewer 留下过 BLOCK 证据就算，不只看汇总：outcome 的整轮与逐位结论、各 worker 的
        receipt 结果，以及 events 里的最终消息（receipt 未能消费结果时，例如 transcript 失败或汇总前中断）。"""
        saved = row["outcome"] or {}
        if saved.get("verdict") == "BLOCK" or any(r.get("verdict") == "BLOCK" for r in saved.get("reviews", [])):
            return True
        if folder is None:
            target = _target_from_record(row["target"])
            if target is None or not _valid_target_contract(target):
                return True
            folder = self.state_root / "runs" / target.key
        for model in self._reviewers(folder):
            worker = folder / model
            try:
                receipt = _read(worker / "receipt.json") if (worker / "receipt.json").exists() else {}
                found = receipt.get("result")
                result: dict = found if isinstance(found, dict) else {}
                if result.get("status") == "blocked" or str(result.get("summary", "")).startswith("VERDICT: BLOCK"):
                    return True
                if (worker / "events.jsonl").exists():
                    with _open_evidence_directory(worker) as directory:
                        events = _read_evidence_file(directory, "events.jsonl")
                    final = None  # 只看最终消息；中间说明里提到 BLOCK 不算
                    for line in _jsonl_lines(events):
                        event = json.loads(line)
                        item = event.get("item") or {}
                        if event.get("type") == "item.completed" and item.get("type") == "agent_message":
                            final = str(item.get("text", ""))
                    if final is not None and _message_blocks(final):
                        return True
            except (OSError, ValueError, RecursionError, AttributeError, IdentityError):
                return True  # 证据读不了（含 _read 的权限、属主、符号链接拒绝）按 BLOCK 处理
        return False

    def _patch_of(self, old: dict, *, timeout: float | None = None, raise_missing: bool = False) -> str | None:
        """按冻结 SHA 重算旧 run 的补丁身份。算不出或与登记冲突时返回 None。"""
        try:
            merge_base, head = parse_sha(old["merge_base_sha"]), parse_sha(old["head_sha"])
        except (KeyError, TypeError, ValueError):
            return None
        try:
            computed = patch_identity(self.source, merge_base, head, timeout=timeout)
        except subprocess.CalledProcessError:
            if raise_missing:
                raise _SourceObjectsMissing("needs_source_sync") from None
            return None
        recorded = old.get("patch_id")
        return None if recorded and recorded != computed else computed

    def reuse_source(self, target: ReviewTarget, *, saved_reuse: dict | None = None,
                     rows: Sequence[tuple[int, int, str, str]] | None = None) -> dict | None:
        """同 PR 中可沿用的正式 PASS 原件；规则见模块文档。只认真实双审，不认沿用产生的 success。
        同一补丁有过 BLOCK 或历史不可读时，不沿用 PASS；是否可派发双审由登记检查另行决定。"""
        try:
            if saved_reuse is None:
                return self._reuse_source(target, rows=rows)
            folder = self.state_root / "runs" / target.key
            if ("reused_from" not in saved_reuse or not self._allows_reuse(folder, resuming=True)
                    or _reuse_dispatch_conflict(saved_reuse, folder, target, self.checkout_root) is not None
                    or not _matches_registered_outcome(folder, target, saved_reuse)):
                return None
            return self._reuse_source_from_history(target, folder, rows=rows, preserve_missing_objects=True)
        except _SourceObjectsMissing:
            if saved_reuse is not None:
                raise
            return None
        except (OSError, ValueError, KeyError, TypeError, AttributeError, RuntimeError):
            return None

    def _check_run_registrations(self, number: int, *, exclude: Path | None = None) -> None:
        """有派发或裁决痕迹却没有可用的 run 登记时，不能据剩余历史认定通过。"""
        runs = self.state_root / "runs"
        try:
            mode = runs.lstat().st_mode
        except FileNotFoundError:
            return
        if not stat.S_ISDIR(mode) or runs.resolve() != runs.absolute():
            raise IdentityError("run 根目录不是真实目录")
        for folder in runs.iterdir():
            if folder == exclude or not folder.match(f"r*-p{number}-*"):
                continue
            mode = folder.lstat().st_mode
            if stat.S_ISLNK(mode):
                raise IdentityError("run 目录不能是符号链接")
            if not stat.S_ISDIR(mode):
                raise IdentityError("run 登记路径不是目录")
            try:
                mode = (folder / "target.json").lstat().st_mode
            except FileNotFoundError:
                if any(path.name != "owner.lock" for path in folder.iterdir()):
                    raise IdentityError("有运行证据的目录缺少 target.json") from None
            else:
                if not stat.S_ISREG(mode):
                    raise IdentityError("target.json 不是常规文件")

    @staticmethod
    def _allows_reuse(folder: Path, *, resuming: bool = False) -> bool:
        if not os.path.lexists(folder):
            return True
        if folder.is_symlink() or not folder.is_dir():
            return False
        allowed = {"target.json", "owner.lock", "effects"}
        if resuming:
            allowed.add("outcome.json")
        return all(entry.name in allowed for entry in folder.iterdir())

    def _reuse_source(self, target: ReviewTarget, *, rows: Sequence[tuple[int, int, str, str]] | None = None) -> dict | None:
        current_folder = self.state_root / "runs" / target.key
        # 任意非登记条目（包括退役槽位）都阻止首次沿用。
        if not self._allows_reuse(current_folder):
            return None
        return self._reuse_source_from_history(target, current_folder, rows=rows)

    def _matches_direct_reuse_source(self, folder: Path, source: ReviewTarget, saved: dict,
                                     target: ReviewTarget) -> bool:
        """正式沿用和巡检共用原件的裁决、契约及槽位约束。"""
        if ("reused_from" in saved or "migrated" in saved or saved.get("verdict") != "PASS"
                or saved.get("state") != "success"
                or source.controller_code_head != target.controller_code_head
                or source.policy_version != target.policy_version
                or source.review_contract != target.review_contract
                or source.patch_id != target.patch_id):
            return False
        try:
            graded = _reuse_graded_round(saved)
        except PolicyProtocolError:
            return False
        return (_saved_round_matches(saved, "PASS", "success", graded)
                and [(r["model"], r["verdict"]) for r in saved["reviews"]] == [(m, "PASS") for m in MODELS]
                and set(MODELS).issuperset(_expected_dispatched_slots(saved))
                and all(slot in MODELS for slot in self._dispatched_slots(folder)))

    def _reuse_source_from_history(self, target: ReviewTarget, current_folder: Path, *,
                                   rows: Sequence[tuple[int, int, str, str]] | None = None,
                                   verify_evidence: bool = True, preserve_missing_objects: bool = False) -> dict | None:
        if not target.patch_id or target.review_contract != REVIEW_CONTRACT:
            return None
        runs = current_folder.parent
        self._check_run_registrations(target.pr_number, exclude=current_folder)
        entries = []
        for scanned_folder, row in self._status_entries(target.pr_number):
            old_target = _target_from_record(row["target"])
            if (old_target is None or old_target.repository_id != target.repository_id or old_target.pr_number != target.pr_number
                    or not _valid_target_contract(old_target)
                    or scanned_folder != runs / old_target.key):
                return None
            entries.append((scanned_folder, row, old_target))
        # 当前 head 上已有别的 run，说明这是对同一 head 的再次 attempt，即要求重新独审，不沿用。
        if any(old.head_sha == target.head_sha and (folder != current_folder or old.run_id != target.run_id)
               for folder, _, old in entries):
            return None
        # 只排除已证实不同的补丁。已登记的摘要无法核实则拒绝沿用；无摘要的旧 run 按同补丁处理。
        same = []
        timeout = None if verify_evidence else GIT_CHECK_TIMEOUT_SECONDS
        for scanned_folder, row, old_target in entries:
            if scanned_folder == current_folder:
                continue
            patch = self._patch_of(row["target"], timeout=timeout, raise_missing=preserve_missing_objects)
            if patch is None and old_target.patch_id:
                return None
            if patch is not None and patch != target.patch_id:
                continue
            if (row["outcome"] is None
                    or not _matches_registered_outcome(scanned_folder, old_target, row["outcome"])
                    or not self._settled(row, folder=scanned_folder, rows=rows)
                    or self._reviewer_blocked(row, folder=scanned_folder)):
                return None
            same.append((scanned_folder, row, old_target))
        if len({old.registered_at_ns for _, _, old in same}) != len(same):
            return None
        # 最新真实重审是唯一候选。它的证据失效后不回退到更早的 PASS。
        for old_folder, row, old_target in sorted(same, key=lambda entry: entry[2].registered_at_ns, reverse=True):
            saved = row["outcome"]
            if (saved.get("verdict") != "PASS" or saved.get("state") != "success"
                    or not _matches_registered_outcome(old_folder, old_target, saved)):
                return None
            reused_from = None
            if "reused_from" in saved:
                reused = saved["reused_from"]
                reused_from = _valid_id(reused.get("run_id")) if isinstance(reused, dict) else None
                if reused_from is None:
                    return None
            if not _has_valid_reuse_source_journal(old_folder, old_target, saved, reused_from):
                return None
            if reused_from is not None:
                try:
                    _reuse_graded_round(saved)
                except PolicyProtocolError:
                    return None
                if _reuse_dispatch_conflict(saved, old_folder, old_target, self.checkout_root) is None:
                    continue
                return None
            if not self._matches_direct_reuse_source(old_folder, old_target, saved, target):
                return None
            if verify_evidence:
                verified = self._reverify_graded(old_target, old_folder, saved)
                if verified is None or verified[:2] != ("PASS", "success"):
                    return None
            return saved
        return None

    def reusable(self, target: ReviewTarget) -> tuple[dict, dict] | None:
        """可沿用的原件及本次部署准入；登记时的空间准入与发布前的沿用决定用同一判定。"""
        source = self.reuse_source(target)
        admission = self.reuse_admission(target, source) if source is not None else None
        return (source, admission) if source is not None and admission is not None else None

    def _deployment_admission(self, controller: str) -> dict | None:
        """与正式派发同一组部署准入（worker --admission-only，在正在执行的代码所在仓库运行）：controller 已提交、
        head 等于 controller，当前镜像和隔离合同有 accepted 记录。不通过返回 None。"""
        try:
            env = _review_worker_env()
            done = subprocess.run([*self.launcher, "--admission-only"], env=env, cwd=SOURCE_REPO, stdin=subprocess.DEVNULL,
                                  capture_output=True, text=True, timeout=300)
            admission = json.loads(done.stdout) if done.returncode == 0 else None
        except (OSError, subprocess.TimeoutExpired, ValueError, RecursionError, TypeError, IdentityError):
            return None
        if not _valid_reuse_admission(admission, controller):
            return None
        return {"controller_code_head": controller, "image_id": admission["image_id"],
                "isolation_contract": admission["isolation_contract"]}

    def reuse_admission(self, target: ReviewTarget, source: dict) -> dict | None:
        """沿用前重做部署准入：原 run 两份回执的镜像和隔离合同都须一致，缺失或不符则照常双审。"""
        try:
            source_target = _target_from_record(source["target"])
            if (source_target is None or not _valid_target_contract(source_target)
                    or source_target.repository_id != target.repository_id or source_target.pr_number != target.pr_number):
                return None
            old_folder = self.state_root / "runs" / source_target.key
            if not _matches_registered_outcome(old_folder, source_target, source):
                return None
            admission = self._deployment_admission(target.controller_code_head)
            if admission is None:
                return None
            for model in MODELS:
                receipt = _read_worker_record(old_folder / model / "receipt.json")
                if (receipt is None or receipt.get("model") != model
                        or not _receipt_matches_target(receipt, source_target)
                        or receipt.get("image_id") != admission["image_id"]
                        or receipt.get("isolation_contract") != admission["isolation_contract"]):
                    return None
        except (OSError, ValueError, KeyError, TypeError, RecursionError, IdentityError):
            return None
        return admission

    def _checkout_path(self, target: ReviewTarget, slot: str) -> Path:
        if (_valid_id(slot) is None or slot in (".", "..") or "/" in slot or "\\" in slot
                or "\0" in slot or Path(slot).name != slot):
            raise IdentityError("审阅槽位必须是单一路径段")
        run_dir = _checkout_run_dir(self.checkout_root, target)
        checkout = run_dir / slot
        try:
            resolved = checkout.resolve()
            if not checkout.is_symlink() and resolved != run_dir.absolute() and resolved.is_relative_to(run_dir.absolute()):
                return checkout
        except (OSError, RuntimeError) as error:
            raise IdentityError("无法核查审阅 checkout 槽位目录") from error
        raise IdentityError("审阅 checkout 槽位含符号链接或越界")

    def cleanup_checkout(self, target: ReviewTarget, model: str, folder: Path, *, preparing: bool = False) -> bool:
        checkout = self._checkout_path(target, model)
        worker = folder / model
        intent = worker / "prepare.json"
        if not intent.exists():
            return False
        if preparing and _worker_dispatched(worker):
            raise EffectPending("已有派发痕迹，不能按未派工 prepare 回收")
        owned = _read(intent)
        if owned.get("run_id") != target.run_id or owned.get("checkout") != str(checkout):
            raise IdentityError("checkout 不属于本次 prepare intent")
        receipt = None if preparing else _read_terminal_receipt(worker, target, require_dispatch_binding=True)
        launch = _read_worker_record(worker / "launch.json")
        pids, _ = _recorded_supervisor_pids(worker, target, launch)
        unstarted = (receipt is not None and receipt.get("status") == "failed"
                     and receipt.get("failure_reason") == "SupervisorNotStarted"
                     and not os.path.lexists(worker / "process.json") and not os.path.lexists(worker / "supervisor.json"))
        rows = _checked_ps_rows()
        active = pids is None or (not pids and not (preparing or unstarted)) or supervisor_alive(worker, rows) or any(
            not state.startswith("Z") and (str(checkout) in command or process in pids)
            for process, _, state, command in rows)
        if active or (not preparing and (receipt is None or receipt.get("container_closed") is not True)):
            _save(worker / "checkout-cleanup.json", {"state": "retained", "reason": "activity_or_container_unknown"})
            return False
        if checkout.exists():
            shutil.rmtree(checkout)
        # 父目录 <run_id> 由同 run 的 reviewer 共用，等全部 reviewer 结束后由 review_pr 收走。
        cleanup: dict[str, Any] = {"state": "removed", "checkout": str(checkout)}
        # #1986：补删卷与 reaper 共用归属判据；回收 checkout 的派发记录不足以证明卷唯一归属本槽位。
        if receipt is not None and (volume := receipt.get("volume")) is not None and receipt.get("volume_removed") is not True:
            if volume != REVIEW_VOLUME_PREFIX + receipt["launch_id"]:
                raise IdentityError("回执里的审阅卷不属于本次 launch")
            removed = False
            if _read_valid_registered_target(worker.parent) != target:
                cleanup["volume_reason"] = "target_registration_unverified"
            elif (pids and launch is not None and launch.get("launch_id") == receipt["launch_id"]
                    and worker.parent == self.state_root / "runs" / target.key):
                try:
                    matches = self._launch_owners().get(receipt["launch_id"], [])
                except (OSError, RuntimeError):
                    matches = []  # 无法枚举归属时只保留卷，不影响已完成的 checkout 回收。
                if len(matches) == 1 and matches[0][0] == worker:
                    removed = self.remove_review_volume(volume)
            cleanup.update(volume=volume, volume_state="removed" if removed else "retained")
        _save(worker / "checkout-cleanup.json", cleanup)
        return True

    def remove_review_volume(self, name: str) -> bool:
        """先删仍引用卷的容器（Sandcastle close 吞掉 rm 错误、残留的辅助容器会让删卷一直报 in use），再删卷。
        卷已不存在也算删掉；docker 不可用或删不掉返回 False。"""
        if not re.fullmatch(re.escape(REVIEW_VOLUME_PREFIX) + r"[a-f0-9-]{36}", name):
            raise IdentityError("审阅卷名不合规")
        holders = self.docker(["ps", "-a", "-q", "--filter", f"volume={name}"])
        if holders.returncode:
            return False
        for container in holders.stdout.split():
            self.docker(["rm", "-f", container])
        done = self.docker(["volume", "rm", name])
        return done.returncode == 0 or "no such volume" in done.stderr.lower()

    def _launch_owners(self) -> dict[str, list[tuple[Path, dict | None]]]:
        """按派发 ID 统计槽位归属；同一槽位的多条记录只算一次。"""
        owners: dict[str, list[tuple[Path, dict | None]]] = {}
        runs = self.state_root / "runs"
        for folder in runs.glob("*"):
            if folder.is_symlink() or not folder.is_dir():
                continue
            for worker in folder.iterdir():
                if worker.name == "effects" or worker.is_symlink() or not worker.is_dir():
                    continue
                launch = _read_worker_record(worker / "launch.json")
                records = (launch, _read_worker_record(worker / "process.json"),
                           _read_worker_record(worker / "supervisor.json"))
                for launch_id in {_valid_id(record.get("launch_id")) for record in records if record is not None}:
                    if launch_id is not None:
                        owners.setdefault(launch_id, []).append((worker, launch))
        return owners

    def reap_review_volumes(self) -> list[dict]:
        """#1986：回收已死 launch 留下的审阅卷与容器。监督被 SIGKILL、OOM、Mac 或 Colima 重启打断时，
        它自己的删卷（finally 与退出钩子）都跑不到，回执也可能缺 volume 字段，只能按标签找。
        只动本 state_root 登记过、监督进程已不在的 launch；未登记的 launch_id 一律不碰（可能属于别的 state_root）。
        先列 Docker 对象再取进程表：列出时已存在的对象，其监督要么仍在进程表里，要么已经退出。"""
        value = '{{.Label "' + REVIEW_LABEL + '"}}'
        volumes = self.docker(["volume", "ls", "--filter", f"label={REVIEW_LABEL}", "--format", "{{.Name}}\t" + value])
        containers = self.docker(["ps", "-a", "--filter", f"label={REVIEW_LABEL}", "--format", "{{.ID}}\t" + value])
        if volumes.returncode or containers.returncode:
            return self._reaper_log([{"action": "skipped", "reason": "docker_unavailable"}])
        owned: dict[str, dict[str, list[str]]] = {}
        for kind, listing in (("volumes", volumes), ("containers", containers)):
            for line in listing.stdout.splitlines():
                name, _, launch_id = line.partition("\t")
                if name.strip():
                    owned.setdefault(launch_id.strip(), {"volumes": [], "containers": []})[kind].append(name.strip())
        if not owned:
            return []
        rows = _checked_ps_rows()
        live_pids = {pid for pid, _, state, _ in rows if not state.startswith("Z")}
        workers = self._launch_owners()
        entries: list[dict[str, Any]] = []
        live_volumes = 0
        for launch_id, items in sorted(owned.items()):
            matches = workers.get(launch_id)
            if matches is None:
                state = "unknown_launch"
            elif len(matches) != 1:
                state = "supervisor_identity_conflict"
            else:
                (worker, launch), = matches
                if supervisor_alive(worker, rows):
                    state = "live"
                elif launch is None:
                    state = ("supervisor_identity_conflict" if os.path.lexists(worker / "launch.json")
                             else "supervisor_state_unknown")
                elif _valid_id(launch.get("launch_id")) != launch_id:
                    state = "supervisor_identity_conflict"
                else:
                    state = _reaper_supervisor_state(worker, launch, live_pids)
            if state == "live":
                live_volumes += len(items["volumes"])
                continue
            if state != "dead":
                entries.append({"action": "retained", "reason": state, "launch_id": launch_id, **items})
                continue
            for container in items["containers"]:
                self.docker(["rm", "-f", container])
            removed = [v for v in items["volumes"]
                       if v == REVIEW_VOLUME_PREFIX + launch_id and self.remove_review_volume(v)]
            entries.append({"action": "reaped", "launch_id": launch_id, "containers": items["containers"],
                            "volumes": removed, "retained_volumes": [v for v in items["volumes"] if v not in removed]})
        # 每轮一行计数：留下的卷（未登记 launch、删不掉）与存活 launch 占着的卷都报出来，不只记删掉的。
        retained = sum(len(e["volumes"]) for e in entries if e["action"] == "retained")
        retained += sum(len(e["retained_volumes"]) for e in entries if e["action"] == "reaped")
        reaped_volumes = sum(len(e["volumes"]) for e in entries if e["action"] == "reaped")
        entries.append({"action": "summary", "reaped_volumes": reaped_volumes,
                        "retained_volumes": retained, "live_volumes": live_volumes})
        # 删掉的卷在 VM 里释放的块要 fstrim 才还给宿主系统盘；本轮没删卷就不 trim。失败只记日志。
        if reaped_volumes:
            try:
                entries.append({"action": "vm_trim", **self.vm_trim(self.checkout_root)})
            except Exception as error:  # noqa: BLE001 — trim 是回收空间的附带动作，不影响派发
                entries.append({"action": "vm_trim", "state": "failed", "reason": type(error).__name__})
        return self._reaper_log(entries)

    def _reaper_log(self, entries: list[dict]) -> list[dict]:
        if entries:
            self.state_root.mkdir(parents=True, exist_ok=True)
            with open(self.state_root / "volume-reaper.jsonl", "a", opener=lambda p, f: os.open(p, f, 0o600)) as log:
                for entry in entries:
                    log.write(json.dumps({"at": time.time(), **entry}, ensure_ascii=False) + "\n")
        return entries

    def run_review(self, target: ReviewTarget, model: str, folder: Path) -> ReviewOutcome:
        return self._run_worker(target, model, model, folder, role="finder", prompt=None)

    def _verifier_prompt(self, target: ReviewTarget, important: tuple[GradedFinding, ...]) -> str:
        return verifier_prompt(target.pr_number, target.base_sha, target.merge_base_sha, target.head_sha,
                               _changed_files(self.source, target), important)

    def run_verifier(self, target: ReviewTarget, folder: Path, important: tuple[GradedFinding, ...], *,
                     pre_launch_check: Callable[[], None] | None = None) -> ReviewOutcome:
        if not _verifier_is_independent():
            return ReviewOutcome(VERIFIER_MODEL, "FAILED", None, "核实器必须与两位发现者异家族")
        return self._run_worker(target, VERIFIER_MODEL, _verifier_slot(), folder, role="verifier",
                                prompt=self._verifier_prompt(target, important), pre_launch_check=pre_launch_check)

    def _validate_worker(self, target: ReviewTarget, model: str, worker: Path, *,
                         role: ReviewRole = "finder", prompt: str | None = None,
                         patch: FrozenPatch | None = None) -> ReviewOutcome:
        try:
            if worker.resolve() != worker.absolute():
                raise IdentityError("宿主回执目录含符号链接")
            with _open_evidence_directory(worker) as directory:
                raw = {name: _read_evidence_file(directory, name) for name in ("launch.json", "receipt.json")}
            launch, receipt = (json.loads(value.decode()) for value in raw.values())
            if not isinstance(launch, dict) or not isinstance(receipt, dict):
                raise IdentityError("宿主回执不是对象")
        except (OSError, ValueError, RecursionError, IdentityError):
            return ReviewOutcome(model, "FAILED", None, "缺日志、解析失败或日志不符")
        if launch.get("model") != model or (role == "verifier" and (prompt is None or launch.get("prompt") != prompt)):
            return ReviewOutcome(model, "FAILED", None, "模型或核实提示词与本次派发不符")
        outcome = validate_review(target, launch, receipt, worker, self.source, role=role, patch=patch, raise_missing=True)
        if outcome.verdict == "FAILED":
            return outcome
        if (_read_terminal_receipt(worker, target, require_dispatch_binding=True) != receipt
                or _recorded_supervisor_pids(worker, target, launch)[0] is None):
            return ReviewOutcome(model, "FAILED", None, "派发或监督记录与回执冲突")
        evidence_digests = tuple((name, _evidence_digest(value)) for name, value in raw.items())
        return replace(outcome, evidence_digests=(*evidence_digests, *outcome.evidence_digests))

    def _check_untracked_slot_activity(self, target: ReviewTarget, folder: Path, slot: str) -> None:
        checkout = self._checkout_path(target, slot)
        worker = folder / slot
        if _worker_dispatched(worker):
            return
        rows = _checked_ps_rows()
        if supervisor_alive(worker, rows):
            raise EffectPending("该槽位仍有活动监督进程但缺少本地派发记录，须人工对账，不重复派工")
        if os.path.lexists(checkout) and not (worker / "prepare.json").exists():
            raise EffectPending("该槽位已有审阅 checkout 但缺少本地派发或准备记录，须人工对账，不重复派工")

    def _run_worker(self, target: ReviewTarget, model: str, slot: str, folder: Path, *,
                    role: ReviewRole, prompt: str | None,
                    pre_launch_check: Callable[[], None] | None = None) -> ReviewOutcome:
        checkout = self._checkout_path(target, slot)
        worker = folder / slot
        if worker.is_symlink():
            raise IdentityError("工蜂目录不能是符号链接")
        process = None
        if not _worker_dispatched(worker):
            self._check_untracked_slot_activity(target, folder, slot)
            env = _review_worker_env(("CLIPROXY_LOCAL_KEY",))
            # 每次派发前回收已死 launch 的孤儿卷与容器（VM 磁盘在 macOS 系统盘上）；回收失败不挡派发。
            try:
                self.reap_review_volumes()
            except Exception as error:  # noqa: BLE001 — 回收是兜底，失败只记日志
                self._reaper_log([{"action": "failed", "reason": type(error).__name__}])
            worker.mkdir(mode=0o700, exist_ok=True)
            if (worker / "prepare.json").exists() and not self.cleanup_checkout(target, slot, folder, preparing=True):
                raise EffectPending("prepare 仍有活动进程，不回收或重复派工")
            _save(worker / "prepare.json", {"run_id": target.run_id, "checkout": str(checkout)})
            frozen = (prepare_review(target, self.source, checkout) if prompt is None
                      else prepare_review(target, self.source, checkout, prompt=prompt))
            if self._stop.is_set():
                raise EffectPending("控制器中断：未派发，prepare 留待同键重跑回收")
            if shutil.disk_usage(checkout).free < SPACE_RESERVE:
                raise IdentityError("空间不足：模型启动前剩余空间低于 256 MiB；未启动模型")
            launch = {"run_id": target.run_id, "launch_id": str(uuid.uuid4()), "pr_number": target.pr_number,
                      "model": model, "head_sha": target.head_sha, "base_sha": target.base_sha,
                      "merge_base_sha": target.merge_base_sha, "controller_code_head": target.controller_code_head,
                      "checkout": str(checkout), "prompt": frozen.prompt, "mode": "review"}
            with self._pr_lock(target.pr_number) if role == "verifier" else nullcontext():
                if pre_launch_check is not None:
                    pre_launch_check()
                if role == "verifier" and self._superseded_on_head(target):
                    raise Stale("同 head 已有更晚登记的 attempt，不再派发核实器")
                try:
                    _save(worker / "launch.json", launch)
                except OSError as error:
                    raise EffectPending("未能写入 launch.json，未启动监督；修复写入后用同一 attempt 重跑") from error
                try:
                    with _open_supervisor_log(worker) as log:
                        process = subprocess.Popen([*self.launcher, "--output-dir", str(worker)], env=env,
                                                   stdin=subprocess.DEVNULL, stdout=log, stderr=log, start_new_session=True)
                except (OSError, IdentityError):
                    if process is not None or worker.is_symlink() or worker.resolve() != worker.absolute():
                        raise
                    _save(worker / "receipt.json", {**launch, "prompt": None, "status": "failed",
                          "failure_reason": "SupervisorNotStarted", "container_closed": True})
            if process is not None:
                _save(worker / "process.json", {"pid": process.pid, "launch_id": launch["launch_id"]})
        elif not (worker / "launch.json").exists():
            self._settle_dispatched(target, slot, folder)
            return ReviewOutcome(model, "FAILED", None, "工蜂已有派发痕迹但缺少 launch.json，不再重复派发")
        self._settle_dispatched(target, slot, folder, process)
        return self._validate_worker(target, model, worker, role=role, prompt=prompt)

    def _settle_dispatched(self, target: ReviewTarget, slot: str, folder: Path,
                           process: subprocess.Popen[bytes] | None = None) -> None:
        """确认已派发监督退出后补记缺失回执或绑定启动失败，再按原规则回收 checkout。"""
        worker = folder / slot
        receipt = worker / "receipt.json"
        while _read_terminal_receipt(worker, target, require_dispatch_binding=True) is None:
            if self._stop.is_set():
                raise EffectPending("控制器中断：已派发的 reviewer 留待按 launch 收养")
            rows = _checked_ps_rows()
            launch = _read_worker_record(worker / "launch.json")
            pids, binding_extra = _recorded_supervisor_pids(worker, target, launch)
            if pids is None and _read_terminal_receipt(worker, target, require_dispatch_binding=True, rows=rows) is None:
                raise EffectPending("监督进程未见终态，派发身份冲突或不明，须人工对账")
            if not supervisor_alive(worker, rows):
                if _read_terminal_receipt(worker, target, require_dispatch_binding=True, rows=rows) is not None:
                    break
                if process is not None and process.poll() is None:
                    time.sleep(self.poll_seconds)
                    continue
                exited_launcher = process.pid if process is not None and process.returncode is not None else None
                live_pids = {pid for pid, _, state, _ in rows if not state.startswith("Z")}
                if pids and all(pid == exited_launcher or pid not in live_pids for pid in pids):
                    missing = not os.path.lexists(receipt)
                    launch_failure = None if missing else _read_unbound_launch_failure_receipt(worker, receipt)
                    if missing or launch_failure is not None:
                        model = _slot_model(slot)
                        binding = {key: getattr(target, key) for key in _TARGET_RECEIPT_FIELDS}
                        binding["model"] = model
                        launch_fields = {}
                        if (launch is not None and _valid_id(launch.get("launch_id")) is not None
                                and launch.get("model") == model):
                            binding["launch_id"] = launch["launch_id"]
                            launch_fields = {**launch, "prompt": None}
                        elif binding_extra is not None:
                            binding.update(binding_extra)
                        if missing:
                            _save(receipt, {**launch_fields, **binding, "status": "failed",
                                  "failure_reason": "SupervisorExitedWithoutReceipt", "container_closed": False})
                        elif launch_failure is not None and _valid_id(binding.get("launch_id")) is not None:
                            _save(receipt, {**launch_failure, **binding, "host_observed_exit": True})
                    # PID 只证明退出；其他无效回执保留原样，汇总和续发仍转人工对账。
                    break
                raise EffectPending("监督进程未见终态，请核本次 launch；重试使用新 attempt")
            time.sleep(self.poll_seconds)
        if process is not None:
            process.wait()
        else:
            self._wait_adopted_exit(worker, target)
        try:
            self.cleanup_checkout(target, slot, folder)
        except _ProcessTableUnavailable:
            raise
        except Exception:
            pass  # 保留现场；回执校验不依赖 checkout 清理。

    def _wait_adopted_exit(self, worker: Path, target: ReviewTarget) -> None:
        """收养时也等监督退出；监督写终态回执后还可能在回收 VM 磁盘。"""
        record = _read_terminal_receipt(worker, target, require_dispatch_binding=True)
        if _host_observed_exit(record):
            return  # 宿主补记前已确认退出，不等后来复用相同 PID 的进程。
        unmatched_since = None
        while not self._stop.is_set():
            rows = _checked_ps_rows()
            launch = _read_worker_record(worker / "launch.json")
            pids, _ = _recorded_supervisor_pids(worker, target, launch)
            if pids is None:
                raise EffectPending("监督派发身份冲突，须人工对账")
            live_pids = {pid for pid, _, state, _ in rows if not state.startswith("Z")}
            if supervisor_alive(worker, rows):
                unmatched_since = None
            elif not live_pids.intersection(pids):
                return
            else:
                now = time.monotonic()
                if unmatched_since is None:
                    unmatched_since = now
                if now - unmatched_since >= self.adopted_exit_timeout:
                    raise EffectPending("记录的监督 PID 仍存活但命令行不再匹配本工蜂，可能发生 PID 复用，须人工对账")
            time.sleep(self.poll_seconds)
        raise EffectPending("控制器中断：已派发的 reviewer 留待按 launch 收养")

    def _superseded_on_head(self, target: ReviewTarget) -> bool:
        """重读本轮冻结登记，再用有效登记确认同 head 的取代关系。"""
        if type(target.registered_at_ns) is not int or target.registered_at_ns <= 0:
            raise EffectPending("当前 run 登记时间无效，须人工对账")
        runs = self.state_root / "runs"
        current = runs / target.key
        current_path = current / "target.json"
        if not os.path.lexists(current_path):
            raise EffectPending("当前 run 缺少 target.json，须人工对账")
        try:
            record = _read(current_path)
        except (OSError, ValueError, IdentityError) as error:
            raise EffectPending("当前 run 登记不可读，须人工对账") from error
        if not _same_valid_target(record, target):
            raise EffectPending("当前 run 登记与冻结目标不符或无效，须人工对账")
        try:
            self._check_run_registrations(target.pr_number)
        except (IdentityError, OSError) as error:
            raise EffectPending("PR 登记目录损坏，无法确认登记先后，须人工对账") from error
        superseded = False
        for path in runs.glob(f"r*-p{target.pr_number}-*/target.json"):
            if path.parent == current:
                continue
            try:
                other = _read(path)
            except (OSError, ValueError, IdentityError) as error:
                raise EffectPending("同 PR 存在不可读的 run 登记，无法确认登记先后，须人工对账") from error
            other_target = _target_from_record(other)
            if (other_target is None
                    or other_target.repository_id != target.repository_id or other_target.pr_number != target.pr_number
                    or not _valid_target_contract(other_target) or path.parent != runs / other_target.key):
                raise EffectPending("同 PR 存在无效或错放的 run 登记，无法确认登记先后，须人工对账")
            if other_target.head_sha != target.head_sha:
                continue
            if other_target.registered_at_ns == target.registered_at_ns:
                raise EffectPending("同 head 存在并列登记时间的 run，无法确认登记先后，须人工对账")
            # 即使已找到更晚的有效登记，也要先排除其余登记损坏。
            superseded |= other_target.registered_at_ns > target.registered_at_ns
        return superseded

    def _publish_final(self, target: ReviewTarget, folder: Path, publisher: StatusPublisher, result: dict) -> dict:
        """最终发布门（新审汇总、中断续发、STALE 恢复共用）：在 PR 锁内确认同 head 没有更晚登记的
        attempt 再发布终态；有就记 STALE（原审查明细保留），由新 attempt 接手。"""
        with self._pr_lock(target.pr_number):
            if self._superseded_on_head(target):
                raise Stale("同 head 已有更晚登记的 attempt，本 run 结论不再发布")
            result["publication"] = publisher.publish(result["state"])
        _save(folder / "outcome.json", result)
        return result

    def _check_unpublished_reuse_activity(self, target: ReviewTarget, folder: Path, saved: dict) -> None:
        try:
            conflict = _reuse_dispatch_conflict(saved, folder, target, self.checkout_root)
        except (OSError, ValueError, RuntimeError) as error:
            raise EffectPending("沿用 PASS 的派发证据无法核查，须人工对账") from error
        if conflict:
            raise EffectPending(f"{conflict}，须人工对账，不发布")
        slots = [*self._reviewers(folder), _verifier_slot()]
        if self._dispatched_unfinished(folder, slots, target=target):
            raise EffectPending("沿用目录有活动监督进程或未确认终态的派发，须人工对账")

    def _resume_publication(self, target: ReviewTarget, folder: Path, publisher: StatusPublisher, saved: dict) -> dict:
        """outcome 已存在时：终态已发布的只对账（不重新判定、不改写）；尚未发布的按来源分别过门——
        真实双审重验工蜂证据和裁决后走 _publish_final；沿用结果重做准入，在 PR 锁内复核登记、来源和派发证据。
        登记不可核实或派发冲突时保留原裁决待对账；被取代或准入、来源、裁决不符时记 STALE，原裁决另存。"""
        publication = publisher.claim_terminal(saved)
        if publication is not None:
            sent_state = publication["state"]
            saved.update(publication=publication,
                         verdict=_TERMINAL_VERDICTS[sent_state], state=sent_state)
            _save(folder / "outcome.json", saved)
            return saved
        state = saved.get("state")
        if "reused_from" not in saved:
            if target.policy_version == POLICY and not _graded_contract(target):
                raise Stale("分级审查合同不符，拒绝续发")
            if _graded_contract(target):
                expected_slots = _expected_dispatched_slots(saved)
                if self._dispatched_unfinished(
                        folder, target=target, expected_dispatched=expected_slots,
                        ignore_missing_receipt={*self._reviewers(folder), *expected_slots}):
                    raise EffectPending("仍有已派发工蜂未确认终态或派发身份冲突，须人工对账")
            if _graded_contract(target) and not (saved.get("verdict") == "FAILED" and state == "error"
                                                 and "worker_digests" not in saved):
                verified = self._reverify_graded(target, folder, saved)
                if verified is None or verified[:2] != (saved.get("verdict"), state):
                    history = f"outcome.evidence-invalidated-{time.time_ns()}.json"
                    _save(folder / history, saved)
                    saved = {"run_id": target.run_id, "verdict": "FAILED", "state": "error", "target": saved["target"],
                             "reviews": saved.get("reviews", []), "verifier": saved.get("verifier"), "graded_round": None,
                             "dispatched_slots": sorted(expected_slots.union(self._dispatched_slots(folder))),
                             "failure_reason": "未发布终态在续跑前证据或裁决不一致", "invalidated_outcome": {"history": history}}
                    _save(folder / "outcome.json", saved)
            return self._publish_final(target, folder, publisher, saved)
        reused = saved["reused_from"]
        self._check_unpublished_reuse_activity(target, folder, saved)
        source_id = reused.get("run_id") if isinstance(reused, dict) else None
        source = self.reuse_source(target, saved_reuse=saved) if isinstance(source_id, str) and source_id else None
        admission = self.reuse_admission(target, source) if source is not None and source["run_id"] == source_id else None
        with self._pr_lock(target.pr_number):
            superseded = self._superseded_on_head(target)
            current = self.reuse_source(target, saved_reuse=saved) if not superseded and admission is not None else None
            self._check_unpublished_reuse_activity(target, folder, saved)
            source_target = _target_from_record(current["target"]) if current is not None else None
            if admission is not None and current is not None and current == source and source_target is not None:
                expected = _reuse_outcome(target, current, admission)
                fields = ["run_id", "verdict", "state", "reviews", "verifier", "failure_reason", "target", "worker_digests"]
                if _graded_contract(target):
                    fields.append("graded_round")
                # 未发布记录不用旧准入作证，发布前写回由当前部署与来源回执重新核实的准入。
                if (all(saved.get(k) == expected.get(k) for k in fields)
                        and saved.get("dispatched_slots", []) == expected.get("dispatched_slots", [])
                        and _reused_from_matches_source(reused, source_target, current)):
                    _save(folder / "outcome.json", expected)
                    expected["publication"] = publisher.publish("success", current["run_id"])
                    _save(folder / "outcome.json", expected)
                    return expected
            history = f"outcome.reuse-invalidated-{time.time_ns()}.json"
            _save(folder / history, saved)
            reason = ("同 head 已有更晚登记的 attempt，未续发沿用 success" if superseded else
                      "沿用在恢复时未通过准入、来源重验或裁决核对，未发布 success")
            result = {**saved, "verdict": "STALE", "reason": reason,
                      "invalidated_reuse": {"history": history}}
            _save(folder / "outcome.json", result)
            return result

    def _publish_reuse(self, target: ReviewTarget, folder: Path, publisher: StatusPublisher,
                       source: dict, admission: dict) -> dict:
        """在 _pr_lock 内调用：发布 pending、写 outcome、发布沿用 success。"""
        result = _reuse_outcome(target, source, admission)
        self._check_unpublished_reuse_activity(target, folder, result)
        publisher.publish("pending")
        _save(folder / "outcome.json", result)
        result["publication"] = publisher.publish("success", source["run_id"])
        _save(folder / "outcome.json", result)
        return result

    def run_reviewers(self, target: ReviewTarget, folder: Path) -> list[ReviewOutcome]:
        """全新派发时各 reviewer 并发（各用自己的 worker 目录和 checkout），全部结束后再汇总。
        已有任何 worker 状态即为恢复，按原顺序串行：第一位 FAILED 后不再派发新的 reviewer，但已派发的照样收养到终态
        （否则会在另一位仍在运行时写出 outcome）；已有核实派发时只收养，不补派任何发现者。待对账立即上抛。"""
        self._stop.clear()  # 同一实例上次被中断后，恢复不能卡在旧的停止标志上
        verifier_dispatched = _worker_dispatched(folder / _verifier_slot())
        if verifier_dispatched or any(os.path.lexists(folder / model) for model in MODELS):
            outcomes: list[ReviewOutcome] = []
            for model in MODELS:
                worker = folder / model
                if (not verifier_dispatched and not _worker_dispatched(worker)
                        and any(o.verdict == "FAILED" for o in outcomes)):
                    continue
                try:
                    if verifier_dispatched:
                        if _worker_dispatched(worker):
                            self._settle_dispatched(target, model, folder)
                        if (worker / "launch.json").exists():
                            outcomes.append(self._validate_worker(target, model, worker))
                        else:
                            outcomes.append(ReviewOutcome(model, "FAILED", None, "核实器已派发但发现者派发记录缺失"))
                    else:
                        outcomes.append(self.run_review(target, model, folder))
                except (EffectPending, _SourceObjectsMissing):
                    raise
                except Exception as error:
                    outcomes.append(ReviewOutcome(model, "FAILED", None, str(error)))
            return outcomes
        with ThreadPoolExecutor(max_workers=len(MODELS)) as pool:
            futures = [pool.submit(self.run_review, target, model, folder) for model in MODELS]
            try:
                wait(futures)
            except BaseException:
                # Ctrl-C 等落在主线程：通知线程不再等回执，已派发的 reviewer 之后按 launch 收养（与串行时一致）。
                self._stop.set()
                wait(futures)
                raise
        failures = [future.exception() for future in futures]
        # 进程表不可读禁止清理；待对账和缺对象必须保留 run，不写 FAILED。
        for priority in (_ProcessTableUnavailable, EffectPending):
            for failure in failures:
                if isinstance(failure, priority):
                    raise failure
        outcomes = []
        for model, future, failure in zip(MODELS, futures, failures, strict=True):
            if isinstance(failure, _SourceObjectsMissing) or (failure is not None and not isinstance(failure, Exception)):
                raise failure  # 与串行一致：待对账和中断不折算成 FAILED。
            outcomes.append(future.result() if failure is None else ReviewOutcome(model, "FAILED", None, str(failure)))
        return outcomes

    def review_pr(self, number: int, attempt: int = 1, *, expect_head: str | None = None,
                  expect_base: str | None = None, expect_run_id: str | None = None) -> dict:
        target = None
        try:
            target = self.target(number, attempt, expect_head=expect_head, expect_base=expect_base,
                                 expect_run_id=expect_run_id)
            return self._review_registered(target, expect_run_id)
        except _SourceObjectsMissing:
            if target is not None:
                self._record_source_sync_needed(target.run_id, target.pr_number, target.attempt,
                                                target.head_sha, target.base_sha)
            elif expect_run_id and expect_head and expect_base:
                self._record_source_sync_needed(expect_run_id, number, attempt, expect_head, expect_base)
            raise

    def _review_registered(self, target: ReviewTarget, expect_run_id: str | None) -> dict:
        assert self.gateway is not None
        folder = self.state_root / "runs" / target.key
        with _lock(folder, create=expect_run_id is None):
            if expect_run_id is not None and _read_registered_target(folder) != target:
                raise IdentityError("启动续跑前登记已变化")
            self._clear_source_sync_needed(target.run_id)
            outcome_path = folder / "outcome.json"
            has_outcome = os.path.lexists(outcome_path)
            if not has_outcome and _sent_terminal_states(folder):
                raise EffectPending("存在已发送终态 journal 但缺少 outcome.json，须人工对账")
            publisher = StatusPublisher(self.gateway, target, folder, self.state_root / "status-locks",
                                        checkout_root=self.checkout_root)
            saved = _read(outcome_path) if has_outcome else None
            if saved is not None:
                publisher._check_outcome_identity(saved)  # 漂移处理可能写 STALE，先确认本地结果的归属。
            outcomes: list[ReviewOutcome] | None = None
            expected_slots: set[str] = set()
            cleanup_allowed = True
            try:
                publisher.check_current()
                if saved is not None:
                    if saved.get("verdict") == "STALE":
                        # 不看原因文案：恢复时先对账已发送终态，未发送才重验。
                        return self.recover_stale(target, folder, publisher, saved)
                    return self._resume_publication(target, folder, publisher, saved)
                if target.policy_version == POLICY and not _graded_contract(target):
                    raise Stale("分级审查合同不符，不能继续执行")
                verifier_slot = _verifier_slot()
                worker = folder / verifier_slot
                expected_slots.update(self._dispatched_slots(folder))
                for slot in (*MODELS, verifier_slot):
                    self._check_untracked_slot_activity(target, folder, slot)
                verifier_dispatched = verifier_slot in expected_slots
                reuse = self.reusable(target) if target.reuse_planned and not verifier_dispatched else None
                if reuse is not None:
                    source, admission = reuse
                    with self._pr_lock(target.pr_number):
                        # 部署准入在锁外；锁内复核本次登记未被取代，且沿用来源未变，才发布。
                        if self._superseded_on_head(target):
                            raise Stale("同 head 已有更晚登记的 attempt，本 run 不再派发")
                        current = self.reuse_source(target)
                        if current is not None and current == source:
                            return self._publish_reuse(target, folder, publisher, source, admission)
                if target.reuse_planned and not verifier_dispatched and not any((folder / model).exists() for model in MODELS):
                    self.admit_space(target)  # 登记时因可沿用跳过了总准入，现在退回双审，补做
                if self._superseded_on_head(target):  # 已被同 head 更晚的 attempt 取代：不发 pending、不派模型
                    raise Stale("同 head 已有更晚登记的 attempt，本 run 不再派发")
                if not verifier_dispatched and any(not _worker_dispatched(folder / model) for model in MODELS):
                    # 只在发现者派发前准入；同一 run 的核实器不再过额度闸。
                    self.admit_quota()
                publisher.publish("pending")
                outcomes = self.run_reviewers(target, folder)
                dispatched_finders = {o.model for o in outcomes if o.verdict != "FAILED" or o.session_id or o.container_id}
                expected_slots.update(self._dispatched_slots(folder))
                dispatched_finders.update(expected_slots.intersection(MODELS))
                if verifier_dispatched:
                    dispatched_finders.update(MODELS)
                validated_finders = _validated_slots(outcomes)
                expected_slots.update(dispatched_finders | validated_finders)
                if self._dispatched_unfinished(folder, MODELS, target=target,
                                               expected_dispatched=dispatched_finders | validated_finders,
                                               ignore_missing_receipt=validated_finders):
                    raise EffectPending("仍有已派发 reviewer 未到终态，不派核实器，须人工对账")
                important = _important_for_verifier(outcomes)
                verifier = None
                if verifier_dispatched and (not important or not (worker / "launch.json").exists()):
                    self._settle_dispatched(target, verifier_slot, folder)
                    reason = "核实器已派发但缺少 launch.json" if important else "核实器派发与本轮发现不符"
                    verifier = ReviewOutcome(VERIFIER_MODEL, "FAILED", None, reason)
                elif important:
                    if not verifier_dispatched:
                        publisher.check_current()
                        if self._superseded_on_head(target):
                            raise Stale("同 head 已有更晚登记的 attempt，不再派发核实器")
                    try:
                        verifier = self.run_verifier(target, folder, important, pre_launch_check=publisher.check_current)
                    except (EffectPending, Stale, _SourceObjectsMissing):
                        raise
                    except Exception as error:
                        if _worker_dispatched(worker):
                            if _read_terminal_receipt(worker, target, require_dispatch_binding=True) is None:
                                raise EffectPending("核实器仍在途，暂无法观察进程") from error
                            if (worker / "launch.json").exists():
                                verifier = self._validate_worker(target, VERIFIER_MODEL, worker, role="verifier",
                                                                 prompt=self._verifier_prompt(target, important))
                            else:
                                verifier = ReviewOutcome(VERIFIER_MODEL, "FAILED", None, "核实器已派发但缺少 launch.json")
                        else:
                            self._check_untracked_slot_activity(target, folder, verifier_slot)
                            verifier = ReviewOutcome(VERIFIER_MODEL, "FAILED", None, str(error))
                required_slots = _validated_slots(outcomes, verifier)
                expected_slots.update(required_slots)
                if verifier is not None and (verifier.verdict != "FAILED" or verifier.session_id or verifier.container_id):
                    expected_slots.add(verifier_slot)
                # 已校验的回执消失交由摘要判证据丢失，但派发冲突或活动监督仍待对账。
                if self._dispatched_unfinished(folder, target=target, expected_dispatched=expected_slots,
                                               ignore_missing_receipt=required_slots):
                    raise EffectPending("仍有已派发 reviewer 未到终态，不汇总，须人工对账")
                verdict, state, decision, failure = _adjudicate_round(outcomes, verifier)
                digests = None
                try:
                    if _graded_contract(target):
                        digests = self._worker_digests(folder, required_slots)
                        _verify_validated_digests(outcomes, verifier, digests)
                except (OSError, IdentityError) as error:
                    verdict, state, decision = "FAILED", "error", None
                    if failure is None:
                        failure = f"工蜂证据缺失、不可摘要或不是常规文件：{error}"
                    digests = None
                result = {"run_id": target.run_id, "verdict": verdict, "state": state,
                          "target": asdict(target),
                          "dispatched_slots": sorted(expected_slots.union(self._dispatched_slots(folder))),
                          **_round_evidence(outcomes, verifier, decision, failure, digests)}
                _save(folder / "outcome.json", result)
                return self._publish_final(target, folder, publisher, result)
            except _ProcessTableUnavailable:
                cleanup_allowed = False
                raise
            except Stale as error:
                result = _read(folder / "outcome.json") if os.path.lexists(folder / "outcome.json") else {}
                if not result and outcomes is not None:
                    result = _round_evidence(outcomes, None, None, None, None)
                if result.get("verdict") in ("PASS", "BLOCK", "FAILED"):
                    result["stale_from_verdict"] = result["verdict"]
                if "dispatched_slots" not in result:
                    result["dispatched_slots"] = sorted(expected_slots.union(self._dispatched_slots(folder)))
                result.update(run_id=target.run_id, verdict="STALE", reason=str(error), target=asdict(target))
                _save(folder / "outcome.json", result)
                return result
            finally:
                # 进程表本轮已失读时不再尝试清理，避免短暂恢复后删掉待对账的现场。
                for slot in self._reviewers(folder) if cleanup_allowed else ():
                    worker = folder / slot
                    try:
                        if (worker / "prepare.json").exists():
                            if _read_terminal_receipt(worker, target, require_dispatch_binding=True) is not None:
                                self.cleanup_checkout(target, slot, folder)
                            elif not _worker_dispatched(worker):
                                self.cleanup_checkout(target, slot, folder, preparing=True)
                    except Exception:
                        pass  # 无法确认可回收时保留现场，不覆盖结果或在途异常。
                try:
                    run_checkouts = _checkout_run_dir(self.checkout_root, target)
                    if run_checkouts.is_dir() and not any(run_checkouts.iterdir()):
                        run_checkouts.rmdir()
                except (OSError, IdentityError):
                    pass

    def _worker_digests(self, folder: Path, required_slots: Collection[str] = ()) -> dict[str, dict[str, str]]:
        """已通过校验的槽位须保存全套原始证据；从不跟随符号链接。"""
        digests: dict[str, dict[str, str]] = {}
        for slot in (*MODELS, _verifier_slot()):
            try:
                with _open_evidence_directory(folder / slot) as directory:
                    for name in _EVIDENCE_FILES:
                        try:
                            raw = _read_evidence_file(directory, name)
                        except FileNotFoundError:
                            if slot in required_slots:
                                raise IdentityError(f"{slot} 缺少必需证据文件：{name}") from None
                            continue
                        digests.setdefault(slot, {})[name] = _evidence_digest(raw)
            except FileNotFoundError:
                if slot in required_slots:
                    raise IdentityError(f"{slot} 缺少证据目录") from None
        return digests

    def _reverify_graded(self, target: ReviewTarget, folder: Path, saved: dict) -> tuple[str, str, dict[str, Any]] | None:
        """以已绑定的回执重算分级裁决，确认证据与原记录一致。"""
        def dispatch_records_consistent(worker: Path) -> bool:
            launch = worker / "launch.json"
            return (launch.exists() and (worker / "receipt.json").exists()
                    and _recorded_supervisor_pids(worker, target, _read_worker_record(launch))[0] is not None)

        try:
            patch = _require_frozen_patch(self.source, target)
            recorded_digests = saved.get("worker_digests")
            if not recorded_digests or self._worker_digests(folder) != recorded_digests:
                return None
            outcomes = []
            for model in MODELS:
                worker = folder / model
                if not dispatch_records_consistent(worker):
                    return None
                outcomes.append(self._validate_worker(target, model, worker, patch=patch))
            important = _important_for_verifier(outcomes)
            worker = folder / _verifier_slot()
            verifier = None
            if important:
                if not dispatch_records_consistent(worker):
                    return None
                verifier = self._validate_worker(target, VERIFIER_MODEL, worker, role="verifier",
                                                 prompt=self._verifier_prompt(target, important), patch=patch)
            elif _worker_dispatched(worker):
                return None
            digests = self._worker_digests(folder, _validated_slots(outcomes, verifier))
            _verify_validated_digests(outcomes, verifier, digests)
            verdict, state, decision, failure = _adjudicate_round(outcomes, verifier)
            evidence = _round_evidence(outcomes, verifier, decision, failure, digests)
            recorded = {k: saved[k] for k in ("reviews", "verifier", "graded_round", "failure_reason", "worker_digests")
                        if k in saved}
            return (verdict, state, evidence) if evidence == recorded else None
        except _SourceObjectsMissing:
            raise
        except Exception:
            return None  # 不能完整重验就不采用原裁决。

    def recover_stale(self, target: ReviewTarget, folder: Path, publisher: StatusPublisher, saved: dict,
                      migration: dict | None = None, *, before_reverify: Callable[[], None] | None = None) -> dict:
        """受管恢复：旧版本把 GitHub 认证/传输失败误记为 STALE（双审完整却没发布终态）。
        不重跑模型：确认 PR 与 controller 仍是冻结目标后，已发送的终态只读认领，未发送的重验回执再发布。
        原 STALE 记录另存为历史。重验不满足就返回 STALE，
        并把磁盘 outcome 写回这份 STALE（带上本次拒绝原因 `recovery_refused`）——重试分支可能先把 `saved` 换成历史里更早的
        STALE 记录（见 migrate_stale 的 history 回退），这时磁盘上留着的是上一次迁移写下、未发布的终态，
        原样 `return saved` 不会动磁盘，返回值与磁盘就此分叉（#1944）。"""
        def refuse(reason: str) -> dict:
            refused = {**saved, "recovery_refused": reason}
            _save(folder / "outcome.json", refused)
            return refused

        publisher._check_outcome_identity(saved)
        try:
            publisher.check_current()  # 精确 head、base、目标与 controller；认证仍坏会上抛 EffectPending
        except Stale as error:
            return refuse(str(error))
        publication = publisher.claim_terminal(saved)
        if publication is not None:
            sent_state = publication["state"]
            history = f"outcome.stale-{time.time_ns()}.json"
            _save(folder / history, saved)
            result = {**saved, "run_id": target.run_id, "target": asdict(target),
                      "verdict": _TERMINAL_VERDICTS[sent_state], "state": sent_state, "publication": publication,
                      "recovered_from_stale": {"reason": saved.get("reason"), "history": history},
                      **({"migrated": migration} if migration is not None else {})}
            result.pop("stale_from_verdict", None)
            result.pop("recovery_refused", None)
            _save(folder / "outcome.json", result)
            return result
        state = saved.get("state")
        expected = saved.get("stale_from_verdict")
        if expected is None:
            expected = _TERMINAL_VERDICTS.get(str(state))
        graded = _graded_contract(target)
        if target.policy_version == POLICY and not graded:
            return refuse("分级审查合同不符，无法重验")
        expected_slots = _expected_dispatched_slots(saved)
        if self._dispatched_unfinished(
                folder, target=target, expected_dispatched=expected_slots,
                ignore_missing_receipt={*self._reviewers(folder), *expected_slots}):
            raise EffectPending("仍有已派发工蜂未确认终态或派发身份冲突，须人工对账")
        if before_reverify is not None:
            before_reverify()
        if graded:
            verified = self._reverify_graded(target, folder, saved)
            if verified is None or verified[:2] != (expected, state):
                return refuse("重验结果与原记录不一致")
            verdict, state, evidence = verified
        else:
            outcomes = []
            try:
                for model in MODELS:
                    worker = folder / model
                    if not (worker / "launch.json").exists() or not (worker / "receipt.json").exists():
                        return refuse(f"{model} 缺少 launch.json 或 receipt.json，无法重验")
                    outcomes.append(validate_review(
                        target, _read(worker / "launch.json"), _read(worker / "receipt.json"), worker, self.source))
            except (OSError, KeyError, ValueError, TypeError, IdentityError, subprocess.CalledProcessError):
                return refuse("发现者或核实器证据不可读取，无法重验")
            recorded_reviews = [(r.get("model"), r.get("verdict")) for r in saved.get("reviews", [])]
            if [(o.model, o.verdict) for o in outcomes] != recorded_reviews:
                return refuse("重验结果与原记录不一致")
            sessions = [o.session_id for o in outcomes if o.session_id]
            if len(sessions) != len(set(sessions)):
                return refuse("两独审复用了 session")
            containers = [o.container_id for o in outcomes if o.container_id]
            if not _containers_distinct(containers):
                return refuse("两独审复用了容器")
            verdict = ("FAILED" if any(o.verdict == "FAILED" for o in outcomes) else
                       "BLOCK" if any(o.verdict == "BLOCK" for o in outcomes) else "PASS")
            state = {"PASS": "success", "BLOCK": "failure", "FAILED": "error"}[verdict]
            evidence = {"reviews": [{"model": o.model, "verdict": o.verdict, "session_id": o.session_id,
                                     "reason": o.reason} for o in outcomes]}
        history = f"outcome.stale-{time.time_ns()}.json"
        _save(folder / history, saved)
        result = {"run_id": target.run_id, "verdict": verdict, "state": state, "target": asdict(target),
                  **evidence,
                  "dispatched_slots": (saved["dispatched_slots"] if "dispatched_slots" in saved
                                       else self._dispatched_slots(folder)),
                  "recovered_from_stale": {"reason": saved.get("reason"), "history": history},
                  **({"migrated": migration} if migration else {})}
        _save(folder / "outcome.json", result)
        return self._publish_final(target, folder, publisher, result)

    def migrate_stale(self, number: int, attempt: int) -> dict:
        """显式受管迁移：新部署的 controller 认回旧 STALE run 的已发送终态，或重验后补发未发送终态。
        发布者身份取正在执行的代码（干净、已通过部署准入），与原审查 controller 分开记录，不冒充旧 controller；
        仅补发前重验回执与取代关系，不重跑模型。迁移出的结论不作为沿用来源。"""
        assert self.gateway is not None
        current = load_target(self.gateway, number)
        matches = [p for p in (self.state_root / "runs").glob(
                   f"r{current['repository_id']}-p{number}-{current['base_sha']}-{current['head_sha']}-*-a{attempt}/target.json")]
        if len(matches) != 1:
            raise IdentityError("当前 PR base/head 下找不到唯一的该 attempt 旧 run")
        folder = matches[0].parent
        target = _read_registered_target(folder)
        publisher_head = check_controller()
        if publisher_head == target.controller_code_head:
            return self.review_pr(number, attempt)  # controller 未变：普通的同 controller 恢复
        admission = self._deployment_admission(publisher_head)
        if admission is None:
            raise IdentityError("当前发布者未通过部署准入，不迁移")
        if not _graded_contract(target):
            raise IdentityError("审查 policy 或合同已变更，须新审，不迁移")
        with _lock(folder):
            saved = _read(folder / "outcome.json") if os.path.lexists(folder / "outcome.json") else {}
            if saved.get("migrated") and "publication" not in saved:
                # 上次迁移已重验并写下结论，但发布中途失败（认证或传输）：取回原 STALE 记录从头再迁移。
                saved = _read(folder / saved["recovered_from_stale"]["history"])
            if saved.get("verdict") != "STALE":
                raise IdentityError("只迁移未发布终态的 STALE run")

            def check_finder_prompts() -> None:
                expected_prompt = review_prompt(target, _changed_files(self.source, target))
                for model in MODELS:
                    launch = folder / model / "launch.json"
                    if not launch.exists() or _read(launch).get("prompt") != expected_prompt:
                        raise IdentityError("原审查不是在当前审查合同下产生（模型或提示词不同），须新审，不迁移")

            publisher = StatusPublisher(self.gateway, target, folder, self.state_root / "status-locks",
                                        controller=publisher_head, checkout_root=self.checkout_root)
            migration = {"review_controller": target.controller_code_head, "publisher_controller": publisher_head,
                         "publisher_admission": admission}
            try:
                return self.recover_stale(target, folder, publisher, saved, migration,
                                          before_reverify=check_finder_prompts)
            except Stale as error:
                refused = {**saved, "migration_refused": str(error)}
                _save(folder / "outcome.json", refused)  # 已写下的迁移结论作废，磁盘回到 STALE
                return refused

    def status(self, number: int) -> list[dict]:
        return [row for _, row in self._status_entries(number)]

    def _status_entries(self, number: int) -> list[tuple[Path, dict]]:
        if number <= 0:
            raise ValueError("PR 号必须是正整数")
        return [(p.parent, {"target": _read(p), "outcome": _read(p.with_name("outcome.json"))
                           if os.path.lexists(p.with_name("outcome.json")) else None})
                for p in sorted((self.state_root / "runs").glob(f"r*-p{number}-*/target.json"))]

    def reconcile(self, run_id: str, note: str) -> dict:
        if not note.strip() or not re.fullmatch(r"[a-f0-9-]{36}", run_id):
            raise ValueError("需精确 run-id 和已核实的对账事实")
        matches = [p for p in (self.state_root / "runs").glob("*/target.json") if _read(p)["run_id"] == run_id]
        if len(matches) != 1:
            raise IdentityError("run-id 不唯一或不存在")
        folder = matches[0].parent
        with _lock(folder):
            journal = _StatusJournal(folder)
            with _open_effects_directory(folder) as dir_fd:
                pending = [] if dir_fd is None else [
                    name.removesuffix(".json") for name in os.listdir(dir_fd) if name.endswith(".json")
                    and (record := _load_journal_file(dir_fd, name.removesuffix(".json"))) is not None
                    and record["state"] == "pending"
                ]
            if len(pending) != 1:
                raise EffectPending("没有唯一待对账的状态写")
            return journal.reconcile_not_applied(pending[0], note)


def load_identity(config: Path, private_key: Path) -> AppIdentity:
    """发布状态所用的 App 身份。config 是仓库外的非秘密 JSON，字段恰为 DEFAULT_IDENTITY 的四个；
    config 不存在时用 DEFAULT_IDENTITY；存在（含悬空符号链接）但读不了或不合格就拒绝，不回退缺省。"""
    if not config.is_absolute():
        raise IdentityError("App 身份配置必须通过绝对文件路径明确指定")
    values: Any = DEFAULT_IDENTITY
    if os.path.lexists(config):
        directory = config.resolve().parent
        if any((ancestor / ".git").exists() for ancestor in (directory, *directory.parents)):
            raise IdentityError("App 身份配置必须保存在所有 Git 检出之外")
        try:
            values = json.loads(config.read_text(encoding="utf-8"))
        except (OSError, ValueError, RecursionError):
            raise IdentityError("无法读取 App 身份配置") from None
        if not isinstance(values, dict) or set(values) != set(DEFAULT_IDENTITY):
            raise IdentityError("App 身份配置字段必须恰为 " + ", ".join(sorted(DEFAULT_IDENTITY)))
        if type(values["app_slug"]) is not str:
            raise IdentityError("App slug 格式不正确")
    return AppIdentity(values["app_id"], values["installation_id"], REPOSITORY_ID, REPOSITORY,
                       values["app_slug"], private_key, values["installation_permissions"])


def parse_positive_int(value: str) -> int:
    """审查命令和进程识别共用的 ASCII 正整数语法。"""
    if re.fullmatch(r"[0-9]+", value, re.ASCII) is not None:
        try:
            number = int(value)
        except ValueError:
            pass  # 超出 Python 的整数字符串长度限制。
        else:
            if number > 0:
                return number
    raise ValueError("必须为正整数")


def _positive(value: str) -> int:
    try:
        return parse_positive_int(value)
    except ValueError as error:
        raise argparse.ArgumentTypeError(str(error)) from None


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(prog="pilot1742.external_review")
    sub = parser.add_subparsers(dest="command", required=True)
    review = sub.add_parser("review-pr")
    review.add_argument("--pr", required=True, type=_positive)
    review.add_argument("--attempt", type=_positive, default=1)
    review.add_argument("--expect-head")
    review.add_argument("--expect-base")
    review.add_argument("--expect-run-id")
    review.add_argument("--private-key", required=True, type=Path)
    migrate = sub.add_parser("migrate-stale", help="新部署对账旧 STALE run 的终态，未发送的经重验后补发")
    migrate.add_argument("--pr", required=True, type=_positive)
    migrate.add_argument("--attempt", type=_positive, default=1)
    migrate.add_argument("--private-key", required=True, type=Path)
    status_cmd = sub.add_parser("status")
    status_cmd.add_argument("--pr", required=True, type=_positive)
    reconcile = sub.add_parser("reconcile")
    reconcile.add_argument("--run-id", required=True)
    reconcile.add_argument("--note", required=True)
    args = parser.parse_args(argv)
    result: dict | list[dict]
    try:
        if args.command in ("review-pr", "migrate-stale"):
            identity = load_identity(IDENTITY_CONFIG, args.private_key)
            with GitHubAppClient(identity, permissions=TOKEN_PERMISSIONS) as client:
                client.verify()
                lane = ExternalReview(RepoGateway(client))
                result = (lane.review_pr(args.pr, args.attempt, expect_head=args.expect_head,
                                         expect_base=args.expect_base, expect_run_id=args.expect_run_id)
                          if args.command == "review-pr"
                          else lane.migrate_stale(args.pr, args.attempt))
        else:
            lane = ExternalReview(None)  # 本地 status、对账不获取或读取任何凭据。
            result = lane.status(args.pr) if args.command == "status" else lane.reconcile(args.run_id, args.note)
        print(json.dumps(result, ensure_ascii=False, indent=2))
        return 0 if not isinstance(result, dict) or result.get("verdict", "PASS") == "PASS" else 1
    except (IdentityError, EffectPending, ValueError, OSError) as error:
        print(str(error), file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
