"""#1928：审查发现的分级、核实与轮次裁决。"""

import hashlib
import json
import re
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from itertools import chain
from types import MappingProxyType
from typing import Any, Literal, cast

from .domain import parse_sha

MAX_CONVERGENCE_ROUNDS = 4
CONVERGENCE_CAP_MESSAGE = "已 3 轮未收敛，请重新考虑方案"
Severity = Literal["重要", "细节", "原本就有"]
VerifyStatus = Literal["成立", "不成立"]
FinalVerdict = Literal["PASS", "BLOCK", "BLOCK_CONVERGENCE_CAP", "FAILED"]
_RANK = {"重要": 0, "细节": 1, "原本就有": 2}
_FINDING_ID = re.compile(r"F[1-9]\d{0,9}", re.ASCII)
_EMPTY_POSTED_IDS: Mapping[str, str] = MappingProxyType({})


class PolicyProtocolError(ValueError):
    """审查输出不满足协议，不能用于裁决。"""


def _require_sequence(value: Any, label: str) -> Sequence[Any]:
    if not isinstance(value, Sequence) or isinstance(value, (str, bytes, bytearray, Mapping)):
        raise PolicyProtocolError(f"{label} 必须是序列，不接受字符串、字节串或映射")
    return value


def _require_mapping(value: Any, label: str) -> None:
    if not isinstance(value, Mapping):
        raise PolicyProtocolError(f"{label} 必须是映射")


def _require_utf8(text: str, label: str) -> None:
    if not isinstance(text, str):
        raise PolicyProtocolError(f"{label} 必须是字符串")
    try:
        text.encode("utf-8")
    except UnicodeEncodeError as exc:
        raise PolicyProtocolError(f"{label} 含无效 Unicode 代理码点") from exc


def _require_sha(value: str, label: str) -> None:
    _require_utf8(value, label)
    try:
        parse_sha(value)
    except ValueError:
        raise PolicyProtocolError(f"{label} 必须是完整 40 位十六进制提交 SHA") from None


@dataclass(frozen=True)
class GradedFinding:
    id: str
    severity: Severity
    location: str
    category: str
    scenario: str
    raw: str
    sources: tuple[str, ...]
    fingerprint: str

    def __post_init__(self) -> None:
        object.__setattr__(self, "sources", tuple(_require_sequence(self.sources, "发现来源")))
        for label, value in (
            ("发现编号", self.id), ("发现级别", self.severity), ("发现位置", self.location),
            ("发现类别", self.category), ("失败场景", self.scenario), ("发现原文", self.raw),
            ("发现指纹", self.fingerprint),
        ):
            _require_utf8(value, label)
        for source in self.sources:
            _require_utf8(source, "发现来源")
        if not (
            self.severity in ("重要", "细节", "原本就有") and self.scenario.strip()
            and self.sources and all(s.strip() for s in self.sources)
            and (not self.id or re.fullmatch(_FINDING_ID, self.id))
            and self.fingerprint == finding_fingerprint(self.location, self.category, self.scenario)
        ):
            raise PolicyProtocolError("分级发现的编号、级别、场景、来源或指纹无效")


@dataclass(frozen=True)
class VerifiedJudgment:
    finding_id: str
    status: VerifyStatus
    evidence: str

    def __post_init__(self) -> None:
        _require_utf8(self.finding_id, "核实编号")
        _require_utf8(self.status, "核实状态")
        _require_utf8(self.evidence, "核实证据")
        if not (re.fullmatch(_FINDING_ID, self.finding_id) and self.status in ("成立", "不成立") and self.evidence.strip()):
            raise PolicyProtocolError("核实结论的编号、状态或证据无效")


@dataclass(frozen=True)
class PriorRound:
    """已完成的裁决；round_number 为从 1 起算的历史轮次编号。"""

    round_number: int
    head_sha: str
    merge_base_sha: str
    verdict: Literal["PASS", "BLOCK", "BLOCK_CONVERGENCE_CAP"]
    open_important: tuple[GradedFinding, ...]
    posted_ids: Mapping[str, str]

    def __post_init__(self) -> None:
        object.__setattr__(self, "open_important", tuple(_require_sequence(self.open_important, "未解除重要发现")))
        _require_mapping(self.posted_ids, "已发布编号")
        _require_sha(self.head_sha, "历史 head SHA")
        _require_sha(self.merge_base_sha, "历史 merge base SHA")
        _require_utf8(self.verdict, "历史裁决")
        if type(self.round_number) is not int or self.round_number < 1:
            raise PolicyProtocolError("历史轮次必须为正整数")
        if self.verdict not in ("PASS", "BLOCK", "BLOCK_CONVERGENCE_CAP"):
            raise PolicyProtocolError("历史裁决必须为 PASS、BLOCK 或 BLOCK_CONVERGENCE_CAP")
        if self.verdict == "PASS":
            if self.open_important:
                raise PolicyProtocolError("PASS 不能保留未解除的重要发现")
        elif not self.open_important or any(
            not isinstance(finding, GradedFinding) or finding.severity != "重要"
            for finding in self.open_important
        ):
            raise PolicyProtocolError("阻断裁决必须保留至少一条未解除的分级重要发现")
        if len({f.fingerprint for f in self.open_important}) != len(self.open_important):
            raise PolicyProtocolError("未解除重要发现的指纹重复")
        posted_ids = _collect_posted_ids(self.posted_ids.items())
        _collect_posted_ids(chain(posted_ids.items(), _numbered_ids(self.open_important)))
        object.__setattr__(self, "posted_ids", MappingProxyType(posted_ids))


@dataclass(frozen=True)
class RoundPlan:
    """轮次按连续未收敛次数计算；合并用保留编号，判断是否待发布用已发布编号。"""

    round_number: int
    incremental_from: str | None
    open_important: tuple[GradedFinding, ...]
    posted_ids: Mapping[str, str]
    reserved_ids: Mapping[str, str] = field(default_factory=lambda: _EMPTY_POSTED_IDS)

    def __post_init__(self) -> None:
        open_important = tuple(_require_findings(self.open_important, "未解除重要发现"))
        _require_mapping(self.posted_ids, "已发布编号")
        _require_mapping(self.reserved_ids, "已保留编号")
        posted_ids = _collect_posted_ids(self.posted_ids.items())
        reserved_ids = _collect_posted_ids(
            chain(posted_ids.items(), self.reserved_ids.items(), _numbered_ids(open_important)),
        )
        object.__setattr__(self, "open_important", open_important)
        object.__setattr__(self, "posted_ids", MappingProxyType(posted_ids))
        object.__setattr__(self, "reserved_ids", MappingProxyType(reserved_ids))


@dataclass(frozen=True)
class RoundDecision:
    """评论发布成功后，将更新后的编号映射传给下一轮。"""

    verdict: FinalVerdict
    state: Literal["success", "failure", "error"]
    description: str
    confirmed_important: tuple[GradedFinding, ...]
    non_blocking: tuple[GradedFinding, ...]
    new_to_post: tuple[GradedFinding, ...]
    verified: dict[str, VerifiedJudgment]
    updated_posted_ids: dict[str, str]


def finding_fingerprint(location: str, category: str, scenario: str) -> str:
    _require_utf8(location, "发现位置")
    _require_utf8(category, "发现类别")
    _require_utf8(scenario, "失败场景")
    fields = [location.strip(), category.strip() or "general", scenario.strip()]
    return hashlib.sha256(json.dumps(fields, ensure_ascii=False).encode("utf-8")).hexdigest()[:16]


def _parse_unique_json_object(raw: str) -> dict[str, Any]:
    def unique_pairs(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
        obj: dict[str, Any] = {}
        for key, value in pairs:
            if key in obj:
                raise PolicyProtocolError("审查元素的 JSON 对象含重复键")
            obj[key] = value
        return obj

    def reject_constant(_: str) -> None:
        raise PolicyProtocolError("审查元素含非法 JSON 常量")

    try:
        obj = json.loads(raw, object_pairs_hook=unique_pairs, parse_constant=reject_constant)
    except PolicyProtocolError:
        raise
    except (ValueError, RecursionError) as exc:
        raise PolicyProtocolError("审查元素不是有效的 JSON") from exc
    if not isinstance(obj, dict):
        raise PolicyProtocolError("审查元素必须是 JSON 对象")
    return obj


def _parse_string_fields(raw: str, keys: set[str]) -> dict[str, str]:
    _require_utf8(raw, "审查元素原文")
    obj = _parse_unique_json_object(raw)
    if obj.keys() != keys or not all(isinstance(value, str) for value in obj.values()):
        raise PolicyProtocolError("审查元素的 JSON 对象必须恰好包含规定的字符串字段")
    for key, value in obj.items():
        _require_utf8(value, f"审查字段 {key}")
    return obj


def parse_finder_findings(model: str, verdict: str, raw_findings: Sequence[str]) -> tuple[GradedFinding, ...]:
    _require_sequence(raw_findings, "发现原文")
    _require_utf8(model, "发现者模型")
    _require_utf8(verdict, "发现者结论")
    if not model.strip():
        raise PolicyProtocolError("发现者模型不能为空")
    if verdict not in ("PASS", "BLOCK"):
        raise PolicyProtocolError("发现者结论必须为 PASS 或 BLOCK")
    findings: list[GradedFinding] = []
    for raw in raw_findings:
        _require_utf8(raw, "发现原文")
        body = raw.strip()
        if not body:
            continue
        if body.startswith("{"):
            fields = _parse_string_fields(body, {"severity", "location", "category", "scenario"})
            severity = cast(Severity, fields["severity"])
            location = fields["location"].strip()
            category = fields["category"].strip() or "general"
            scenario = fields["scenario"].strip()
        elif verdict == "BLOCK":
            severity, location, category, scenario = "重要", "", "general", body
        else:
            raise PolicyProtocolError("PASS 发现必须使用结构化 JSON 对象声明级别")
        fingerprint = finding_fingerprint(location, category, scenario)
        findings.append(GradedFinding("", severity, location, category, scenario, raw, (model,), fingerprint))
    if verdict == "BLOCK" and not findings:
        raise PolicyProtocolError("BLOCK 结论缺少具体发现")
    return tuple(findings)


def _sort_key(f: GradedFinding) -> tuple[int, str, str, str]:
    return _RANK[f.severity], f.location, f.category, f.fingerprint


def _collect_posted_ids(pairs: Iterable[tuple[str, str]]) -> dict[str, str]:
    by_fingerprint: dict[str, str] = {}
    by_id: dict[str, str] = {}
    for fingerprint, finding_id in pairs:
        _require_utf8(fingerprint, "已发布发现指纹")
        _require_utf8(finding_id, "已发布发现编号")
        if not (fingerprint.strip() and re.fullmatch(_FINDING_ID, finding_id)):
            raise PolicyProtocolError("发布记录的指纹或编号无效")
        if (by_fingerprint.setdefault(fingerprint, finding_id) != finding_id
                or by_id.setdefault(finding_id, fingerprint) != fingerprint):
            raise PolicyProtocolError("发布记录的指纹与编号冲突")
    return by_fingerprint


def _require_findings(findings: Sequence[GradedFinding], label: str) -> Sequence[GradedFinding]:
    _require_sequence(findings, label)
    if any(not isinstance(finding, GradedFinding) for finding in findings):
        raise PolicyProtocolError(f"{label}中的每项必须是分级发现")
    return findings


def _numbered_ids(findings: Iterable[GradedFinding]) -> Iterable[tuple[str, str]]:
    return ((f.fingerprint, f.id) for f in findings if f.id)


def merge_and_dedupe_findings(
    per_model: Sequence[Sequence[GradedFinding]], existing_ids: Mapping[str, str] = _EMPTY_POSTED_IDS,
) -> tuple[GradedFinding, ...]:
    """先收齐保留编号，再按级别合并；未胜出的同指纹发现也可提供既有编号。"""
    _require_sequence(per_model, "各模型的发现")
    _require_mapping(existing_ids, "已有编号")
    findings = tuple(chain.from_iterable(_require_findings(group, "单个模型的发现") for group in per_model))
    reserved = _collect_posted_ids(chain(existing_ids.items(), _numbered_ids(findings)))
    next_id = max((int(fid[1:]) for fid in reserved.values()), default=0) + 1
    merged: dict[str, GradedFinding] = {}
    for finding in findings:
        previous = merged.get(finding.fingerprint)
        if previous is not None:
            strongest = min(previous, finding, key=lambda f: (*_sort_key(f), f.scenario, f.raw))
            finding = replace(strongest, sources=tuple(sorted(set(previous.sources + finding.sources))))
        merged[finding.fingerprint] = finding
    numbered: list[GradedFinding] = []
    for finding in sorted(merged.values(), key=_sort_key):
        finding_id = reserved.get(finding.fingerprint)
        if finding_id is None:
            finding_id = f"F{next_id}"
            next_id += 1
        numbered.append(replace(finding, id=finding_id))
    return tuple(numbered)


def important_candidates(findings: Sequence[GradedFinding]) -> tuple[GradedFinding, ...]:
    return tuple(f for f in _require_findings(findings, "分级发现") if f.severity == "重要")


def parse_verifier_judgments(expected_ids: Sequence[str], raw_judgments: Sequence[str]) -> dict[str, VerifiedJudgment]:
    _require_sequence(expected_ids, "待核实编号")
    _require_sequence(raw_judgments, "核实结论")
    expected: set[str] = set()
    for fid in expected_ids:
        _require_utf8(fid, "待核实编号")
        if not re.fullmatch(_FINDING_ID, fid) or fid in expected:
            raise PolicyProtocolError("待核实编号格式无效或有重复")
        expected.add(fid)
    parsed: dict[str, VerifiedJudgment] = {}
    for raw in raw_judgments:
        fields = _parse_string_fields(raw, {"finding_id", "status", "evidence"})
        finding_id = fields["finding_id"]
        judgment = VerifiedJudgment(finding_id, cast(VerifyStatus, fields["status"]), fields["evidence"].strip())
        if finding_id not in expected or finding_id in parsed:
            raise PolicyProtocolError("核实结论含未知或重复编号")
        parsed[finding_id] = judgment
    if parsed.keys() != expected:
        raise PolicyProtocolError("重要发现缺少核实结论")
    return parsed


def plan_round(
    prior_rounds: Sequence[PriorRound], current_head_sha: str, current_merge_base_sha: str,
    is_strict_ancestor: Callable[[str, str], bool],
) -> RoundPlan:
    _require_sequence(prior_rounds, "历史轮次")
    _require_sha(current_head_sha, "当前 head SHA")
    _require_sha(current_merge_base_sha, "当前 merge base SHA")
    if not callable(is_strict_ancestor):
        raise PolicyProtocolError("祖先查询必须可调用")
    if any(not isinstance(prior, PriorRound) for prior in prior_rounds):
        raise PolicyProtocolError("历史轮次中的每项必须是已完成的裁决")
    if any(prior.round_number != number for number, prior in enumerate(prior_rounds, 1)):
        raise PolicyProtocolError("历史轮次必须从 1 连续编号")
    posted_ids = _collect_posted_ids(pair for prior in prior_rounds for pair in prior.posted_ids.items())
    historical_open = chain.from_iterable(prior.open_important for prior in prior_rounds)
    reserved_ids = _collect_posted_ids(chain(posted_ids.items(), _numbered_ids(historical_open)))
    previous = prior_rounds[-1] if prior_rounds else None
    incremental = None
    if (
        previous is not None and previous.merge_base_sha == current_merge_base_sha
        and previous.head_sha != current_head_sha and is_strict_ancestor(previous.head_sha, current_head_sha)
    ):
        incremental = previous.head_sha
    streak = 0
    for prior in reversed(prior_rounds):
        if prior.verdict == "PASS":
            break
        streak += 1
    return RoundPlan(
        streak + 1, incremental, previous.open_important if previous else (), posted_ids, reserved_ids,
    )


def evaluate_round(
    round_number: int, merged_findings: Sequence[GradedFinding], verified: Mapping[str, VerifiedJudgment],
    posted_ids: Mapping[str, str] = _EMPTY_POSTED_IDS,
    reserved_ids: Mapping[str, str] = _EMPTY_POSTED_IDS,
) -> RoundDecision:
    _require_mapping(verified, "核实结论")
    _require_mapping(posted_ids, "已发布编号")
    _require_mapping(reserved_ids, "已保留编号")
    if type(round_number) is not int or round_number < 1:
        raise PolicyProtocolError("轮次必须为正整数")
    important = important_candidates(merged_findings)
    current_ids = {f.fingerprint: f.id for f in merged_findings}
    if len(current_ids) != len(merged_findings):
        raise PolicyProtocolError("本轮发现指纹重复，必须先合并去重")
    _collect_posted_ids(chain(posted_ids.items(), reserved_ids.items(), current_ids.items()))
    ids = {f.id for f in important}
    if set(verified) != ids or any(
        not isinstance(judgment, VerifiedJudgment) or key != judgment.finding_id
        for key, judgment in verified.items()
    ):
        raise PolicyProtocolError("重要发现与核实结论必须逐条对应")
    confirmed = tuple(f for f in important if verified[f.id].status == "成立")
    non_blocking = tuple(f for f in merged_findings if f.severity != "重要")
    new_to_post = tuple(f for f in (*confirmed, *non_blocking) if f.fingerprint not in posted_ids)
    updated_posted_ids = {**posted_ids, **{f.fingerprint: f.id for f in new_to_post}}
    verdict: FinalVerdict
    if not confirmed:
        verdict, description = "PASS", "无核实成立的重要发现"
    elif round_number >= MAX_CONVERGENCE_ROUNDS:
        verdict, description = "BLOCK_CONVERGENCE_CAP", CONVERGENCE_CAP_MESSAGE
    else:
        verdict, description = "BLOCK", f"{len(confirmed)} 条重要发现经核实成立（第 {round_number} 轮）"
    return RoundDecision(verdict, "failure" if confirmed else "success", description,
                         confirmed, non_blocking, new_to_post, dict(verified), updated_posted_ids)
