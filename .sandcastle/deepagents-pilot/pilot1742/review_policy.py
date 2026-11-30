"""#1928：审查发现的分级、核实与轮次裁决。"""

import hashlib
import json
import re
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from itertools import chain
from types import MappingProxyType
from typing import Literal, TypeVar, cast

from .domain import parse_sha

MAX_CONVERGENCE_ROUNDS = 4
CONVERGENCE_CAP_MESSAGE = "已 3 轮未收敛，请重新考虑方案"

Severity = Literal["重要", "细节", "原本就有"]
VerifyStatus = Literal["成立", "不成立"]
FinalVerdict = Literal["PASS", "BLOCK", "BLOCK_CONVERGENCE_CAP", "FAILED"]

_RANK = {"重要": 0, "细节": 1, "原本就有": 2}
_FINDING_ID = re.compile(r"F[1-9]\d{0,9}", re.ASCII)
_EMPTY_IDS: Mapping[str, str] = MappingProxyType({})
_T = TypeVar("_T")
_K = TypeVar("_K")
_V = TypeVar("_V")


class PolicyProtocolError(ValueError):
    """输入不满足审查协议，不能用于裁决。"""


def _require_sequence(value: Sequence[_T], label: str) -> Sequence[_T]:
    if not isinstance(value, Sequence) or isinstance(value, (str, bytes, bytearray, Mapping)):
        raise PolicyProtocolError(f"{label}必须是序列，不接受字符串、字节串或映射")
    return value


def _require_mapping(value: Mapping[_K, _V], label: str) -> Mapping[_K, _V]:
    if not isinstance(value, Mapping):
        raise PolicyProtocolError(f"{label}必须是映射")
    return value


def _require_utf8(text: object, label: str) -> None:
    if not isinstance(text, str):
        raise PolicyProtocolError(f"{label}必须是字符串")
    try:
        text.encode("utf-8")
    except UnicodeEncodeError as exc:
        raise PolicyProtocolError(f"{label}含无效 Unicode 代理码点") from exc


def _require_sha(value: str, label: str) -> None:
    _require_utf8(value, label)
    try:
        parse_sha(value)
    except ValueError:
        raise PolicyProtocolError(f"{label}必须是完整 40 位小写十六进制提交 SHA") from None


def _collect_known_ids(pairs: Iterable[tuple[str, str]]) -> dict[str, str]:
    by_fingerprint: dict[str, str] = {}
    by_id: dict[str, str] = {}
    for fingerprint, finding_id in pairs:
        _require_utf8(fingerprint, "发现指纹")
        _require_utf8(finding_id, "发现编号")
        if not fingerprint.strip() or not _FINDING_ID.fullmatch(finding_id):
            raise PolicyProtocolError("发现指纹或编号无效")
        if (by_fingerprint.setdefault(fingerprint, finding_id) != finding_id
                or by_id.setdefault(finding_id, fingerprint) != fingerprint):
            raise PolicyProtocolError("发现指纹与编号的对应关系冲突")
    return by_fingerprint


def finding_fingerprint(location: str, category: str, scenario: str) -> str:
    _require_utf8(location, "发现位置")
    _require_utf8(category, "发现类别")
    _require_utf8(scenario, "失败场景")
    fields = [location.strip(), category.strip() or "general", scenario.strip()]
    payload = json.dumps(fields, ensure_ascii=False, separators=(",", ":"))
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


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
        sources = tuple(_require_sequence(self.sources, "发现来源"))
        for label, value in (
            ("发现编号", self.id), ("发现级别", self.severity), ("发现位置", self.location),
            ("发现类别", self.category), ("失败场景", self.scenario), ("发现原文", self.raw),
            ("发现指纹", self.fingerprint),
        ):
            _require_utf8(value, label)
        for source in sources:
            _require_utf8(source, "发现来源")
        if not (
            self.severity in ("重要", "细节", "原本就有") and self.scenario.strip()
            and sources and all(source.strip() for source in sources)
            and (not self.id or _FINDING_ID.fullmatch(self.id))
            and self.fingerprint == finding_fingerprint(self.location, self.category, self.scenario)
        ):
            raise PolicyProtocolError("分级发现的编号、级别、场景、来源或指纹无效")
        object.__setattr__(self, "sources", sources)


@dataclass(frozen=True)
class VerifiedJudgment:
    finding_id: str
    status: VerifyStatus
    evidence: str

    def __post_init__(self) -> None:
        _require_utf8(self.finding_id, "核实编号")
        _require_utf8(self.status, "核实状态")
        _require_utf8(self.evidence, "核实证据")
        if not (
            _FINDING_ID.fullmatch(self.finding_id)
            and self.status in ("成立", "不成立") and self.evidence.strip()
        ):
            raise PolicyProtocolError("核实结论的编号、状态或证据无效")


def _require_findings(findings: Sequence[GradedFinding], label: str) -> Sequence[GradedFinding]:
    _require_sequence(findings, label)
    if any(not isinstance(finding, GradedFinding) for finding in findings):
        raise PolicyProtocolError(f"{label}中的每项必须是分级发现")
    return findings


def _freeze_round_inputs(
    open_important: Sequence[GradedFinding], known_ids: Mapping[str, str],
) -> tuple[tuple[GradedFinding, ...], Mapping[str, str]]:
    findings = tuple(_require_findings(open_important, "未解除重要发现"))
    ids = _collect_known_ids(_require_mapping(known_ids, "已知编号").items())
    seen: set[str] = set()
    for finding in findings:
        if (finding.severity != "重要" or not finding.id or finding.fingerprint in seen
                or ids.get(finding.fingerprint) != finding.id):
            raise PolicyProtocolError("未解除的重要发现必须去重，且与已知编号一致")
        seen.add(finding.fingerprint)
    return findings, MappingProxyType(ids)


@dataclass(frozen=True)
class PriorRound:
    """已完成的裁决，轮次为从 1 起算的历史序号。"""

    round_number: int
    head_sha: str
    merge_base_sha: str
    verdict: Literal["PASS", "BLOCK", "BLOCK_CONVERGENCE_CAP"]
    open_important: tuple[GradedFinding, ...]
    known_ids: Mapping[str, str]

    def __post_init__(self) -> None:
        _require_sha(self.head_sha, "历史 head SHA")
        _require_sha(self.merge_base_sha, "历史 merge base SHA")
        _require_utf8(self.verdict, "历史裁决")
        if type(self.round_number) is not int or self.round_number < 1:
            raise PolicyProtocolError("历史轮次必须为正整数")
        if self.verdict not in ("PASS", "BLOCK", "BLOCK_CONVERGENCE_CAP"):
            raise PolicyProtocolError("历史裁决必须为 PASS、BLOCK 或 BLOCK_CONVERGENCE_CAP")
        findings, ids = _freeze_round_inputs(self.open_important, self.known_ids)
        if self.verdict == "PASS":
            if findings:
                raise PolicyProtocolError("PASS 不能保留未解除的重要发现")
        elif not findings:
            raise PolicyProtocolError("阻断裁决必须保留至少一条未解除的重要发现")
        object.__setattr__(self, "open_important", findings)
        object.__setattr__(self, "known_ids", ids)


@dataclass(frozen=True)
class RoundPlan:
    """本轮编号为连续未收敛次数加一；上轮未解除的发现必须再次核实。"""

    round_number: int
    incremental_from: str | None
    open_important: tuple[GradedFinding, ...]
    known_ids: Mapping[str, str]

    def __post_init__(self) -> None:
        if type(self.round_number) is not int or self.round_number < 1:
            raise PolicyProtocolError("轮次必须为正整数")
        if self.incremental_from is not None:
            _require_sha(self.incremental_from, "增量起点 SHA")
        findings, ids = _freeze_round_inputs(self.open_important, self.known_ids)
        object.__setattr__(self, "open_important", findings)
        object.__setattr__(self, "known_ids", ids)


@dataclass(frozen=True)
class RoundDecision:
    """裁决及本轮核实结果；所有已分配编号都传给下一轮。"""

    verdict: FinalVerdict
    state: Literal["success", "failure", "error"]
    description: str
    confirmed_important: tuple[GradedFinding, ...]
    non_blocking: tuple[GradedFinding, ...]
    verified: Mapping[str, VerifiedJudgment]
    known_ids: Mapping[str, str]

    def __post_init__(self) -> None:
        for name, findings in (
            ("confirmed_important", self.confirmed_important), ("non_blocking", self.non_blocking),
        ):
            object.__setattr__(self, name, tuple(_require_findings(findings, "裁决发现")))
        object.__setattr__(self, "verified", MappingProxyType(dict(_require_mapping(self.verified, "核实结论"))))
        object.__setattr__(self, "known_ids", MappingProxyType(dict(_require_mapping(self.known_ids, "已知编号"))))


def _unique_object(pairs: list[tuple[str, object]]) -> dict[str, object]:
    obj: dict[str, object] = {}
    for key, value in pairs:
        if key in obj:
            raise PolicyProtocolError("审查元素的 JSON 对象含重复键")
        obj[key] = value
    return obj


def _reject_constant(_: str) -> None:
    raise PolicyProtocolError("审查元素含非法 JSON 常量")


def _parse_string_fields(raw: str, keys: set[str]) -> dict[str, str]:
    _require_utf8(raw, "审查元素原文")
    try:
        obj = json.loads(raw, object_pairs_hook=_unique_object, parse_constant=_reject_constant)
    except PolicyProtocolError:
        raise
    except (ValueError, RecursionError) as exc:
        raise PolicyProtocolError("审查元素不是有效的 JSON") from exc
    if not isinstance(obj, dict) or obj.keys() != keys:
        raise PolicyProtocolError("审查元素必须是恰好包含规定字段的 JSON 对象")
    for key, value in obj.items():
        _require_utf8(value, f"审查字段 {key}")
    return cast(dict[str, str], obj)


def _require_legacy_text(body: str) -> None:
    try:
        json.loads(body)
    except json.JSONDecodeError:
        return
    except (ValueError, RecursionError) as exc:
        raise PolicyProtocolError("结构化发现必须是 JSON 对象") from exc
    raise PolicyProtocolError("结构化发现必须是 JSON 对象")


def parse_finder_findings(
    model: str, verdict: Literal["PASS", "BLOCK"], raw_findings: Sequence[str],
) -> tuple[GradedFinding, ...]:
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
            raise PolicyProtocolError("发现原文不能为空")
        if body.startswith("{"):
            fields = _parse_string_fields(body, {"severity", "location", "category", "scenario"})
            severity = cast(Severity, fields["severity"])
            location = fields["location"].strip()
            category = fields["category"].strip() or "general"
            scenario = fields["scenario"].strip()
        else:
            _require_legacy_text(body)
            if verdict != "BLOCK":
                raise PolicyProtocolError("PASS 发现必须使用结构化 JSON 对象声明级别")
            severity, location, category, scenario = "重要", "", "general", body
        fingerprint = finding_fingerprint(location, category, scenario)
        findings.append(GradedFinding("", severity, location, category, scenario, raw, (model,), fingerprint))
    if verdict == "BLOCK" and not findings:
        raise PolicyProtocolError("BLOCK 结论缺少具体发现")
    return tuple(findings)


def _sort_key(finding: GradedFinding) -> tuple[int, str, str, str]:
    return _RANK[finding.severity], finding.location, finding.category, finding.fingerprint


def _representative_key(finding: GradedFinding) -> tuple[int, str, str, str, str, str]:
    return (*_sort_key(finding), finding.scenario, finding.raw)


def merge_and_dedupe_findings(
    per_model: Sequence[Sequence[GradedFinding]], known_ids: Mapping[str, str] = _EMPTY_IDS,
) -> tuple[GradedFinding, ...]:
    """合并各发现者与上轮未解除的发现，保留所有已有编号。"""
    groups = _require_sequence(per_model, "各模型的发现")
    _require_mapping(known_ids, "已知编号")
    findings = tuple(chain.from_iterable(_require_findings(group, "单组发现") for group in groups))
    reserved = _collect_known_ids(chain(
        known_ids.items(), ((finding.fingerprint, finding.id) for finding in findings if finding.id),
    ))
    next_id = max((int(fid[1:]) for fid in reserved.values()), default=0) + 1
    merged: dict[str, GradedFinding] = {}
    sources: dict[str, set[str]] = {}
    for finding in findings:
        fp = finding.fingerprint
        previous = merged.get(fp)
        if previous is None or _representative_key(finding) < _representative_key(previous):
            merged[fp] = finding
        sources.setdefault(fp, set()).update(finding.sources)

    numbered: list[GradedFinding] = []
    for finding in sorted(merged.values(), key=_sort_key):
        finding_id = reserved.get(finding.fingerprint)
        if finding_id is None:
            finding_id = f"F{next_id}"
            next_id += 1
        numbered.append(replace(finding, id=finding_id, sources=tuple(sorted(sources[finding.fingerprint]))))
    return tuple(numbered)


def important_candidates(findings: Sequence[GradedFinding]) -> tuple[GradedFinding, ...]:
    return tuple(finding for finding in _require_findings(findings, "分级发现") if finding.severity == "重要")


def parse_verifier_judgments(expected_ids: Sequence[str], raw_judgments: Sequence[str]) -> dict[str, VerifiedJudgment]:
    _require_sequence(expected_ids, "待核实编号")
    _require_sequence(raw_judgments, "核实结论")
    expected: set[str] = set()
    for fid in expected_ids:
        _require_utf8(fid, "待核实编号")
        if not _FINDING_ID.fullmatch(fid) or fid in expected:
            raise PolicyProtocolError("待核实编号格式无效或有重复")
        expected.add(fid)

    parsed: dict[str, VerifiedJudgment] = {}
    for raw in raw_judgments:
        fields = _parse_string_fields(raw, {"finding_id", "status", "evidence"})
        fid = fields["finding_id"]
        judgment = VerifiedJudgment(fid, cast(VerifyStatus, fields["status"]), fields["evidence"].strip())
        if fid not in expected or fid in parsed:
            raise PolicyProtocolError("核实结论含未知或重复编号")
        parsed[fid] = judgment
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
    for number, prior in enumerate(prior_rounds, 1):
        if not isinstance(prior, PriorRound):
            raise PolicyProtocolError("历史轮次中的每项必须是已完成的裁决")
        if prior.round_number != number:
            raise PolicyProtocolError("历史轮次必须从 1 连续编号")
    known_ids = _collect_known_ids(pair for prior in prior_rounds for pair in prior.known_ids.items())

    previous = prior_rounds[-1] if prior_rounds else None
    incremental_from = None
    if (
        previous is not None and previous.merge_base_sha == current_merge_base_sha
        and previous.head_sha != current_head_sha
    ):
        is_ancestor = is_strict_ancestor(previous.head_sha, current_head_sha)
        if type(is_ancestor) is not bool:
            raise PolicyProtocolError("祖先查询必须返回布尔值")
        if is_ancestor:
            incremental_from = previous.head_sha

    streak = 0
    for prior in reversed(prior_rounds):
        if prior.verdict == "PASS":
            break
        streak += 1
    return RoundPlan(streak + 1, incremental_from, previous.open_important if previous else (), known_ids)


def evaluate_round(
    plan: RoundPlan, merged_findings: Sequence[GradedFinding], verified: Mapping[str, VerifiedJudgment],
) -> RoundDecision:
    if not isinstance(plan, RoundPlan):
        raise PolicyProtocolError("裁决必须使用本轮计划")
    findings = _require_findings(merged_findings, "本轮发现")
    _require_mapping(verified, "核实结论")
    current_ids = {finding.fingerprint: finding.id for finding in findings}
    if len(current_ids) != len(findings):
        raise PolicyProtocolError("本轮发现指纹重复，必须先合并去重")
    updated_known_ids = _collect_known_ids(chain(plan.known_ids.items(), current_ids.items()))

    important = important_candidates(findings)
    important_by_fp = {finding.fingerprint: finding for finding in important}
    for prior_open in plan.open_important:
        current = important_by_fp.get(prior_open.fingerprint)
        if current is None or current.id != prior_open.id:
            raise PolicyProtocolError("上一轮未解除的重要发现必须保留原编号并进入本轮核实")

    expected = {finding.id for finding in important}
    matched: dict[str, VerifiedJudgment] = {}
    for key, judgment in verified.items():
        if (not isinstance(key, str) or key not in expected
                or not isinstance(judgment, VerifiedJudgment) or key != judgment.finding_id):
            raise PolicyProtocolError("重要发现与核实结论必须逐条对应")
        matched[key] = judgment
    if matched.keys() != expected:
        raise PolicyProtocolError("重要发现与核实结论必须逐条对应")

    confirmed = tuple(finding for finding in important if matched[finding.id].status == "成立")
    non_blocking = tuple(finding for finding in findings if finding.severity != "重要")
    verdict: FinalVerdict
    if not confirmed:
        verdict, description = "PASS", "无核实成立的重要发现"
    elif plan.round_number >= MAX_CONVERGENCE_ROUNDS:
        verdict, description = "BLOCK_CONVERGENCE_CAP", CONVERGENCE_CAP_MESSAGE
    else:
        verdict, description = "BLOCK", f"{len(confirmed)} 条重要发现经核实成立（第 {plan.round_number} 轮）"
    return RoundDecision(
        verdict, "failure" if confirmed else "success", description, confirmed, non_blocking, matched, updated_known_ids,
    )
