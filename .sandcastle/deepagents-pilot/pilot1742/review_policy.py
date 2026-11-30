"""#1928：审查发现的分级、核实与轮次裁决。"""

import hashlib
import json
import re
from collections.abc import Callable, Iterable, Mapping, Sequence
from dataclasses import dataclass, replace
from itertools import chain
from types import MappingProxyType
from typing import Any, Literal, cast

MAX_CONVERGENCE_ROUNDS = 4
CONVERGENCE_CAP_MESSAGE = "已 3 轮未收敛，请重新考虑方案"
Severity = Literal["重要", "细节", "原本就有"]
VerifyStatus = Literal["成立", "不成立"]
FinalVerdict = Literal["PASS", "BLOCK", "BLOCK_CONVERGENCE_CAP", "FAILED"]
_RANK = {"重要": 0, "细节": 1, "原本就有": 2}
_FINDING_ID = r"F\d+"
_EMPTY_POSTED_IDS: Mapping[str, str] = MappingProxyType({})


class PolicyProtocolError(ValueError):
    """审查输出不满足协议，不能用于裁决。"""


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
        if not (re.fullmatch(_FINDING_ID, self.finding_id) and self.status in ("成立", "不成立") and self.evidence.strip()):
            raise PolicyProtocolError("核实结论的编号、状态或证据无效")


@dataclass(frozen=True)
class AuthorReply:
    target: str
    reason: str
    raw: str

    def __post_init__(self) -> None:
        if not self.reason.strip():
            raise PolicyProtocolError("作者回复缺少不修理由")


@dataclass(frozen=True)
class PriorRound:
    round_number: int
    head_sha: str
    open_important: tuple[GradedFinding, ...]
    posted_ids: Mapping[str, str]

    def __post_init__(self) -> None:
        if not (self.round_number >= 1 and self.head_sha.strip()):
            raise PolicyProtocolError("历史轮次必须为正数且提供 head SHA")
        object.__setattr__(self, "posted_ids", MappingProxyType(_collect_posted_ids(self.posted_ids.items())))


@dataclass(frozen=True)
class RoundPlan:
    round_number: int
    incremental_from: str | None
    open_important: tuple[GradedFinding, ...]
    posted_ids: Mapping[str, str]
    author_replies: tuple[AuthorReply, ...]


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
    fields = [location.strip(), category.strip(), scenario.strip()]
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
    obj = _parse_unique_json_object(raw)
    if obj.keys() != keys or not all(isinstance(value, str) for value in obj.values()):
        raise PolicyProtocolError("审查元素的 JSON 对象必须恰好包含规定的字符串字段")
    return obj


def parse_finder_findings(model: str, verdict: str, raw_findings: Sequence[str]) -> tuple[GradedFinding, ...]:
    if not model.strip():
        raise PolicyProtocolError("发现者模型不能为空")
    if verdict not in ("PASS", "BLOCK"):
        raise PolicyProtocolError("发现者结论必须为 PASS 或 BLOCK")
    findings: list[GradedFinding] = []
    for raw in raw_findings:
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
        if not (
            isinstance(fingerprint, str) and fingerprint.strip()
            and isinstance(finding_id, str) and re.fullmatch(_FINDING_ID, finding_id)
        ):
            raise PolicyProtocolError("发布记录的指纹或编号无效")
        if (by_fingerprint.setdefault(fingerprint, finding_id) != finding_id
                or by_id.setdefault(finding_id, fingerprint) != fingerprint):
            raise PolicyProtocolError("发布记录的指纹与编号冲突")
    return by_fingerprint


def merge_and_dedupe_findings(
    per_model: Sequence[Sequence[GradedFinding]], existing_ids: Mapping[str, str] = _EMPTY_POSTED_IDS,
) -> tuple[GradedFinding, ...]:
    posted = _collect_posted_ids(existing_ids.items())
    next_id = max((int(fid[1:]) for fid in posted.values()), default=0) + 1
    merged: dict[str, GradedFinding] = {}
    for findings in per_model:
        for finding in findings:
            previous = merged.get(finding.fingerprint)
            if previous is not None:
                strongest = min(previous, finding, key=lambda f: (*_sort_key(f), f.scenario, f.raw))
                finding = replace(strongest, sources=tuple(sorted(set(previous.sources + finding.sources))))
            merged[finding.fingerprint] = finding
    numbered: list[GradedFinding] = []
    for finding in sorted(merged.values(), key=_sort_key):
        finding_id = posted.get(finding.fingerprint)
        if finding_id is None:
            finding_id = f"F{next_id}"
            next_id += 1
        numbered.append(replace(finding, id=finding_id))
    return tuple(numbered)


def important_candidates(findings: Sequence[GradedFinding]) -> tuple[GradedFinding, ...]:
    return tuple(f for f in findings if f.severity == "重要")


def parse_verifier_judgments(expected_ids: Sequence[str], raw_judgments: Sequence[str]) -> dict[str, VerifiedJudgment]:
    expected = set(expected_ids)
    if len(expected) != len(expected_ids) or any(not re.fullmatch(_FINDING_ID, fid) for fid in expected):
        raise PolicyProtocolError("待核实编号格式无效或有重复")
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


def parse_wontfix_replies(comment_bodies: Sequence[str]) -> tuple[AuthorReply, ...]:
    replies: list[AuthorReply] = []
    for comment in comment_bodies:
        fence: str | None = None
        for line in comment.splitlines():
            marker = re.fullmatch(r" {0,3}(`{3,}|~{3,})(.*)", line)
            if fence is not None:
                if marker and marker[1].startswith(fence) and not marker[2].strip():
                    fence = None
                continue
            if marker and (marker[1][0] == "~" or "`" not in marker[2]):
                fence = marker[1]
                continue
            match = re.fullmatch(r"(?:[-*][ \t]+)?(?:(F\d+|\[F\d+\])\s+)?不修\s*[:：]\s*(.+)", line.strip())
            if match and match[2].strip():
                replies.append(AuthorReply((match[1] or "").strip("[]"), match[2].strip(), line))
    return tuple(replies)


def plan_round(
    prior_rounds: Sequence[PriorRound], current_head_sha: str,
    is_strict_ancestor: Callable[[str, str], bool], author_replies: Sequence[AuthorReply] = (),
) -> RoundPlan:
    if not current_head_sha.strip():
        raise PolicyProtocolError("当前轮次缺少 head SHA")
    if any(prior.round_number != number for number, prior in enumerate(prior_rounds, 1)):
        raise PolicyProtocolError("历史轮次必须从 1 连续编号")
    posted_ids = _collect_posted_ids(pair for prior in prior_rounds for pair in prior.posted_ids.items())
    previous = prior_rounds[-1] if prior_rounds else None
    base = previous.head_sha if previous and previous.head_sha != current_head_sha else None
    incremental = base if base and is_strict_ancestor(base, current_head_sha) else None
    return RoundPlan(
        len(prior_rounds) + 1, incremental, previous.open_important if previous else (),
        MappingProxyType(posted_ids), tuple(author_replies),
    )


def evaluate_round(
    round_number: int, merged_findings: Sequence[GradedFinding], verified: Mapping[str, VerifiedJudgment],
    posted_ids: Mapping[str, str] = _EMPTY_POSTED_IDS,
) -> RoundDecision:
    if not round_number >= 1:
        raise PolicyProtocolError("轮次必须从 1 开始")
    current_ids = {f.fingerprint: f.id for f in merged_findings}
    if len(current_ids) != len(merged_findings):
        raise PolicyProtocolError("本轮发现指纹重复，必须先合并去重")
    _collect_posted_ids(chain(posted_ids.items(), current_ids.items()))
    important = important_candidates(merged_findings)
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
