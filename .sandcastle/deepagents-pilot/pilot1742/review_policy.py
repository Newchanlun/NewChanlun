"""#1928：审查发现的分级、核实与轮次裁决。"""

import hashlib
import json
import re
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, replace
from typing import AbstractSet, Literal, cast

MAX_CONVERGENCE_ROUNDS = 4
CONVERGENCE_CAP_MESSAGE = "已 3 轮未收敛，请重新考虑方案"
Severity = Literal["重要", "细节", "原本就有"]
VerifyStatus = Literal["成立", "不成立"]
FinalVerdict = Literal["PASS", "BLOCK", "BLOCK_CONVERGENCE_CAP", "FAILED"]
_RANK = {"重要": 0, "细节": 1, "原本就有": 2}
_FINDER_GRADE = r"\[(重要|细节|原本就有)\]"
_FINDER_FIELD_SEPARATOR = re.compile(r"[|｜]")
_VERIFIER_STATUS = r"\[(成立|不成立)\]"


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


@dataclass(frozen=True)
class VerifiedJudgment:
    finding_id: str
    status: VerifyStatus
    evidence: str


@dataclass(frozen=True)
class AuthorReply:
    target: str
    reason: str
    raw: str


@dataclass(frozen=True)
class PriorRound:
    round_number: int
    head_sha: str
    open_important: tuple[GradedFinding, ...]
    posted_fingerprints: frozenset[str]


@dataclass(frozen=True)
class RoundPlan:
    round_number: int
    incremental_from: str | None
    open_important: tuple[GradedFinding, ...]
    posted_fingerprints: frozenset[str]
    author_replies: tuple[AuthorReply, ...]


@dataclass(frozen=True)
class RoundDecision:
    verdict: FinalVerdict
    state: Literal["success", "failure", "error"]
    description: str
    confirmed_important: tuple[GradedFinding, ...]
    non_blocking: tuple[GradedFinding, ...]
    new_to_post: tuple[GradedFinding, ...]
    verified: dict[str, VerifiedJudgment]


def finding_fingerprint(location: str, category: str, scenario: str) -> str:
    fields = [
        location.strip(),
        " ".join(category.lower().split()),
        " ".join(scenario.split()),
    ]
    return hashlib.sha256(json.dumps(fields, ensure_ascii=False).encode("utf-8")).hexdigest()[:16]


def _strip_list_prefix(text: str) -> str:
    return re.sub(r"^[-*](?:[ \t]+|$)", "", text.strip()).strip()


def _has_tagged_part(parts: Sequence[str], tag: str) -> bool:
    return any(re.match(tag, _strip_list_prefix(part)) for part in parts)


def _has_tagged_continuation(text: str, tag: str) -> bool:
    return _has_tagged_part(text.splitlines()[1:], tag)


def parse_finder_findings(model: str, verdict: str, raw_findings: Sequence[str]) -> tuple[GradedFinding, ...]:
    if verdict not in ("PASS", "BLOCK"):
        raise PolicyProtocolError("发现者结论必须为 PASS 或 BLOCK")
    findings: list[GradedFinding] = []
    for raw in raw_findings:
        body = _strip_list_prefix(raw)
        if not body:
            continue
        if _has_tagged_continuation(body, _FINDER_GRADE):
            raise PolicyProtocolError("单条发现元素不得包含多条分级记录")
        severity: Severity = "重要" if verdict == "BLOCK" else "细节"
        location, category, scenario = "", "general", body
        if grade := re.match(_FINDER_GRADE, body):
            severity = cast(Severity, grade[1])
            content = body[grade.end():]
            if _has_tagged_part(_FINDER_FIELD_SEPARATOR.split(content), _FINDER_GRADE):
                raise PolicyProtocolError("单条发现元素不得包含多条分级记录")
            fields = [part.strip() for part in _FINDER_FIELD_SEPARATOR.split(content, maxsplit=2)]
            if not (scenario := fields[-1]):
                raise PolicyProtocolError("分级发现缺少失败场景")
            location = fields[0] if len(fields) > 1 else ""
            category = fields[1] if len(fields) == 3 and fields[1] else "general"
        fingerprint = finding_fingerprint(location, category, scenario)
        findings.append(GradedFinding("", severity, location, category, scenario, raw, (model,), fingerprint))
    if verdict == "BLOCK" and not findings:
        raise PolicyProtocolError("BLOCK 结论缺少具体发现")
    return tuple(findings)


def _sort_key(f: GradedFinding) -> tuple[int, str, str, str]:
    return _RANK[f.severity], f.location, f.category, f.fingerprint


def merge_and_dedupe_findings(per_model: Sequence[Sequence[GradedFinding]]) -> tuple[GradedFinding, ...]:
    merged: dict[str, GradedFinding] = {}
    for findings in per_model:
        for finding in findings:
            previous = merged.get(finding.fingerprint)
            if previous is not None:
                strongest = min(previous, finding, key=lambda f: (*_sort_key(f), f.scenario, f.raw))
                finding = replace(strongest, sources=tuple(sorted(set(previous.sources + finding.sources))))
            merged[finding.fingerprint] = finding
    return tuple(replace(f, id=f"F{i}") for i, f in enumerate(sorted(merged.values(), key=_sort_key), 1))


def important_candidates(findings: Sequence[GradedFinding]) -> tuple[GradedFinding, ...]:
    return tuple(f for f in findings if f.severity == "重要")


def parse_verifier_judgments(expected_ids: Sequence[str], raw_judgments: Sequence[str]) -> dict[str, VerifiedJudgment]:
    expected = set(expected_ids)
    if "" in expected or len(expected) != len(expected_ids):
        raise PolicyProtocolError("待核实编号不能为空或重复")
    parsed: dict[str, VerifiedJudgment] = {}
    for raw in raw_judgments:
        body = raw.strip()
        match = re.fullmatch(rf"{_VERIFIER_STATUS}\s*(F\d+)\s*[|｜:：]\s*(.+)", body, re.DOTALL)
        if match is None or not match[3].strip():
            raise PolicyProtocolError("核实结论格式无效或缺少证据")
        status, finding_id, evidence = match.groups()
        if (
            _has_tagged_part(evidence.splitlines(), _VERIFIER_STATUS)
            or re.search(rf"{_VERIFIER_STATUS}\s*F\d+\s*[|｜:：]", evidence)
            or _has_tagged_continuation(body, _VERIFIER_STATUS)
        ):
            raise PolicyProtocolError("核实证据不得嵌套另一条核实结论")
        if finding_id not in expected or finding_id in parsed:
            raise PolicyProtocolError("核实结论含未知或重复编号")
        parsed[finding_id] = VerifiedJudgment(finding_id, cast(VerifyStatus, status), evidence.strip())
    if parsed.keys() != expected:
        raise PolicyProtocolError("重要发现缺少核实结论")
    return parsed


def parse_wontfix_replies(comment_bodies: Sequence[str]) -> tuple[AuthorReply, ...]:
    replies: list[AuthorReply] = []
    for comment in comment_bodies:
        for line in comment.splitlines():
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
    for number, prior in enumerate(prior_rounds, 1):
        if prior.round_number != number or not prior.head_sha.strip():
            raise PolicyProtocolError("历史轮次必须从 1 连续编号且提供 head SHA")
    previous = prior_rounds[-1] if prior_rounds else None
    base = previous.head_sha if previous else None
    incremental = None
    if base is not None and base != current_head_sha and is_strict_ancestor(base, current_head_sha):
        incremental = base
    return RoundPlan(
        len(prior_rounds) + 1, incremental, previous.open_important if previous else (),
        frozenset(fp for prior in prior_rounds for fp in prior.posted_fingerprints), tuple(author_replies),
    )


def evaluate_round(
    round_number: int, merged_findings: Sequence[GradedFinding], verified: Mapping[str, VerifiedJudgment],
    posted_fingerprints: AbstractSet[str] = frozenset(),
) -> RoundDecision:
    if round_number < 1:
        raise PolicyProtocolError("轮次必须从 1 开始")
    important = important_candidates(merged_findings)
    ids = {f.id for f in important}
    if "" in ids or len(ids) != len(important):
        raise PolicyProtocolError("重要发现编号不能为空或重复")
    if set(verified) != ids or any(key != judgment.finding_id for key, judgment in verified.items()):
        raise PolicyProtocolError("重要发现与核实结论必须逐条对应")
    confirmed = tuple(f for f in important if verified[f.id].status == "成立")
    non_blocking = tuple(f for f in merged_findings if f.severity != "重要")
    publishable = (*confirmed, *non_blocking)
    new_to_post = tuple(f for f in publishable if f.fingerprint not in posted_fingerprints)
    if not confirmed:
        return RoundDecision("PASS", "success", "无核实成立的重要发现", confirmed, non_blocking, new_to_post, dict(verified))
    if round_number >= MAX_CONVERGENCE_ROUNDS:
        return RoundDecision("BLOCK_CONVERGENCE_CAP", "failure", CONVERGENCE_CAP_MESSAGE,
                             confirmed, non_blocking, new_to_post, dict(verified))
    description = f"{len(confirmed)} 条重要发现经核实成立（第 {round_number} 轮）"
    return RoundDecision("BLOCK", "failure", description, confirmed, non_blocking, new_to_post, dict(verified))
