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
_VERIFIER_STATUS = r"\[(成立|不成立)\]"
_FINDING_ID = r"F\d+"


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
        if re.search(_VERIFIER_STATUS, self.evidence):
            raise PolicyProtocolError("核实证据不得嵌套另一条核实结论")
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
    posted_fingerprints: frozenset[str]

    def __post_init__(self) -> None:
        if not (self.round_number >= 1 and self.head_sha.strip()):
            raise PolicyProtocolError("历史轮次必须为正数且提供 head SHA")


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
    fields = [location.strip(), category.strip(), scenario.strip()]
    return hashlib.sha256(json.dumps(fields, ensure_ascii=False).encode("utf-8")).hexdigest()[:16]


def parse_finder_findings(model: str, verdict: str, raw_findings: Sequence[str]) -> tuple[GradedFinding, ...]:
    if not model.strip():
        raise PolicyProtocolError("发现者模型不能为空")
    if verdict not in ("PASS", "BLOCK"):
        raise PolicyProtocolError("发现者结论必须为 PASS 或 BLOCK")
    legacy_severity: Severity = "重要" if verdict == "BLOCK" else "细节"
    findings: list[GradedFinding] = []
    for raw in raw_findings:
        body = re.sub(r"^[-*](?:[ \t]+|$)", "", raw.strip()).strip()
        if not body:
            continue
        grade = re.match(_FINDER_GRADE, body)
        rest = body[grade.end():] if grade else body
        if re.search(_FINDER_GRADE, rest):
            raise PolicyProtocolError("单条发现元素不得包含多条分级记录")
        severity = cast(Severity, grade[1]) if grade else legacy_severity
        *context, scenario = [part.strip() for part in re.split(r"[|｜]", rest, maxsplit=2)] if grade else [body]
        location = context[0] if context else ""
        category = (context[1] or "general") if len(context) == 2 else "general"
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
    if len(expected) != len(expected_ids) or any(not re.fullmatch(_FINDING_ID, fid) for fid in expected):
        raise PolicyProtocolError("待核实编号格式无效或有重复")
    parsed: dict[str, VerifiedJudgment] = {}
    for raw in raw_judgments:
        match = re.fullmatch(rf"{_VERIFIER_STATUS}\s*({_FINDING_ID})\s*[|｜:：]\s*(.+)", raw.strip(), re.DOTALL)
        if match is None:
            raise PolicyProtocolError("核实结论格式无效或缺少证据")
        status, finding_id, evidence = match.groups()
        judgment = VerifiedJudgment(finding_id, cast(VerifyStatus, status), evidence.strip())
        if finding_id not in expected or finding_id in parsed:
            raise PolicyProtocolError("核实结论含未知或重复编号")
        parsed[finding_id] = judgment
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
    if any(prior.round_number != number for number, prior in enumerate(prior_rounds, 1)):
        raise PolicyProtocolError("历史轮次必须从 1 连续编号")
    previous = prior_rounds[-1] if prior_rounds else None
    base = previous.head_sha if previous and previous.head_sha != current_head_sha else None
    incremental = base if base and is_strict_ancestor(base, current_head_sha) else None
    return RoundPlan(
        len(prior_rounds) + 1, incremental, previous.open_important if previous else (),
        frozenset(fp for prior in prior_rounds for fp in prior.posted_fingerprints), tuple(author_replies),
    )


def evaluate_round(
    round_number: int, merged_findings: Sequence[GradedFinding], verified: Mapping[str, VerifiedJudgment],
    posted_fingerprints: AbstractSet[str] = frozenset(),
) -> RoundDecision:
    if not round_number >= 1:
        raise PolicyProtocolError("轮次必须从 1 开始")
    important = important_candidates(merged_findings)
    ids = {f.id for f in important}
    if "" in ids or len(ids) != len(important):
        raise PolicyProtocolError("重要发现编号不能为空或重复")
    if set(verified) != ids or any(
        not isinstance(judgment, VerifiedJudgment) or key != judgment.finding_id
        for key, judgment in verified.items()
    ):
        raise PolicyProtocolError("重要发现与核实结论必须逐条对应")
    confirmed = tuple(f for f in important if verified[f.id].status == "成立")
    non_blocking = tuple(f for f in merged_findings if f.severity != "重要")
    new_to_post = tuple(f for f in (*confirmed, *non_blocking) if f.fingerprint not in posted_fingerprints)
    verdict: FinalVerdict
    if not confirmed:
        verdict, description = "PASS", "无核实成立的重要发现"
    elif round_number >= MAX_CONVERGENCE_ROUNDS:
        verdict, description = "BLOCK_CONVERGENCE_CAP", CONVERGENCE_CAP_MESSAGE
    else:
        verdict, description = "BLOCK", f"{len(confirmed)} 条重要发现经核实成立（第 {round_number} 轮）"
    return RoundDecision(verdict, "failure" if confirmed else "success", description,
                         confirmed, non_blocking, new_to_post, dict(verified))
