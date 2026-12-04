"""校验执行器交付合同和 #1984 已覆盖的人工合入回归。"""
import re
from pathlib import Path

import pytest

from pilot1742.domain import MERGE_GATE

REPO = Path(__file__).resolve().parents[3]

FILES = (
    ".claude/commands/refactor-clean.md",
    ".claude/commands/verify.md",
    ".github/workflows/ci.yml",
    ".sandcastle/CODING_STANDARDS.md",
    ".sandcastle/codex-review-prompt.md",
    ".sandcastle/deepagents-pilot/EXECUTOR.md",
    ".sandcastle/deepagents-pilot/EXTERNAL-REVIEW.md",
    ".sandcastle/deepagents-pilot/README.md",
    ".sandcastle/deepagents-pilot/pilot1742/agent.py",
    ".sandcastle/deepagents-pilot/pilot1742/domain.py",
    ".sandcastle/deepagents-pilot/pilot1742/executor.py",
    ".sandcastle/deepagents-pilot/pilot1742/external_review.py",
    ".sandcastle/deepagents-pilot/tests/test_executor.py",
    "CLAUDE.md",
)

# 只抓「合入」与「人」挨在一起的说法；「人闸标签」（票面挂起标签）这类与合入无关的词不算。
HUMAN_MERGE = (
    re.compile(r"合入[^。；\n]{0,20}?(人工闸|人闸|由人|人决定|人批|等人|人来)"),
    re.compile(r"(人工闸|人闸|人决定|人批|等待人|等人|由人)[^。；\n]{0,6}合入"),
    re.compile(r"闸二|人只守三闸"),
    re.compile(r"merg\w*[^.\n]{0,40}\bhuman[- ](gate|decision|approval|merge)", re.I),
    re.compile(r"\bhuman[- ]gate\b[^.\n]{0,40}merg", re.I),
)


def human_merge_lines(text: str) -> list[tuple[int, str]]:
    return [(n, line.strip()) for n, line in enumerate(text.splitlines(), 1)
            if any(p.search(line) for p in HUMAN_MERGE)]


@pytest.mark.parametrize("path", FILES)
def test_pr_files_do_not_say_a_human_merges_main(path):
    hits = human_merge_lines((REPO / path).read_text(encoding="utf-8"))
    assert not hits, f"{path} 仍写人工合入（见 .agents/playbooks/shipping.md）：{hits}"


@pytest.mark.parametrize("line", [
    "- **不关 issue、不 merge、不 push、不动 main**——验收与合入是编排层人工闸。",
    "人只守三闸：spec 批准、P 类决策、合入 main。",
    "（本提交由 wayfinder_engine 自动起草；合入 main 为人工闸【闸二】，本引擎不碰。）",
    "交付冻结 head `abc` 到 `codex/deepagents/t1`，PR https://x，等待人合入。",
    "合入 main 由人决定。",
    "merging is the human gate",
])
def test_detector_catches_known_human_merge_sentences(line):
    assert human_merge_lines(line)


@pytest.mark.parametrize("line", [
    "拒绝 `sandcastle`、`agent:*`、`wayfinder:grilling`、所有人闸标签、有负责人",
    "普通 PR 无须人工批准。仅实盘下单与资金、密钥与凭证类路径需要人工确认。",
])
def test_detector_ignores_unrelated_human_gates(line):
    assert not human_merge_lines(line)


def test_merge_gate_constant_matches_shipping():
    for term in (
        "ci-ok", "DevSkim", "--squash", "--match-head-commit", "非作者独审",
        "head_sha", "base_sha", "base_branch", "git patch-id --stable",
        "工蜂与执行器只开 PR，不合入", "普通 PR 无须人工批准",
        "仅实盘下单与资金、密钥与凭证类路径需要人工确认",
    ):
        assert term in MERGE_GATE
    assert "deepagents/review" not in MERGE_GATE
    assert "review_sweep" not in MERGE_GATE
    assert not human_merge_lines(MERGE_GATE)
