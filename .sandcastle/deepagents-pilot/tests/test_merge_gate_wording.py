"""#1984：本 PR 改过的每个文件都不得再写「合入 main 要等人」。

口径以 #1742 裁定为准（https://github.com/Newchanlun/NewChanlun/issues/1742#issuecomment-6719202631）：
合入 main 不设人工批准步骤；deepagents/review、ci-ok、DevSkim 按 graph-engineering.md 的分阶段规程核验；
人确认只剩实盘下单/资金与密钥/凭证两类。代码里的单一来源是 pilot1742/domain.py 的 MERGE_GATE。

FILES 是 #1984 相对 main 仍改动、仍存在的文本文件。#1915 已重写的文件（graph-engineering.md、EXECUTOR.md、
wayfinder_engine.mts、codex/swarm 工蜂提示、deepagents-queue/README.md）以及 harvest.sh、wayfinder-workflow.md、
review_sweep.py 等都归 #1915，本测试不管。
"""
import re
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parents[3]

FILES = (
    ".claude/commands/refactor-clean.md",
    ".claude/commands/verify.md",
    ".github/workflows/ci.yml",
    ".sandcastle/CODING_STANDARDS.md",
    ".sandcastle/codex-review-prompt.md",
    ".sandcastle/deepagents-pilot/EXTERNAL-REVIEW.md",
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
    assert not hits, f"{path} 仍写人工合入（改用 MERGE_GATE 口径，见 #1742 裁定）：{hits}"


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
    "合入 main 不设人工批准步骤，按分阶段规程核验 `deepagents/review`、`ci-ok`、`DevSkim`；涉及实盘下单/资金或密钥/凭证的改动仍须人确认。",
])
def test_detector_ignores_unrelated_human_gates(line):
    assert not human_merge_lines(line)


def test_merge_gate_constant_points_to_phased_three_gate_rule():
    from pilot1742.domain import MERGE_GATE

    for check in ("deepagents/review", "ci-ok", "DevSkim"):
        assert check in MERGE_GATE
    assert "「.sandcastle/docs/graph-engineering.md」的「main 的合入」分阶段规程" in MERGE_GATE
    assert "涉及实盘下单/资金或密钥/凭证的改动仍须人确认" in MERGE_GATE
    assert not human_merge_lines(MERGE_GATE)


def test_phase_a_checks_latest_registration_and_seals_cutoff_before_thaw():
    from pilot1742.domain import MERGE_GATE

    texts = [
        MERGE_GATE,
        (REPO / "AGENTS.md").read_text().splitlines()[17],
        (REPO / ".sandcastle/README.md").read_text().splitlines()[70],
        (REPO / ".sandcastle/deepagents-pilot/EXECUTOR.md").read_text().splitlines()[213],
        (REPO / ".sandcastle/deepagents-pilot/EXTERNAL-REVIEW.md").read_text().splitlines()[2],
        (REPO / ".sandcastle/docs/graph-engineering.md").read_text().splitlines()[14],
    ]
    for text in texts:
        phase_a = text.split("merge_intent", 1)[0]
        for term in ("pull_requests:write", "PR 作者", "CI／DevSkim 重跑", "PR 事件触发源",
                     "审查登记入口", "Commit Status 发布主体", "排空", "无法证明", "拒合", "紧前重验",
                     "(PR, head) 的最新登记轮已完结", "PASS", "base.ref", "写后回读明确", "原始", "success", "同树",
                     "全作者 Commit Status", "GitHub 服务端时间", "Check Runs", "runs／attempts",
                     "App 发布", "落盘", "才解冻"):
            assert term in phase_a, term
        assert (phase_a.index("审查登记入口") < phase_a.index("最新登记轮") < phase_a.index("写后回读明确")
                < phase_a.index("全作者 Commit Status") < phase_a.index("才解冻"))
        for term in ("merge_intent", "send_grant"):
            assert term in text, term


def test_phase_a_review_app_rollback_preserves_required_binding_and_pauses_merge():
    lines = (REPO / ".sandcastle/deepagents-pilot/EXTERNAL-REVIEW.md").read_text().splitlines()
    initial = next(line for line in lines if line.startswith("main 的 D5 检查"))
    rollback = next(line for line in lines if line.startswith("回退："))
    assert "只绑定专用审查 App `5664795`" in initial and "5486877" not in initial
    assert "保留" in rollback and "专用审查 App `5664795`" in rollback
    assert "暂停合入" in rollback and "不得将必需检查来源改回执行器 App `5486877`" in rollback
