import re
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
PLAYBOOK = ".agents/playbooks/shipping.md"
ACTIVE_FILES = (
    "AGENTS.md",
    PLAYBOOK,
    ".agents/skills/graph-run/SKILL.md",
    ".agents/skills/pstack-arena/SKILL.md",
    ".agents/skills/triage/SKILL.md",
    "docs/agents/wayfinder-workflow.md",
    "docs/agents/deepagents-queue/README.md",
    ".sandcastle/README.md",
    ".sandcastle/SECURITY.md",
    ".sandcastle/CODEX-CHILD.md",
    ".sandcastle/docs/graph-engineering.md",
    ".sandcastle/implement-prompt.md",
    ".sandcastle/codex-implement-prompt.md",
    ".sandcastle/swarm-implement-prompt.md",
    ".sandcastle/merge-prompt.md",
    ".sandcastle/harvest.sh",
    ".sandcastle/main.mts",
    ".sandcastle/main-swarm.mts",
    ".sandcastle/deepagents-pilot/EXECUTOR.md",
    ".sandcastle/deepagents-pilot/README.md",
    "scripts/wayfinder_engine.mts",
)

# pstack poteto-mode/playbooks/shipping.md，第 1、3、4、5 步的原文摘录。升级时用上游检查器核对。
SHIPPING_STEP_EXCERPTS = (
    "Resolve the forge, then verify each PR independently before it lands.",
    "One verifier per PR, each a subagent in its own worktree, runs the change",
    "A matching patch-id keeps a review only after you check that it applies to the new destination and dependencies,",
    "Land bottom-up, one PR at a time.",
    "On GitHub, use `gh pr merge <pr> --repo <owner/repo> --squash --match-head-commit <verified-head>`",
    "A queue-required branch can turn a plain merge into queue admission, so it takes the same rules.",
    "At each wakeup, compare the landing revision, including the base OID, with the approved record through",
)
LIVE_TRADING_PATTERNS = (
    r"^rust/src/bin/(x_|e_|b_|production_)[^/]*session[^/]*\.rs$",
    r"^rust/src/(economic_session|trading|funding_record)/",
    r"^rust/src/funding_record\.rs$",
    r"^trading_system/(live|execution)/",
    r"^trading_system/config/broker_config\.py$",
    r"^src/newchan/trading/",
    r"^tws_margin_check\.py$",
    r"^analysis/buy_28316_warrant\.py$",
)
SECRET_PATTERNS = (
    r"\.(pem|key|p12|pfx|p8)$",
    r"(^|/)\.env(\.[^/]*)?$",
    r"(^|/)\.(envrc|netrc|npmrc|pypirc)$",
    r"(^|/)id_(rsa|ed25519|ecdsa|dsa)$",
    r"(^|/)(secrets?|credentials?)\.(json|ya?ml|toml|ini)$",
)
DIRECTIVE = r"\*\*(?:After|Before|Replace|In)\*\*"
ANCHOR = re.compile(rf'^ {{0,3}}(?:[-*]|\d+\.) +{DIRECTIVE} +"([^"]+)"(?:\s|$)')
RETIRED = re.compile(r"deepagents/review|review[_-]sweep", re.I)
RETIRED_FILES = re.compile(
    r"(?:external_review|review_sweep|review_preflight|_review_preflight_log|review_policy|vm_trim)\.py"
    r"|(?:EXTERNAL-REVIEW|REVIEW-PREFLIGHT)\.md|external-review-worker\.mts"
)
RETIREMENT = re.compile(
    r"(?:#2433\s*)?(?:已退役|已取消|取消了)\s*(?:`deepagents/review`\s*和\s*)?`review_sweep`\s*的合入职责|"
    r"(?:不要为新 PR 启用|不再使用旧的)\s*`--review-sweep`"
)
MERGING = re.compile(r"合入|合并|(?<![-\w])merg(?:e[ds]?|ing)(?![-\w])", re.I)
HUMAN_APPROVAL = re.compile(
    r"人工(?:批准|审批|确认|签批|闸|合入|合并)|人(?:闸|批|审|签|工同意)|人类(?:批准|确认|合入|合并)|"
    r"(?:等(?:待)?|由|需(?:要)?)(?:人工|人类|人|用户|维护者)(?:来|先|本人)?(?:决定|批准|确认|合入|合并)|"
    r"\b(?:human|manual|maintainer|user)[- ](?:gate|sign[- ]off|approval|confirmation|merge)\b|"
    r"\b(?:by|wait for|requires?) (?:a |the )?(?:human|maintainer|user)\b",
    re.I,
)
NO_APPROVAL = re.compile(
    r"(?:不(?:设|需|用|等|要求)|无[须需]|无需|免)(?:逐(?:单|次))?\s*(?:人工|人类|人|用户|维护者)|"
    r"\b(?:no|without|does not require) (?:an? )?(?:human|manual|maintainer|user)[- ]"
    r"(?:approval|confirmation|sign[- ]off)\b",
    re.I,
)
SCOPED_APPROVAL = re.compile(
    r"仅?两类人工确认(?:条件|范围)|命中任一类|"
    r"(?:仅|只)(?:适用于|涉及|在)?\s*实盘下单与资金[^。]*密钥与凭证",
)
ORDINARY_PR = re.compile(r"普通\s*PR|常规\s*PR|\b(?:ordinary|normal|routine) PRs?\b", re.I)


def assert_shipping_structure(document: str) -> None:
    header = re.match(r"\A---\n(.*?)\n---\n", document, re.S)
    assert header, "Shipping 缺少 YAML frontmatter"
    assert re.findall(r"^extends:[ \t]*(.*?)[ \t]*$", header[1], re.M) == ["shipping"]
    when = re.findall(r"^when:[ \t]*([^\n]*)$", header[1], re.M)
    assert len(when) == 1 and when[0].split("#", 1)[0].strip(" \t\"'"), "Shipping 缺少 when"

    body = document[header.end():]
    anchor_count = 0
    for line in body.splitlines():
        if not re.search(DIRECTIVE, line):
            continue
        anchor = ANCHOR.match(line)
        assert anchor, f"Shipping 锚点须使用列表与直引号: {line}"
        assert any(" ".join(anchor[1].split()) in step for step in SHIPPING_STEP_EXCERPTS), (
            f"Shipping 锚点不在 pstack 原文中: {anchor[1]}"
        )
        anchor_count += 1
    assert anchor_count, "Shipping 缺少步骤锚点"

    for term in (
        "ci-ok", "DevSkim", "15368", "strict: true",
        "gh pr merge <pr> --repo Newchanlun/NewChanlun --squash --match-head-commit <verified-head>",
        "非作者", "独立进程", "独立 worktree", "head_sha", "base_sha", "base_branch",
        "git patch-id --stable", "实盘下单与资金", "密钥与凭证",
        "enqueuePullRequest", "expectedHeadOid", "ci-merge-group-guard.py",
        "verdict: <PASS|PASS+NOTES|BLOCK> head_sha=<40 位> base_sha=<40 位> base_branch=main patch_id=<40 位>",
    ):
        assert term in body, f"Shipping 缺少 {term}"

    live_block = re.search(
        r"^[ \t]*-[ \t]+\*\*实盘下单与资金\*\*[：:]\s*\n((?:[ \t]+-[ \t]+`[^`]+`\s*\n)+)",
        body,
        re.M,
    )
    assert live_block, "Shipping 缺少实盘下单与资金路径规则列表"
    live_found = tuple(re.findall(r"^[ \t]+-[ \t]+`([^`]+)`\s*$", live_block[1], re.M))
    assert live_found == LIVE_TRADING_PATTERNS, (
        f"Shipping 实盘下单与资金路径规则漂移: {live_found!r} != {LIVE_TRADING_PATTERNS!r}"
    )

    secret_block = re.search(
        r"^[ \t]*-[ \t]+\*\*密钥与凭证\*\*（忽略大小写）[：:]\s*\n((?:[ \t]+-[ \t]+`[^`]+`\s*\n)+)",
        body,
        re.M,
    )
    assert secret_block, "Shipping 缺少带忽略大小写声明的密钥与凭证路径规则列表"
    secret_found = tuple(re.findall(r"^[ \t]+-[ \t]+`([^`]+)`\s*$", secret_block[1], re.M))
    assert secret_found == SECRET_PATTERNS, (
        f"Shipping 密钥与凭证路径规则漂移: {secret_found!r} != {SECRET_PATTERNS!r}"
    )

    for pattern in (*live_found, *secret_found):
        re.compile(pattern)


def assert_merge_wording(document: str) -> None:
    for number, line in enumerate(document.splitlines(), 1):
        if re.fullmatch(r"\s*#{1,6}\s+合入与人工确认\s*", line):
            continue
        prose = re.sub(r"\]\([^)]+\)", "]", line)
        for clause in re.split(r"[。；;！!？?]|\.\s|\bbut\b|但(?:是|仍|须)", prose):
            if RETIRED.search(clause):
                assert RETIREMENT.search(clause.strip()), f"第 {number} 行使用已退役合入条件: {line}"
            if MERGING.search(clause) or ORDINARY_PR.search(clause):
                assert (
                    not HUMAN_APPROVAL.search(clause)
                    or NO_APPROVAL.search(clause)
                    or (not ORDINARY_PR.search(clause) and SCOPED_APPROVAL.search(clause))
                ), f"第 {number} 行要求人工批准普通 PR: {line}"


def assert_repository_merge_contract() -> None:
    assert_shipping_structure((ROOT / PLAYBOOK).read_text(encoding="utf-8"))
    for path in ACTIVE_FILES:
        try:
            document = (ROOT / path).read_text(encoding="utf-8")
            assert not RETIRED_FILES.search(document), "仍引用已移除的审查入口"
            assert_merge_wording(document)
        except AssertionError as exc:
            raise AssertionError(f"{path}: {exc}") from exc


def test_repository_merge_contract():
    assert_repository_merge_contract()


@pytest.mark.parametrize("line", [
    "合入 main 前，必须通过 `deepagents/review`。",
    "Main requires `deepagents/review` and `ci-ok`.",
    "由 review_sweep 自动合入 main。",
    "旧检查已取消。合入 main 仍须通过 deepagents/review。",
    "main 分支保护要求 `deepagents/review` 与 `ci-ok` 两项必需检查通过并追平 main，满足后由 `serve` 内的 review_sweep 带 `sha=<head>` 合入。",
])
def test_rejects_retired_merge_gates(line):
    with pytest.raises(AssertionError, match="已退役合入条件"):
        assert_merge_wording(line)


@pytest.mark.parametrize("line", [
    "合入 main 需要人工批准。",
    "普通 PR 等待用户确认后合入。",
    "普通 PR 须经人工审批。",
    "合入主干须人类批准。",
    "## 合入 main 必须由人决定",
    "Merging into main requires human approval.",
    "Routine PRs need maintainer sign-off.",
])
def test_rejects_human_approval_for_ordinary_prs(line):
    with pytest.raises(AssertionError, match="要求人工批准"):
        assert_merge_wording(line)


@pytest.mark.parametrize("line", [
    "普通 PR 无须人工批准即可合入。",
    "Ordinary PRs merge without human approval.",
    "命中任一类时，等待人工确认后合入。",
    "仅实盘下单与资金、密钥与凭证类路径需要人工确认后合入。",
    "主控核验非作者独审和两类人工确认条件，再执行合入。",
    "Deep Agents 保留队列执行。#2433 已退役 `deepagents/review` 和 `review_sweep` 的合入职责。",
])
def test_accepts_scoped_or_retired_wording(line):
    assert_merge_wording(line)


@pytest.mark.parametrize(("anchor", "error"), [
    ('- **After** “Land bottom-up, one PR at a time.”', "直引号"),
    ('- **Replace** "Land all PRs at once."', "不在 pstack 原文"),
    ('- **In** "Land bottom-up, one PR at a time.', "直引号"),
    ('**Before** "Land bottom-up, one PR at a time."', "列表"),
])
def test_rejects_malformed_playbook_anchors(anchor, error):
    document = (ROOT / PLAYBOOK).read_text(encoding="utf-8")
    with pytest.raises(AssertionError, match=error):
        assert_shipping_structure(f"{document}\n{anchor}\n")


def test_rejects_empty_playbook_when():
    document = (ROOT / PLAYBOOK).read_text(encoding="utf-8")
    with pytest.raises(AssertionError, match="缺少 when"):
        assert_shipping_structure(re.sub(r"^when:.*$", "when: # 待补", document, flags=re.M))


@pytest.mark.parametrize(("pattern", "error"), [
    (LIVE_TRADING_PATTERNS[0], "实盘下单与资金路径规则漂移"),
    (SECRET_PATTERNS[0], "密钥与凭证路径规则漂移"),
])
def test_rejects_missing_human_confirmation_pattern(pattern, error):
    document = (ROOT / PLAYBOOK).read_text(encoding="utf-8")
    mutated = document.replace(f"    - `{pattern}`\n", "")
    assert mutated != document
    with pytest.raises(AssertionError, match=error):
        assert_shipping_structure(mutated)


def test_rejects_missing_case_insensitive_secret_clause():
    document = (ROOT / PLAYBOOK).read_text(encoding="utf-8")
    mutated = document.replace("**密钥与凭证**（忽略大小写）", "**密钥与凭证**")
    assert mutated != document
    with pytest.raises(AssertionError, match="忽略大小写"):
        assert_shipping_structure(mutated)
