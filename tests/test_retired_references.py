"""Guard against references to retired code and genealogy (#1952 / PR #1955).

Two rules, checked over every tracked file:

1. Code (.py .rs .lean .sh .ts .mts, any directory) that cites a genealogy
   entry by number (``NNN号``, ``谱系 NNN``, ``genealogy NNN``,
   ``settled/NNN-``) needs that entry to exist under ``.chanlun/genealogy/``.
2. Docs and pages (.md .html) outside ``HISTORICAL`` must not link to a path
   that does not exist, name a script/command file that does not exist, or
   tell the reader to run a retired slash command (``RETIRED_COMMANDS``).

``HISTORICAL`` lists files kept as records on purpose. Per
docs/agents/doctrine-rules.md「文档层名分」, inference-layer documents are historical records and are not
updated after the fact; review drafts, snapshots and vendored text likewise.
Each entry says why. An entry that no longer matches any tracked file fails,
so the list cannot rot.
"""
from __future__ import annotations

import os
import re
import subprocess
import sys
from pathlib import Path
from urllib.parse import unquote

import pytest

from tests.test_pstack_merge_flow import assert_repository_merge_contract

ROOT = Path(__file__).resolve().parent.parent


def test_pstack_merge_contract_on_formal_math_fast_path():
    assert_repository_merge_contract()


CODE_EXT = {".py", ".rs", ".lean", ".sh", ".ts", ".mts"}
DOC_EXT = {".md", ".html"}

# One genealogy id, and a list of ids joined by / 、 , → + (e.g. "256/264",
# "598 → 603 → 615", "615/616/617"). Ranges like 189-215 are not expanded.
# "#NNN" is a ticket/issue number in this repo, never a genealogy id.
# Not part of a version tag (v198) and not a count (106 例 / 300 个 / 120 条).
_ID = r"(?<![0-9#＃A-Za-z])\d{3}[a-z]?(?![0-9a-z])(?!\s*(?:例|个|条|次|行|根|笔|段|%|×))"
_NOTE = r"(?:\s*(?:（[^）]{0,80}）|\([^)]{0,80}\)))?"   # 597（仓位塔 payoff 纤维）/601
_SEP = r"\s*(?:/|、|,|，|→|->|\+|&)\s*"
_LIST = rf"{_ID}{_NOTE}(?:{_SEP}{_ID}{_NOTE})*"
GENEALOGY_CITE = [
    re.compile(rf"(?<![#＃.\w])({_LIST})\s*号"),                     # 603号 / 007/008号
    # 谱系 603 / 谱系：598 → 603 / 谱系引用**：663
    re.compile(rf"谱系(?:引用|编号|依据|条目)?[\s*：:（(]*({_LIST})"),
    # an explicit label "谱系引用：…" / "谱系：…": every id on the rest of the line
    re.compile(r"谱系(?:引用|编号|依据|条目)?\**\s*[：:](.*)$"),
    re.compile(rf"(?i)genealogy(?:\s+(?:ref|refs|id|entry|entries))?[\s/#:：*-]*({_LIST})"),
    re.compile(r"(?i)settled/(\d{3}[a-z]?)[-_.]"),
]
_ID_RE = re.compile(_ID)

# Docs in the live layer README.md「谱系」defines; their genealogy citations are
# checked like code. Anything under HISTORICAL is still skipped.
LIVE_DOC_PREFIXES = (".chanlun/definitions/", "docs/adr/", "docs/agents/", "docs/math-program/", "formal_math/", "formal_lab/",
                     ".claude/", ".agents/", "spec/", ".github/")
LIVE_DOC_FILES = {"AGENTS.md", "CLAUDE.md", "CONTEXT.md"}

# (path prefix, number) pairs that are deliberately not real entries.
FAKE_GENEALOGY_IDS = {
    ("tests/", "999"): "fixtures that test the missing-entry path on purpose",
    **{("tests/test_retired_references.py", n): "negative-control fixture ids"
       for n in ("801", "802", "803", "804", "805")},
}

# Exact-file regex strips for non-genealogy numbered domain tokens (e.g. residual class indices)
# before scanning a line for genealogy citations, so real citations to the same number
# (using the same numeric id) in the same file—or even on the same line—are still caught.
NON_GENEALOGY_PHRASES: dict[str, tuple[re.Pattern[str], ...]] = {
    "formal_lab/ChanLab/Proved/Base/MixedEntry/README.md": (
        re.compile(r"(?:重放第|送到|原)\s*116\s*号(?:叶)?"),
    ),
}

# Slash commands whose machinery was retired. /ritual, /escalate and /inquire
# are user-level commands (~/.claude/commands) that still work without any
# deleted repo file, so they are not listed.
RETIRED_COMMANDS = {
    "ceremony": "ceremony_scan.py and .chanlun/sessions/ retired in #1952",
}

# Any repo-relative path written in prose (backtick-quoted or bare): it starts
# with a tracked top-level directory and ends in a file extension or "/".
# The pattern is built from the tree in _repo_path_re().
PATH_CHARS = r"[^\s`'\"<>()\[\]{}|*,;:，。、；：（）「」【】]"
PLACEHOLDER = re.compile(r"NNN|XXX|\.\.\.|…|\$|%|<|>|\{|\}|\*")
SLASH = re.compile(r"(?<![\w/.:'\"-])/(" + "|".join(RETIRED_COMMANDS) + r")(?![\w/-])")
LINK = re.compile(r"\]\(([^)\s]+)\)|href=\"([^\"]+)\"")
# Top-level directories moved out of the repo whole (#1945). _repo_path_re only
# knows directories that still have tracked files, so without these a live doc
# naming topological-computation/... would never be checked. .scratch/ is also
# gitignored local scratch space (Matt's skills write there): paths under it are
# matched here and then dropped by _git_ignored, so a later tracked file cannot
# turn old references into new failures.
RETIRED_TOP_DIRS = {
    "topological-computation", "prototypes", ".scratch",
    ".rtas", ".auto-memory-snapshot",  # whole directories archived in #1920
    "rust", "formal", "s_session",  # untrusted legacy engine and Lean 4.31 archived in #2826
}

# A line that itself says the thing is gone is a historical note, not an
# instruction to run it.
RETIRED_NOTE = re.compile(r"退役|已删除|已删|不再|retired|removed|no longer", re.I)

# Missing-path findings that already existed on main before #1955 (review drafts
# archived in #504, files renamed long ago, pilot artifacts never committed,
# example paths in vendored skills). Frozen like the DevSkim baseline (#1194):
# new findings fail; an entry that no longer reproduces must be deleted, so the
# list only shrinks. Keyed "file|path" (line numbers drift).
BASELINE = Path(__file__).with_name("retired_references_baseline.txt")
ARCHIVED_LEGACY_BASELINE = Path(__file__).with_name("archived_legacy_engine_refs_baseline.txt")

INFERENCE = "inference layer, historical record (docs/agents/doctrine-rules.md 文档层名分: 不追溯更新)"
HISTORICAL = {
    # whole trees
    "analysis/": INFERENCE,
    ".chanlun/archive/": "archived swarm-era material",
    ".chanlun/genealogy/": "genealogy entries are immutable history",
    ".chanlun/review-results/": "review drafts bound to closed tickets",
    ".chanlun/diagnostics/": "point-in-time diagnostic reports",
    ".chanlun/specs/": "swarm-era design specs, superseded",
    ".chanlun/escalations/": "escalation records",
    ".chanlun/reports/": "point-in-time reports",
    ".chanlun/agent-roster-2026-09-30.md": "dated roster snapshot",
    ".chanlun/codex-on-breakthrough-verdict-2026-06-30.md": "dated verdict record",
    ".chanlun/.interrupt-point.md": "ENDED snapshot; header explains the retirement",
    "chanlun/review-results/": "review drafts",
    ".claude/skills/writing-skills/anthropic-best-practices.md":
        "vendored copy of Anthropic docs (site-relative links)",
    ".agents/skills/domain-modeling/CONTEXT-FORMAT.md": "vendored skill; example paths",
    ".agents/skills/setup-ts-deep-modules/SKILL.md": "vendored skill; example paths",
    ".agents/skills/git-guardrails-claude-code/SKILL.md":
        "vendored skill; paths are in the target project it installs into",
    "meta-lead.md": "2026-02 swarm router draft; banner marks it historical",
    "docs/teach/lessons/0011-resume-goal-command-toolbox.html":
        "historical lesson; banner points to python scripts/goal_reducer.py",
    "docs/teach/lessons/0013-goal-command-usage.html":
        "historical lesson; banner points to python scripts/goal_reducer.py",
    "docs/teach/lessons/0004a-why-structural-workstations-dont-autostart.html":
        "historical lesson on retired dispatch-dag.yaml / hooks; banner says so",
    "docs/teach/lessons/0010-permanently-solving-structural-workstations.html":
        "historical lesson on retired dispatch-dag.yaml / hooks; banner says so",
    ".chanlun/proposals/PROP-002-dispatch-dag-c-task-recursion.md":
        "withdrawn proposal (status: withdrawn); its target file was retired",
    ".chanlun/pdf-review/": "point-in-time PDF review notes",
    "docs/architecture/openclaw-api-design.md": INFERENCE,
    "docs/architecture/openclaw-resource-protocol.md": INFERENCE,
    # inference-layer docs/ 散件 with stale paths
    "docs/accounting_trading_exhaustive_enumeration.md": INFERENCE,
    "docs/backtest-protocol-v0.md": INFERENCE,
    "docs/dialectical_exhaustion.md": INFERENCE,
    "docs/spiral_completeness_and_course_coverage.md": INFERENCE,
    "docs/three_stages_accounting_design.md": INFERENCE,
    "docs/architecture/complete_fugue_design.md": INFERENCE,
    "docs/math-program/legacy-v3.1-frozen.md":
        "frozen v3.1 master-plan archive kept read-only for ADR 0076-0079 anchors (ADR 0080)",
}


def _index_paths() -> list[str]:
    out = subprocess.run(["git", "ls-files", "-z"], cwd=ROOT, capture_output=True,
                         text=True, check=True).stdout
    return out.split("\0")[:-1]


def _tracked() -> list[str]:
    return [f for f in _index_paths() if (ROOT / f).is_file()]


_HIST_EXACT = frozenset(k for k in HISTORICAL if not k.endswith("/"))
_HIST_PREFIXES = tuple(k for k in HISTORICAL if k.endswith("/"))


def _historical(f: str) -> bool:
    return f in _HIST_EXACT or f.startswith(_HIST_PREFIXES)


def _lines(f: str):
    try:
        text = (ROOT / f).read_text(encoding="utf-8")
    except (UnicodeDecodeError, OSError):
        return []
    return text.splitlines()


def _present_genealogy() -> set[str]:
    """Ids of entries in settled/ and pending/. archive/ holds pending-NNN drafts,
    a separate numbering, so it does not satisfy a genealogy citation."""
    nums = set()
    for sub in ("settled", "pending"):
        d = ROOT / ".chanlun" / "genealogy" / sub
        if d.is_dir():
            for p in d.iterdir():
                m = re.match(r"(\d{3}[a-z]?)[-_.]", p.name)
                if m:
                    nums.add(m.group(1))
    return nums


def _tree(files: list[str]) -> tuple[set[str], set[str]]:
    """Tracked files and every directory that contains one (repo-relative)."""
    dirs = set()
    for f in files:
        parts = f.split("/")[:-1]
        for i in range(1, len(parts) + 1):
            dirs.add("/".join(parts[:i]))
    return set(files), dirs


def _repo_path_re(dirs: set[str]) -> re.Pattern:
    tops = sorted((d for d in dirs if "/" not in d), key=len, reverse=True)
    return re.compile(r"(?<![\w./~-])((?:" + "|".join(re.escape(t) for t in tops)
                      + r")/" + PATH_CHARS + r"*)")


def _exists_from(f: str, target: str, tree: tuple[set[str], set[str]]) -> bool:
    """True if target names a tracked file/dir from the repo root or any ancestor
    directory of f (skills and sub-projects quote paths relative to themselves)."""
    files, dirs = tree
    target = target.rstrip("/")
    parts = f.split("/")[:-1]
    for i in range(len(parts), -1, -1):
        cand = "/".join(parts[:i] + [target]) if i else target
        cand = os.path.normpath(cand)
        if cand in files or cand in dirs:
            return True
    return False


def _repo_path_tokens(line: str, pat: re.Pattern):
    for m in pat.finditer(line):
        tok = m.group(1)
        hash_idx = tok.find("#")
        if hash_idx != -1:
            tok = tok[:hash_idx]                  # anchors
        tok = tok.rstrip(".")                      # sentence punctuation
        if PLACEHOLDER.search(tok):
            continue
        last = tok.rsplit("/", 1)[-1]
        if not (tok.endswith("/") or _EXT_TAIL_RE.search(last)):
            continue                               # not a file or explicit dir
        yield tok


_CODE_EXT_TUPLE = tuple(CODE_EXT)
_DOC_EXT_TUPLE = tuple(DOC_EXT)
_FAKE_BY_ID: dict[str, tuple[str, ...]] = {}
for _fp, _fk in FAKE_GENEALOGY_IDS:
    _FAKE_BY_ID[_fk] = _FAKE_BY_ID.get(_fk, ()) + (_fp,)


def _checks_genealogy(f: str) -> bool:
    if f.endswith(_CODE_EXT_TUPLE):
        return True
    if f.endswith(_DOC_EXT_TUPLE) and not _historical(f):
        return f in LIVE_DOC_FILES or f.startswith(LIVE_DOC_PREFIXES)
    return False


def cited_ids(line: str) -> list[str]:
    """Every genealogy id a line cites, including each id in a cited list."""
    has_hao = "号" in line
    has_puxi = "谱系" in line
    lower = line.lower()
    has_gen = "genealogy" in lower
    has_settled = "settled/" in lower
    if not (has_hao or has_puxi or has_gen or has_settled):
        return []
    out = []
    if has_hao:
        for m in GENEALOGY_CITE[0].finditer(line):
            out += _ID_RE.findall(m.group(1))
    if has_puxi:
        for pat in (GENEALOGY_CITE[1], GENEALOGY_CITE[2]):
            for m in pat.finditer(line):
                out += _ID_RE.findall(m.group(1))
    if has_gen:
        for m in GENEALOGY_CITE[3].finditer(line):
            out += _ID_RE.findall(m.group(1))
    if has_settled:
        for m in GENEALOGY_CITE[4].finditer(line):
            out += _ID_RE.findall(m.group(1))
    return list(dict.fromkeys(out))


def missing_genealogy_refs(files: list[str]) -> list[str]:
    present = _present_genealogy()
    bad = []
    for f in files:
        if not _checks_genealogy(f):
            continue
        try:
            text = (ROOT / f).read_text(encoding="utf-8")
        except (UnicodeDecodeError, OSError):
            continue
        if ("号" not in text and "谱系" not in text):
            lower = text.lower()
            if "genealogy" not in lower and "settled/" not in lower:
                continue
        strip_pats = NON_GENEALOGY_PHRASES.get(f, ())
        for ln, line in enumerate(text.splitlines(), 1):
            scan_line = line
            for pat in strip_pats:
                scan_line = pat.sub("", scan_line)
            ids = cited_ids(scan_line)
            if not ids:
                continue
            for n in ids:
                if n in present:
                    continue
                fake_prefixes = _FAKE_BY_ID.get(n)
                if fake_prefixes and f.startswith(fake_prefixes):
                    continue
                bad.append(f"{f}:{ln}: cites genealogy {n}, not under .chanlun/genealogy/")
    return bad


def _link_targets(line: str, is_html: bool):
    for m in LINK.finditer(line):
        t = unquote(m.group(1) or m.group(2))
        if _SCHEME_RE.match(t) or "..." in t:
            continue
        t = t.split("#")[0].split("?")[0]
        if not t or ("/" not in t and "." not in t):
            continue  # anchors / placeholders such as (link) or (ℓ)
        if t.startswith("/") and is_html:
            continue  # site-root URL served by the page's web server
        yield t.lstrip("/") if t.startswith("/") else t


def _git_ignored(paths: list[str]) -> set[str]:
    """Paths git ignores on purpose (local secrets, logs, caches, build output)."""
    if not paths or not (ROOT / ".git").exists():
        return set()
    proc = subprocess.run(["git", "check-ignore", "--no-index", "--stdin"], cwd=ROOT,
                          input="\n".join(paths), capture_output=True, text=True, check=False)
    return set(proc.stdout.split("\n")) - {""}


_EXT_TAIL_RE = re.compile(r"\.[A-Za-z0-9]{1,8}$")
_SCHEME_RE = re.compile(r"^(?:[a-z][a-z0-9+.-]*:|#|\{|<)", re.I)


def broken_doc_refs(files: list[str], tree: tuple[set[str], set[str]] | None = None) -> list[str]:
    tree = tree or _tree(files)
    file_set, dir_set = tree
    path_re = _repo_path_re(dir_set | RETIRED_TOP_DIRS)
    pending: list[tuple[str, str]] = []  # (finding, path) checked against .gitignore last
    bad = []
    for f in files:
        if not f.endswith(_DOC_EXT_TUPLE) or _historical(f):
            continue
        is_html = f.endswith(".html")
        f_dir = os.path.dirname(f)
        for ln, line in enumerate(_lines(f), 1):
            noted: bool | None = None
            if "/" in line:
                for p in _repo_path_tokens(line, path_re):
                    if not _exists_from(f, p, tree):
                        if noted is None:
                            noted = bool(RETIRED_NOTE.search(line))
                        if not noted:
                            pending.append((f"{f}:{ln}: names missing path {p}", p))
                if "/ceremony" in line or any(f"/{cmd}" in line for cmd in RETIRED_COMMANDS):
                    for m in SLASH.finditer(line):
                        if noted is None:
                            noted = bool(RETIRED_NOTE.search(line))
                        if not noted:
                            bad.append(f"{f}:{ln}: tells reader to use retired /{m.group(1)} "
                                       f"({RETIRED_COMMANDS[m.group(1)]})")
            if "](" in line or 'href="' in line:
                for t in _link_targets(line, is_html):
                    rel = os.path.normpath(os.path.join(f_dir, t))
                    if rel not in file_set and rel not in dir_set:
                        t_norm = os.path.normpath(t.rstrip("/"))
                        if t_norm not in file_set and t_norm not in dir_set:
                            bad.append(f"{f}:{ln}: links to missing path {t}")
    ignored = _git_ignored(sorted({p for _, p in pending}))
    bad += [msg for msg, p in pending if p not in ignored and p.rstrip("/") not in ignored]
    return bad


@pytest.fixture(scope="module")
def tracked():
    return _tracked()


def test_code_cites_only_present_genealogy(tracked):
    bad = missing_genealogy_refs(tracked)
    assert not bad, "restore the entry or drop the citation:\n" + "\n".join(bad)


def _finding_key(finding: str) -> str | None:
    """'file:LINE: names missing path P' -> 'file|P' (None for non-path findings)."""
    m = re.match(r"^(.+?):\d+: (?:names missing path|links to missing path) (.+)$", finding)
    return f"{m.group(1)}|{m.group(2)}" if m else None


def _load_baseline(path: Path) -> set[str]:
    if not path.exists():
        return set()
    return {l for l in path.read_text(encoding="utf-8").split("\n")
            if l and not l.startswith("#")}


def _baseline() -> set[str]:
    return _load_baseline(BASELINE) | _load_baseline(ARCHIVED_LEGACY_BASELINE)


def test_docs_do_not_point_at_missing_or_retired_entries(tracked):
    frozen_main = _load_baseline(BASELINE)
    frozen_legacy = _load_baseline(ARCHIVED_LEGACY_BASELINE)
    frozen = frozen_main | frozen_legacy
    bad = broken_doc_refs(tracked)
    new = [b for b in bad if _finding_key(b) not in frozen]
    assert not new, ("fix the reference, or add the file to HISTORICAL with a reason:\n"
                     + "\n".join(new))
    seen = {_finding_key(b) for b in bad}
    gone_main = sorted(frozen_main - seen)
    gone_legacy = sorted(frozen_legacy - seen)
    assert not gone_main and not gone_legacy, (
        "these baseline entries no longer reproduce; delete them from "
        f"{BASELINE.name} ({len(gone_main)}) / {ARCHIVED_LEGACY_BASELINE.name} ({len(gone_legacy)}):\n"
        + "\n".join(gone_main + gone_legacy)
    )


def test_historical_allowlist_has_no_stale_entries(tracked):
    stale = [k for k in HISTORICAL
             if not any(f == k or (k.endswith("/") and f.startswith(k)) for f in tracked)]
    assert not stale, f"HISTORICAL entries match no tracked file: {stale}"


def forbidden_math_program_paths(files: list[str]) -> list[str]:
    """ADR 0080: main must never contain math_program/ (reserved for research/chan)."""
    return [f for f in files
            if f.lower() == "math_program" or f.lower().startswith("math_program/")]


def test_main_forbids_math_program_directory():
    # Index entries include gitlinks, dangling symlinks and sparse paths.
    bad = forbidden_math_program_paths(_index_paths())
    assert not bad, (
        "ADR 0080 forbids math_program/ on main (research/chan only):\n"
        + "\n".join(bad)
    )


def forbidden_archived_legacy_paths(files: list[str]) -> list[str]:
    """#2826: main must never contain archived rust/, formal/, or s_session/."""
    prefixes = ("rust", "formal", "s_session")
    out = []
    for f in files:
        fl = f.lower()
        if any(fl == p or fl.startswith(p + "/") for p in prefixes):
            out.append(f)
    return out


def test_main_forbids_archived_legacy_dirs():
    bad = forbidden_archived_legacy_paths(_index_paths())
    assert not bad, (
        "#2826 forbids archived legacy dirs (rust/, formal/, s_session/) on main:\n"
        + "\n".join(bad)
    )


def test_checker_catches_known_bad_cases(tmp_path, monkeypatch):
    """Negative control: the rules do fire on the defects they exist for."""
    (tmp_path / ".chanlun" / "genealogy" / "settled").mkdir(parents=True)
    (tmp_path / ".chanlun" / "genealogy" / "settled" / "001-x.md").write_text("x")
    (tmp_path / "a.py").write_text("# 001号 ok\n# 999号 gone\n", encoding="utf-8")
    (tmp_path / "g.md").write_text(
        "run `python scripts/gone_tool.py`\nthen `/ceremony`\n[x](nope/missing.md)\n"
        "`scripts/gone_tool.py` 已随 #1952 退役\n"
        "精读 `.chanlun/genealogy/pending/gone-20260624.md`（对偶基准）\n"
        "bare .chanlun/genealogy/pending/also-gone.md here\n"
        "ok `scripts/real.py`, `.chanlun/genealogy/`, and `scripts/<name>.py`\n",
        encoding="utf-8")
    (tmp_path / "b.lean").write_text(
        "-- 谱系：001 → 801 → 802\n"            # colon label + arrow list
        "-- 谱系 001/803\n"                      # slash list after 谱系
        "-- 谱系引用**：Q1（x）；804（σ_p）\n"   # label, non-numeric first item
        "-- 谱系引用：001（a）/805（b）\n"        # annotated list
        "-- 谱系：#806 task id, v807-swarm, 808 例\n",  # ticket / version / count: ignored
        encoding="utf-8")
    monkeypatch.setattr(sys.modules[__name__], "ROOT", tmp_path)
    assert [b.split(": ")[1] for b in missing_genealogy_refs(["a.py"])] == [
        "cites genealogy 999, not under .chanlun/genealogy/"]
    cited = [b.split("genealogy ")[1].split(",")[0] for b in missing_genealogy_refs(["b.lean"])]
    assert cited == ["801", "802", "803", "804", "805"]
    files = ["g.md", "scripts/real.py", ".chanlun/genealogy/settled/001-x.md"]
    found = [b.split(": ", 1)[1] for b in broken_doc_refs(["g.md"], _tree(files))]
    assert sorted(found) == sorted([
        "names missing path scripts/gone_tool.py",
        "tells reader to use retired /ceremony (" + RETIRED_COMMANDS["ceremony"] + ")",
        "links to missing path nope/missing.md",
        "names missing path .chanlun/genealogy/pending/gone-20260624.md",
        "names missing path .chanlun/genealogy/pending/also-gone.md",
    ])


@pytest.mark.parametrize("retired", [".rtas", ".auto-memory-snapshot"])
def test_whole_archived_directories_remain_checked(tmp_path, monkeypatch, retired):
    """#1920: absent top-level dirs must still produce missing-path findings."""
    path = f"{retired}/review-results/example.md"
    (tmp_path / "live.md").write_text(
        f"read `{path}`\nbare {path} here\n"
        f"`{path}` 已删除，原件见固定提交\n",
        encoding="utf-8",
    )
    monkeypatch.setattr(sys.modules[__name__], "ROOT", tmp_path)
    assert broken_doc_refs(["live.md"]) == [
        f"live.md:1: names missing path {path}",
        f"live.md:2: names missing path {path}",
    ]


def test_math_program_genealogy_scope(tmp_path, monkeypatch):
    monkeypatch.setattr(sys.modules[__name__], "ROOT", tmp_path)
    live = [
        "docs/math-program/MASTER_PLAN.md",
        "docs/math-program/QUESTIONS.md",
        "docs/math-program/ASSURANCE.md",
        "docs/adr/0080-math-program-two-speed-research.md",
    ]
    files = [*live, "docs/math-program/legacy-v3.1-frozen.md"]
    for name in files:
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("谱系 999\n", encoding="utf-8")
    assert missing_genealogy_refs(files) == [
        f"{name}:1: cites genealogy 999, not under .chanlun/genealogy/" for name in live
    ]


def test_forbidden_math_program_paths_negative_control():
    sample = [
        "math_program/PIN.md",
        "Math_Program/run.py",
        "math_program",
        "docs/math-program/MASTER_PLAN.md",
        "docs/adr/0080-math-program-two-speed-research.md",
    ]
    assert forbidden_math_program_paths(sample) == [
        "math_program/PIN.md",
        "Math_Program/run.py",
        "math_program",
    ]


def test_math_program_guard_covers_unmaterialized_entries(tmp_path, monkeypatch):
    monkeypatch.setattr(sys.modules[__name__], "ROOT", tmp_path)
    subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
    probe = tmp_path / "math_program" / "probe"
    probe.parent.mkdir()
    probe.touch()
    subprocess.run(["git", "add", "--force", "math_program/probe"], cwd=tmp_path, check=True)
    probe.unlink()
    with pytest.raises(AssertionError, match="math_program/probe"):
        test_main_forbids_math_program_directory()


def test_new_line_formal_docs_enforce_genealogy_checks(tmp_path, monkeypatch):
    """#2826 B1: formal_math/ and formal_lab/ docs are checked; MixedEntry exemption is phrase-scoped."""
    (tmp_path / ".chanlun" / "genealogy" / "settled").mkdir(parents=True)
    (tmp_path / ".chanlun" / "genealogy" / "settled" / "001-x.md").write_text("x", encoding="utf-8")
    rep = str(116)
    for rel, body in (
        ("formal_math/README.md", "ok 001号; bad 801号\n"),
        ("formal_lab/README.md", "bad 802号\n"),
        (
            "formal_lab/ChanLab/Proved/Base/MixedEntry/README.md",
            f"重放第 {rep} 号；送到 {rep} 号叶；原 {rep} 号\n"
            f"重放第 {rep} 号，但真引 谱系 {rep}\n"
            f"未标代表语境的 {rep}号\n"
            "错引 803 号\n",
        ),
    ):
        p = tmp_path / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(body, encoding="utf-8")
    monkeypatch.setattr(sys.modules[__name__], "ROOT", tmp_path)
    bad = missing_genealogy_refs([
        "formal_math/README.md",
        "formal_lab/README.md",
        "formal_lab/ChanLab/Proved/Base/MixedEntry/README.md",
    ])
    assert bad == [
        "formal_math/README.md:1: cites genealogy 801, not under .chanlun/genealogy/",
        "formal_lab/README.md:1: cites genealogy 802, not under .chanlun/genealogy/",
        f"formal_lab/ChanLab/Proved/Base/MixedEntry/README.md:2: cites genealogy {rep}, not under .chanlun/genealogy/",
        f"formal_lab/ChanLab/Proved/Base/MixedEntry/README.md:3: cites genealogy {rep}, not under .chanlun/genealogy/",
        "formal_lab/ChanLab/Proved/Base/MixedEntry/README.md:4: cites genealogy 803, not under .chanlun/genealogy/",
    ]
