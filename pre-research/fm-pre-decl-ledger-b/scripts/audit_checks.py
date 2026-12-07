#!/usr/bin/env python3
"""Comprehensive audit checks for decl/ledger-closeout-b."""
import pathlib
import re
import subprocess
import yaml

WORK = pathlib.Path("/Volumes/AgentStorage/fm/work/fm-pre-decl-ledger-b")
REPO = WORK / "repo"
FM = REPO / "formal_math"
BLOG = REPO / "docs/chanlun/text/blog"
BASE = subprocess.check_output(["git", "-C", str(REPO), "merge-base", "origin/main", "HEAD"], text=True).strip()

LEAN_FILES = (
    "formal_math/Chan/Defs/Signal/Phase.lean",
    "formal_math/Chan/Defs/Signal/Points.lean",
    "formal_math/Chan/Defs/Dynamics/Divergence.lean",
)

def git_show(ref, rel):
    return subprocess.check_output(["git", "-C", str(REPO), "show", f"{ref}:{rel}"], text=True)

def strip_lean_comments_bytes(src: str) -> bytes:
    """Strip Lean line comments, nested block comments, and docstrings; normalize blank lines left by stripped comments."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth == 0 and in_str:
            out.append(src[i])
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
                continue
            if src[i] == '"':
                in_str = False
            i += 1
            continue
        if depth == 0 and src[i] == '"':
            in_str = True
            out.append(src[i])
            i += 1
            continue
        if src[i:i+2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0 and src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                i += 1
            continue
        if depth == 0:
            out.append(src[i])
        i += 1
    assert depth == 0, "Unclosed block comment!"
    lines = [l.rstrip() for l in "".join(out).splitlines() if l.strip()]
    return ("\n".join(lines) + "\n").encode("utf-8")

# 1. Code-body byte-for-byte invariance for all edited .lean files + statement-lock.json untouched
for rel in LEAN_FILES:
    old_b = strip_lean_comments_bytes(git_show(BASE, rel))
    new_b = strip_lean_comments_bytes((REPO / rel).read_text(encoding="utf-8"))
    assert old_b == new_b, f"Stripped code body mismatch in {rel}!"
    print(f"[PASS] 1. {rel}: stripped code body byte-identical ({len(new_b)} bytes)")

lock_diff = subprocess.check_output(["git", "-C", str(REPO), "diff", BASE, "--", "formal_math/statement-lock.json"], text=True)
assert lock_diff == "", "statement-lock.json modified!"
print("[PASS] 1b. formal_math/statement-lock.json zero diff.")

# 2. Check existing quote blocks in edited .lean files are untouched
quote_line_re = re.compile(r'^\[\d{3}:\d+\]')
for rel in LEAN_FILES:
    old_q = [l for l in git_show(BASE, rel).splitlines() if quote_line_re.match(l.strip())]
    new_q = [l for l in (REPO / rel).read_text(encoding="utf-8").splitlines() if quote_line_re.match(l.strip())]
    assert old_q == new_q, f"Existing quote lines changed in {rel}!"
print("[PASS] 2. All existing [NNN:LL] quote lines in edited .lean files untouched.")

# 3. YAML structure and non-history_revision field invariance
old_yaml = yaml.safe_load(git_show(BASE, "formal_math/formalization.yaml"))
new_yaml = yaml.safe_load((FM / "formalization.yaml").read_text(encoding="utf-8"))
assert len(old_yaml) == len(new_yaml) == 46
changed_ids = []
added_texts = []
for o, n in zip(old_yaml, new_yaml):
    assert o["id"] == n["id"]
    for k in o:
        if k == "history_revision":
            if o[k] != n[k]:
                changed_ids.append(o["id"])
                if o["id"] == "B-7":
                    # Find replaced span
                    i = 0
                    while i < min(len(o[k]), len(n[k])) and o[k][i] == n[k][i]:
                        i += 1
                    j = 0
                    while j < min(len(o[k]) - i, len(n[k]) - i) and o[k][len(o[k]) - 1 - j] == n[k][len(n[k]) - 1 - j]:
                        j += 1
                    new_span = n[k][i:len(n[k]) - j]
                    added_texts.append((f"YAML:{o['id']}", new_span))
                else:
                    assert o[k] is not None and n[k].startswith(o[k]), f"{o['id']} did not strictly append"
                    added_texts.append((f"YAML:{o['id']}", n[k][len(o[k]):]))
        else:
            assert o[k] == n[k], f"Field {k} changed in {o['id']}"
assert changed_ids == ["B-1", "B-4", "B-7", "B-13", "B-19"], f"Unexpected changed_ids: {changed_ids}"
print(f"[PASS] 3. formalization.yaml 46 entries intact; only history_revision changed on {len(changed_ids)} entries: {changed_ids}; all other fields zero diff.")

# 4. 35/35 history_revision vs HISTORY.md sync
def norm(s: str) -> str:
    return s.replace("`", "").replace("**", "").strip()

hist_map = {}
for line in (FM / "HISTORY.md").read_text(encoding="utf-8").splitlines():
    m = re.match(r'^- \*\*(B-\d+)\*\*（[^）]*）：(.*)$', line)
    if m:
        hist_map[m.group(1)] = m.group(2)

yaml_hr = {it["id"]: it["history_revision"] for it in new_yaml if it.get("history_revision") is not None}
assert len(yaml_hr) == 35 and set(yaml_hr) == set(hist_map), f"Mismatch count yaml={len(yaml_hr)} hist={len(hist_map)}"
mismatches = 0
for k in sorted(yaml_hr, key=lambda x: int(x.split("-")[1])):
    if norm(yaml_hr[k]) != norm(hist_map[k]):
        mismatches += 1
        print(f"MISMATCH on {k}")
assert mismatches == 0
print(f"[PASS] 4. All {len(yaml_hr)}/{len(hist_map)} non-null history_revision entries match HISTORY.md verbatim after stripping backticks and bold (0 mismatches).")

# 5. Extract added Lean diff lines and verify zero dashes & zero forbidden phrases
for rel in LEAN_FILES:
    fd = subprocess.check_output(["git", "-C", str(REPO), "diff", "-U0", BASE, "--", rel], text=True)
    for l in fd.splitlines():
        if l.startswith("+") and not l.startswith("+++"):
            content = l[1:]
            check_str = re.sub(r'^\s*(?:/--|--)\s?', '', content)
            added_texts.append((rel, check_str))

for loc, txt in added_texts:
    for bad in ("—", "–", "--", "淘汰", "唯一幸存", "有硬伤", "深度 1 规范塔", "深度1规范塔"):
        assert bad not in txt, f"Disallowed token {bad!r} in {loc}: {txt}"
    # Check '仅当' does not appear outside '当且仅当'
    cleaned_iff = txt.replace("当且仅当", "")
    assert "仅当" not in cleaned_iff, f"Standalone '仅当' in {loc}: {txt}"
    # Check '仅在' only appears in '仅在深度 0 时' (F2 closingAtBase)
    cleaned_d0 = txt.replace("仅在深度 0 时", "")
    assert "仅在" not in cleaned_d0, f"Unexpected '仅在' in {loc}: {txt}"
print("[PASS] 5. Zero dashes and zero forbidden overclaim phrases in all added/modified text.")

# 6. Verify all YAML citation quotes match canonical blog files
blog_files = {}
for fp in BLOG.glob("*.md"):
    m = re.match(r'^(\d{3})-', fp.name)
    if m:
        blog_files[m.group(1)] = fp.read_text(encoding="utf-8").splitlines()

quote_total = 0
for it in new_yaml:
    for c in it.get("citations") or []:
        cite = c.get("cite")
        q = c.get("quote")
        if q and cite and ":" in str(cite):
            les_s, ln_s = str(cite).split(":", 1)
            if les_s.isdigit() and ln_s.isdigit():
                les = f"{int(les_s):03d}"
                ln = int(ln_s)
                if les in blog_files and 1 <= ln <= len(blog_files[les]):
                    assert q in blog_files[les][ln - 1], f"YAML quote mismatch {it['id']} {les}:{ln}"
                    quote_total += 1
print(f"[PASS] 6. All {quote_total} YAML citation quotes match blog canonical lines.")

# 7. Extract all fully qualified Lean names and generate check_refs.lean
fq_pat = re.compile(r'\b(?:Chan|ChanTest|ChanDyn|ChanExplore)(?:\.[A-Za-z0-9_?]+)+')
# Filter out module names that are NOT declaration names (keep track separately)
MODULE_ONLY = {
    "Chan.Audit.Math.MainlinePenRefutations",
    "Chan.Proofs.DirectionReadersReachability",
    "Chan.Proofs.DirectionReadersStructure",
    "Chan.Proofs.DirectionReadersDefs",
}
fq_names = set()
module_refs = set()
for _, txt in added_texts:
    for m in fq_pat.findall(txt):
        if m in MODULE_ONLY:
            module_refs.add(m)
        else:
            fq_names.add(m)

short_checks = [
    ("Option.none", "none"),
    ("Option.some", "some"),
    ("Bool.true", "true"),
    ("Bool.false", "false"),
    ("Chan.Defs.Signal.Decomposition.steps", "steps / d.steps"),
    ("Chan.Defs.Level.BlockRule.rank", "rank"),
]

imports = {
    "Chan.Defs.Base.Pen",
    "Chan.Defs.Base.Segment",
    "Chan.Defs.Alt.Zigzag",
    "Chan.Defs.Center.Center",
    "Chan.Defs.Level.CarryNine",
    "Chan.Defs.Level.NoCap",
    "Chan.Defs.Level.SameLevel",
    "Chan.Defs.Level.SameLevelSearchLead",
    "Chan.Defs.Level.CleanSplit",
    "Chan.Defs.Level.Tower",
    "Chan.Defs.Level.TrendType",
    "Chan.Defs.Signal.Phase",
    "Chan.Defs.Signal.Points",
    "Chan.Defs.Dynamics.Divergence",
    "Chan.Proofs.RealEndpoints",
    "Chan.Proofs.TowerCloseout",
    "Chan.Proofs.DirectionReadersDefs",
    "Chan.Proofs.DirectionReadersStructure",
    "Chan.Proofs.DirectionReadersReachability",
    "Chan.Proofs.DirectionReadersCoupling",
    "Chan.Audit.Literal.MainlinePen",
    "Chan.Audit.Math.MainlinePenRefutations",
    "ChanTest.Fm10bParity",
    "ChanTest.Fm2555StructureWitnesses",
    "ChanTest.Fm2555OscReachabilityWitnesses",
    "ChanTest.Fm2555TrendReachabilityWitnesses",
    "ChanTest.Fm2555CasesWitnesses",
    "ChanTest.Fm2555CouplingWitnesses",
    "ChanTest.Fm2555MatrixAndExtraWitnesses",
    "ChanTest.Fm2555BridgeFramesWitnesses",
    "ChanTest.Fm2555JoinedFrameWitnesses",
}

lean_lines = [f"import {mod}" for mod in sorted(imports)]
lean_lines.append("")
lean_lines.append("-- Auto-generated #check driver for all referenced Lean declarations")
for name in sorted(fq_names):
    lean_lines.append(f"#check @{name}")
for name, note in short_checks:
    lean_lines.append(f"-- short ref check: {note}")
    lean_lines.append(f"#check @{name}")

check_file = WORK / "scripts" / "check_refs.lean"
check_file.write_text("\n".join(lean_lines) + "\n", encoding="utf-8")
print(f"[PASS] 7. Extracted {len(fq_names)} distinct fully qualified declarations (+ {len(module_refs)} module names, + {len(short_checks)} short refs) to {check_file}.")
print("  Modules:", sorted(module_refs))
for n in sorted(fq_names):
    print(f"  DECL: {n}")
