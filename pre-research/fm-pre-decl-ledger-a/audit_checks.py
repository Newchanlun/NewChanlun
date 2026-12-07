#!/usr/bin/env python3
"""Audit checks for decl/ledger-closeout-a: YAML/HISTORY sync, code-body invariance, citations, no dashes, and Lean #check generator."""
import pathlib
import re
import subprocess
import yaml

WORK = pathlib.Path("/Volumes/AgentStorage/fm/work/fm-pre-decl-ledger-a")
REPO = WORK / "checkout"
FM = REPO / "formal_math"
BLOG = REPO / "docs/chanlun/text/blog"
BASE = "5231e791b9d0a748838fde20c330745b259206b4"

def git_show(ref, rel):
    return subprocess.check_output(["git", "-C", str(REPO), "show", f"{ref}:{rel}"], text=True)

def strip_lean_comments(src: str) -> str:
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
    # normalize whitespace lines removed by comment stripping
    lines = [l.rstrip() for l in "".join(out).splitlines() if l.strip()]
    return "\n".join(lines)

# 1. Code-body invariance for Pen.lean and Divergence.lean
for rel in ("formal_math/Chan/Defs/Base/Pen.lean", "formal_math/Chan/Defs/Dynamics/Divergence.lean"):
    old_src = git_show(BASE, rel)
    new_src = (REPO / rel).read_text(encoding="utf-8")
    assert strip_lean_comments(old_src) == strip_lean_comments(new_src), f"Code body changed in {rel}!"
print("[PASS] 1. Pen.lean and Divergence.lean code bodies unchanged after stripping comments/docstrings.")

# 2. YAML structure and non-history_revision fields invariance
old_yaml = yaml.safe_load(git_show(BASE, "formal_math/formalization.yaml"))
new_yaml = yaml.safe_load((FM / "formalization.yaml").read_text(encoding="utf-8"))
assert len(old_yaml) == len(new_yaml) == 46
changed_ids = []
for o, n in zip(old_yaml, new_yaml):
    assert o["id"] == n["id"]
    for k in o:
        if k == "history_revision":
            if o[k] != n[k]:
                changed_ids.append(o["id"])
                assert o[k] is not None and n[k].startswith(o[k]), f"{o['id']} did not strictly append"
        else:
            assert o[k] == n[k], f"Field {k} changed in {o['id']}"
print(f"[PASS] 2. formalization.yaml 46 entries intact; only history_revision appended on {len(changed_ids)} entries: {changed_ids}")

# 3. 35/35 history_revision vs HISTORY.md sync
def norm(s: str) -> str:
    return s.replace("`", "").replace("**", "").strip()

hist_map = {}
for line in (FM / "HISTORY.md").read_text(encoding="utf-8").splitlines():
    m = re.match(r'^- \*\*(B-\d+)\*\*（[^）]*）：(.*)$', line)
    if m:
        hist_map[m.group(1)] = m.group(2)

yaml_hr = {it["id"]: it["history_revision"] for it in new_yaml if it.get("history_revision") is not None}
assert len(yaml_hr) == 35 and set(yaml_hr) == set(hist_map)
for k in sorted(yaml_hr, key=lambda x: int(x.split("-")[1])):
    assert norm(yaml_hr[k]) == norm(hist_map[k]), f"Sync mismatch on {k}"
print("[PASS] 3. All 35/35 non-null history_revision entries match HISTORY.md verbatim after stripping backticks and bold.")

# 4. No em-dash / en-dash / prose '--' in added diff lines
diff_text = subprocess.check_output(["git", "-C", str(REPO), "diff", BASE], text=True)
added_texts = []
# For YAML/HISTORY, inspect only the appended suffixes (old prefix is untouched)
for o, n in zip(old_yaml, new_yaml):
    if o["history_revision"] != n["history_revision"]:
        added_texts.append((f"YAML:{o['id']}", n["history_revision"][len(o["history_revision"]):]))
for rel in ("formal_math/Chan/Defs/Base/Pen.lean", "formal_math/Chan/Defs/Dynamics/Divergence.lean"):
    fd = subprocess.check_output(["git", "-C", str(REPO), "diff", "-U0", BASE, "--", rel], text=True)
    for l in fd.splitlines():
        if l.startswith("+") and not l.startswith("+++"):
            content = l[1:]
            # Ignore leading Lean comment marker '  -- ' or docstring opener '/-- '
            check_str = re.sub(r'^\s*(?:/--|--)\s?', '', content)
            added_texts.append((rel, check_str))

for loc, txt in added_texts:
    for bad in ("—", "–", "--"):
        assert bad not in txt, f"Disallowed dash {bad!r} in {loc}: {txt}"
print("[PASS] 4. Zero dashes (em-dash / en-dash / prose double-hyphen) in all added text.")

# 5. Four-step citation check on new quoted blog text and all 380 YAML quotes
blog_files = {}
for fp in BLOG.glob("*.md"):
    m = re.match(r'^(\d{3})-', fp.name)
    if m:
        blog_files[m.group(1)] = fp.read_text(encoding="utf-8").splitlines()

# Check 053:28 quote used in B-21
lines_053 = blog_files["053"]
body_marker_053 = next(i + 1 for i, l in enumerate(lines_053) if "↑正文" in l)
line_28 = lines_053[27]
assert 28 < body_marker_053
assert not re.match(r'^\s*[（(].*注：', line_28)
assert "注" not in line_28
assert "没有该级别的第一类买卖点" in line_28
print(f"[PASS] 5a. New blog quote 053:28 verified (body marker L{body_marker_053}, no notes, exact contiguous substring).")

# Check all YAML citations quotes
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
print(f"[PASS] 5b. All {quote_total} YAML citation quotes match blog canonical lines.")

# 6. Extract all Lean fully qualified names from added text and generate check_refs.lean
fq_pat = re.compile(r'\b(?:Chan|ChanTest|ChanDyn|ChanExplore)(?:\.[A-Za-z0-9_?]+)+')
fq_names = set()
for _, txt in added_texts:
    for m in fq_pat.findall(txt):
        fq_names.add(m)

# Also check short enum names appearing in Pen.lean / Divergence.lean added lines
short_checks = [
    ("Chan.Defs.Dynamics.TrendEndCase.internalReversal", ".internalReversal in Divergence.lean"),
    ("Option.none", "none in Pen.lean"),
]

# Determine required imports for all fq_names
imports = set()
for name in sorted(fq_names):
    parts = name.split(".")
    if parts[0] == "Chan":
        if parts[1] == "Defs":
            # Chan.Defs.<Cat>.<...> -> import all Chan.Defs submodules safely or map
            pass
        elif parts[1] == "Proofs":
            imports.add(f"Chan.Proofs.{parts[2]}")
        elif parts[1] == "Hypotheses":
            imports.add("Chan.Hypotheses.Dynamics")
        elif parts[1] == "Proxy":
            imports.add("Chan.Proxy.MaArea")
    elif parts[0] == "ChanTest":
        imports.add(f"ChanTest.{parts[1]}")
    elif parts[0] == "ChanDyn":
        imports.add("ChanDyn.Thrust")
        imports.add("ChanDyn.Well")

# Always include key Defs modules
imports.update([
    "Chan.Defs.Base.Pen",
    "Chan.Defs.Base.Segment",
    "Chan.Defs.Level.CarryNine",
    "Chan.Defs.Level.NoCap",
    "Chan.Defs.Level.SameLevel",
    "Chan.Defs.Level.SameLevelSearchLead",
    "Chan.Defs.Signal.Points",
    "Chan.Defs.Dynamics.Divergence",
    "Chan.Defs.Limits.Liveness",
])

lean_lines = [f"import {mod}" for mod in sorted(imports)]
lean_lines.append("")
lean_lines.append("-- Auto-generated #check driver for all referenced Lean declarations")
for name in sorted(fq_names):
    lean_lines.append(f"#check @{name}")
for name, note in short_checks:
    lean_lines.append(f"-- short ref check: {note}")
    lean_lines.append(f"#check @{name}")

check_file = WORK / "check_refs.lean"
check_file.write_text("\n".join(lean_lines) + "\n", encoding="utf-8")
print(f"[PASS] 6. Extracted {len(fq_names)} distinct fully qualified names (+ {len(short_checks)} short refs) to {check_file}.")
for n in sorted(fq_names):
    print(f"  REF: {n}")
