#!/usr/bin/env python3
import re
from pathlib import Path

frozen_p = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm30/Fm30Frozen.lean").read_text(encoding="utf-8")
actual_p = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm30/KlineBasics.lean").read_text(encoding="utf-8")
frozen_w = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm30/Fm30Witnesses.lean").read_text(encoding="utf-8")
actual_w = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm30/KlineBasicsWitnesses.lean").read_text(encoding="utf-8")

def extract_public_decls(text: str):
    """Extract (kind, name, sig_up_to_assign) for non-private def/theorem/abbrev."""
    lines = text.splitlines()
    decls = []
    i = 0
    while i < len(lines):
        m = re.match(r"^(def|theorem|abbrev)\s+([A-Za-z0-9_']+)\b", lines[i])
        if m:
            kind, name = m.group(1), m.group(2)
            buf = [lines[i]]
            while ":=" not in buf[-1] and i + 1 < len(lines):
                i += 1
                buf.append(lines[i])
            full = "\n".join(buf)
            sig = full.split(":=", 1)[0].strip()
            # normalize whitespace
            sig_norm = re.sub(r"\s+", " ", sig)
            decls.append((kind, name, sig_norm))
        i += 1
    return decls

fp_decls = extract_public_decls(frozen_p)
ap_decls = extract_public_decls(actual_p)
fw_decls = extract_public_decls(frozen_w)
aw_decls = extract_public_decls(actual_w)

print(f"Frozen proofs public decls: {len(fp_decls)} | Actual: {len(ap_decls)}")
assert fp_decls == ap_decls, f"MISMATCH in proofs:\n{set(fp_decls) ^ set(ap_decls)}"
print("ALL 29 public declarations (2 defs + 27 theorems) in KlineBasics.lean MATCH FROZEN EXACTLY in order, name, binders, and type!")

print(f"Frozen witnesses public decls: {len(fw_decls)} | Actual: {len(aw_decls)}")
assert fw_decls == aw_decls, f"MISMATCH in witnesses:\n{set(fw_decls) ^ set(aw_decls)}"
print("ALL 15 public declarations (9 defs + 6 theorems) in KlineBasicsWitnesses.lean MATCH FROZEN EXACTLY!")

# Check def bodies verbatim for KlineBasics.lean
for def_name in ["mapMergedBar", "lastDir"]:
    pat = rf"def {def_name}\b.*?(?=\n\n|\n/--|\n/-!|\nend\b)"
    fm = re.search(pat, frozen_p, re.S)
    am = re.search(pat, actual_p, re.S)
    assert fm and am and fm.group(0).strip() == am.group(0).strip(), f"Def body mismatch for {def_name}"
print("Helper def bodies in KlineBasics.lean match frozen verbatim!")

# Check KlineBasicsWitnesses.lean diff vs frozen is ONLY proof bodies (`sorry` -> `decide +kernel`)
w_reverted = actual_w.replace(":= by\n  decide +kernel", ":= by sorry")
# Handle multi-line sorry in frozen_w
fw_norm = frozen_w.replace(":= by\n  sorry", ":= by sorry")
assert w_reverted == fw_norm, "KlineBasicsWitnesses.lean differs from frozen outside proof bodies!"
print("KlineBasicsWitnesses.lean matches Fm30Witnesses.lean verbatim except `sorry` -> `decide +kernel`!")

# Check forbidden tokens
forbidden_tokens = [
    r"\baxiom\b", r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b",
    r"\bunsafe\b", r"\bextern\b", r"\bimplemented_by\b", r"\bpartial\b",
    r"\bset_option\b", r"#eval\b", r"#print\b", r"\blemma\b",
    r"\bmacro\b", r"\bsyntax\b", r"\belab\b", r"\bnotation\b",
    r"\binitialize\b", r"\brun_cmd\b", r"\brun_tac\b", r"\bsorryAx\b",
    r"\+native\b", r"-native\b", r"config\s*:=", r"\binclude_str\b",
    r"\bby_elab\b", r"#exit\b",
]
for fname, content in [("KlineBasics.lean", actual_p), ("KlineBasicsWitnesses.lean", actual_w)]:
    for tok in forbidden_tokens:
        hits = re.findall(tok, content)
        assert not hits, f"Forbidden token {tok} found in {fname}: {hits}"
print("Zero forbidden tokens in both files!")

# Check docstrings in KlineBasics.lean
forbidden_doc = ["全部", "均", "仅当", "最小", "主干已有", "本 PR", "—"]
for m in re.finditer(r"/--(.*?)-/", actual_p, re.S):
    doc = m.group(1)
    for w in forbidden_doc:
        assert w not in doc, f"Forbidden word {w!r} in docstring: {doc}"
print("All docstrings in KlineBasics.lean pass Iron Rule 5!")

# Compute proof line counts for all 27 theorems in KlineBasics.lean
lines = actual_p.splitlines()
print("\n=== Per-theorem proof line counts (body lines after `:=`) ===")
i = 0
thm_idx = 0
while i < len(lines):
    m = re.match(r"^theorem\s+([A-Za-z0-9_']+)\b", lines[i])
    if m:
        thm_idx += 1
        name = m.group(1)
        start = i
        # find line with `:=`
        assign_line = i
        while ":=" not in lines[assign_line]:
            assign_line += 1
        # find end of theorem (next blank line or next doc/section/end)
        j = assign_line + 1
        while j < len(lines) and lines[j].strip() != "" and not lines[j].startswith("/--") and not lines[j].startswith("/-!") and lines[j].strip() != "end":
            j += 1
        # if single-line proof on assign_line (e.g. `:= rfl`)
        after_assign = lines[assign_line].split(":=", 1)[1].strip()
        if j == assign_line + 1 and after_assign and after_assign != "by":
            proof_lines = 1
        else:
            proof_lines = j - assign_line - 1
            if after_assign and after_assign != "by":
                proof_lines += 1
        print(f"{thm_idx:2d}. {name}: {proof_lines} 行 (lines {start+1}-{j})")
        i = j
    else:
        i += 1
assert thm_idx == 27
