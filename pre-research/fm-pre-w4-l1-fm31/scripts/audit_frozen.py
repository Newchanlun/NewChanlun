#!/usr/bin/env python3
import re
from pathlib import Path

frozen_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm31/frozen/Fm31Frozen.lean")
proof_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm31/work/FractalBasics.lean")
witness_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm31/work/FractalBasicsWitnesses.lean")

frozen_text = frozen_path.read_text()
proof_text = proof_path.read_text()
witness_text = witness_path.read_text()

# 1. Check forbidden tokens
forbidden = [
    r"\baxiom\b", r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b",
    r"\bunsafe\b", r"\bextern\b", r"\bimplemented_by\b", r"\bpartial\b",
    r"set_option\s+linter", r"#eval\b", r"^import\s+Mathlib\b"
]
for label, txt in [("FractalBasics.lean", proof_text), ("FractalBasicsWitnesses.lean", witness_text)]:
    for pat in forbidden:
        hits = re.findall(pat, txt, re.M)
        if hits:
            raise SystemExit(f"FORBIDDEN {pat} in {label}: {hits}")
print("Forbidden token check: PASS")

# 2. Extract all public declarations from proof_text
pub_decls = re.findall(r"^(?:abbrev|def|theorem)\s+(\S+)", proof_text, re.M)
frozen_decls = re.findall(r"^(?:abbrev|def|theorem)\s+(\S+)", frozen_text, re.M)
print(f"Frozen decl count: {len(frozen_decls)}, Proof public decl count: {len(pub_decls)}")
assert set(pub_decls) == set(frozen_decls), f"Mismatch! extra={set(pub_decls)-set(frozen_decls)}, missing={set(frozen_decls)-set(pub_decls)}"
assert len(pub_decls) == len(frozen_decls), "Duplicate decls!"
print("Public decl set exact match: PASS")

# 3. Extract doc + header of every theorem and full block of every def/abbrev in frozen
def extract_blocks(text):
    lines = text.splitlines()
    blocks = {}
    i = 0
    while i < len(lines):
        if lines[i].startswith("/--"):
            doc_start = i
            while not lines[i].rstrip().endswith("-/"):
                i += 1
            doc = "\n".join(lines[doc_start:i+1])
            i += 1
            m = re.match(r"^(abbrev|def|theorem)\s+(\S+)", lines[i])
            if m:
                kind, name = m.group(1), m.group(2)
                decl_start = i
                i += 1
                while i < len(lines) and lines[i] != "":
                    i += 1
                body = "\n".join(lines[decl_start:i])
                blocks[name] = (kind, doc, body, decl_start + 1, i)
        i += 1
    return blocks

frozen_blocks = extract_blocks(frozen_text)
proof_blocks = extract_blocks(proof_text)

assert set(frozen_blocks.keys()) == set(frozen_decls), f"Parse mismatch: {set(frozen_decls) - set(frozen_blocks.keys())}"

print("\nPer-theorem comparison & proof line counts:")
for name in frozen_decls:
    fkind, fdoc, fbody, _, _ = frozen_blocks[name]
    pkind, pdoc, pbody, pstart, pend = proof_blocks[name]
    assert fkind == pkind, f"{name}: kind mismatch"
    assert fdoc == pdoc, f"{name}: doc mismatch!\nFROZEN:\n{fdoc}\nPROOF:\n{pdoc}"
    if fkind in ("abbrev", "def"):
        assert fbody == pbody, f"{name}: def body mismatch!\nFROZEN:\n{fbody}\nPROOF:\n{pbody}"
    else:
        assert fbody.endswith(":= by sorry"), f"{name}: unexpected frozen theorem ending"
        prefix = fbody[:-len(" sorry")]
        assert pbody.startswith(prefix), f"{name}: signature mismatch!\nFROZEN PREFIX:\n{prefix}\nPROOF:\n{pbody[:len(prefix)+40]}"
        # count proof lines after `:= by`
        sig_lines = prefix.count("\n") + 1
        total_lines = pbody.count("\n") + 1
        proof_lines = total_lines - sig_lines
        print(f"  {name}: sig_match=OK, proof_lines={proof_lines}")

print(f"\nFile line counts:")
print(f"  FractalBasics.lean: {len(proof_text.splitlines())}")
print(f"  FractalBasicsWitnesses.lean: {len(witness_text.splitlines())}")
print("ALL FROZEN CHECKS PASSED!")
