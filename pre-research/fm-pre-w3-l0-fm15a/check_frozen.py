import re
from pathlib import Path

frozen_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm15a/Fm15AFrozen.lean")
impl_path = Path("/Volumes/AgentStorage/fm/work/w3-fm15a-proof/formal_math/Chan/Proofs/CutChainBasics.lean")

frozen = frozen_path.read_text(encoding="utf-8")
impl = impl_path.read_text(encoding="utf-8")

def normalize_ws(s: str) -> str:
    return " ".join(s.split())

# 1. Extract defs and theorems from frozen
frozen_defs = re.findall(r"(def\s+(\w+)[\s\S]*?)(?=\n\n|\Z)", frozen)
frozen_thms = re.findall(r"(theorem\s+(\w+)[\s\S]*?):=\s*by\s+sorry", frozen)

print(f"Frozen defs: {len(frozen_defs)}, Frozen thms: {len(frozen_thms)}")
assert len(frozen_defs) == 3
assert len(frozen_thms) == 18

# Check defs verbatim in impl
for body, name in frozen_defs:
    assert body in impl, f"Def mismatch for {name}"
    print(f"  [OK] def {name}")

# Check theorems signature verbatim in impl and count proof lines
impl_lines = impl.splitlines()
for sig, name in frozen_thms:
    # Find theorem in impl
    m = re.search(rf"(?m)^theorem\s+{re.escape(name)}\b([\s\S]*?):=\s*by\b", impl)
    assert m, f"Missing theorem {name}"
    impl_sig = f"theorem {name}{m.group(1)}"
    assert normalize_ws(sig) == normalize_ws(impl_sig), (
        f"Signature mismatch for {name}:\n  FROZEN: {normalize_ws(sig)}\n  IMPL:   {normalize_ws(impl_sig)}"
    )
    # Count proof lines (from line after `:= by` to next top-level comment/decl/end)
    start_pos = m.end()
    start_line_idx = impl[:start_pos].count("\n")  # 0-based line containing `:= by`
    end_line_idx = start_line_idx + 1
    while end_line_idx < len(impl_lines):
        line = impl_lines[end_line_idx]
        if line == "" or line.startswith("/--") or line.startswith("/-!") or line.startswith("theorem ") or line.startswith("private ") or line.startswith("end"):
            # check if next non-empty line is indented (blank line inside proof)
            if line == "":
                j = end_line_idx + 1
                while j < len(impl_lines) and impl_lines[j] == "":
                    j += 1
                if j < len(impl_lines) and impl_lines[j].startswith("  "):
                    end_line_idx += 1
                    continue
            break
        end_line_idx += 1
    proof_lines = end_line_idx - (start_line_idx + 1)
    print(f"  [OK] theorem {name}: proof_lines={proof_lines}")

# 2. Check no extra public declarations
pub_decls = re.findall(r"(?m)^(def|theorem|abbrev|lemma|structure|inductive|instance|opaque|example)\s+(\w+)", impl)
expected_pub = {n for _, n in frozen_defs} | {n for _, n in frozen_thms}
actual_pub = {n for _, n in pub_decls}
assert actual_pub == expected_pub, f"Public decl mismatch: extra={actual_pub - expected_pub}, missing={expected_pub - actual_pub}"
print(f"[OK] Exact public decl set ({len(actual_pub)} items)")

# 3. Check forbidden words in code
forbidden_code = ["axiom", "sorry", "admit", "native_decide", "unsafe", "extern", "implemented_by", "partial", "set_option", "#eval"]
for w in forbidden_code:
    assert not re.search(rf"\b{re.escape(w)}\b", impl), f"Forbidden token in impl: {w}"
assert not re.search(r"(?m)^(?:public\s+)?import\s+Mathlib\s*$", impl), "Whole Mathlib import"
print("[OK] No forbidden tokens")

# 4. Check docstrings
docs = re.findall(r"/-[!-][\s\S]*?-/", impl)
forbidden_doc = ["全部", "均", "仅当", "最小", "主干已有", "本 PR", "本PR", "—", "--"]
for d in docs:
    body = d[3:-2]
    for w in forbidden_doc:
        assert w not in body, f"Forbidden word '{w}' in docstring: {d}"
print(f"[OK] Checked {len(docs)} docstrings, no forbidden words")

# 5. Check every public theorem has a docstring directly preceding it
for _, name in frozen_thms:
    assert re.search(rf"/--[\s\S]*?-/\n(?:theorem\s+{re.escape(name)}\b)", impl), f"Missing docstring before {name}"
print("[OK] Every public theorem has a preceding docstring")
