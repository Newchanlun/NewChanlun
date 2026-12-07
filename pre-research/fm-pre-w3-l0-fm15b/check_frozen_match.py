import re
from pathlib import Path

frozen_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm15b/Fm15BFrozen.lean")
impl_path = Path("/Volumes/AgentStorage/fm/work/w3-fm15b-proof/formal_math/Chan/Proofs/AltBasics.lean")

frozen_text = frozen_path.read_text(encoding="utf-8")
impl_text = impl_path.read_text(encoding="utf-8")

def extract_theorems(text):
    # Match from `theorem ` up to `:=`
    lines = text.splitlines()
    res = []
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("theorem "):
            start = i
            header_lines = [line]
            while ":=" not in lines[i]:
                i += 1
                header_lines.append(lines[i])
            full = "\n".join(header_lines)
            head_before_eq = full.split(":=", 1)[0].strip()
            name = head_before_eq.split()[1]
            # Find proof end: next blank line before doc/section/theorem/private/end
            proof_start_line = i
            j = i
            # check if single line proof after :=
            after_eq = lines[i].split(":=", 1)[1].strip()
            if after_eq and after_eq != "by" and not after_eq.startswith("by "):
                proof_lines = 1
            elif after_eq.startswith("by ") and after_eq != "by":
                # could be single line `:= by sorry` or `:= by ...`
                k = i + 1
                while k < len(lines) and (lines[k].startswith("  ") or lines[k].strip() == ""):
                    if lines[k].strip() == "":
                        break
                    k += 1
                proof_lines = k - i
            else:
                # starts after `:=` or `:= by` on next lines
                k = i + 1
                while k < len(lines):
                    if lines[k].strip() == "":
                        break
                    if not lines[k].startswith(" "):
                        break
                    k += 1
                proof_lines = k - i - 1
            res.append((name, head_before_eq, start + 1, proof_lines))
        i += 1
    return res

f_thms = extract_theorems(frozen_text)
i_thms = extract_theorems(impl_text)

print(f"Frozen theorems: {len(f_thms)}, Impl theorems: {len(i_thms)}")
assert len(f_thms) == 40, f"Expected 40 frozen theorems, got {len(f_thms)}"
assert len(i_thms) == 40, f"Expected 40 impl theorems, got {len(i_thms)}"

mismatches = 0
for (fn, fh, _, _), (in_, ih, iline, plines) in zip(f_thms, i_thms):
    if fn != in_ or fh != ih:
        print(f"MISMATCH on {fn} vs {in_}:")
        print("  FROZEN:", repr(fh))
        print("  IMPL  :", repr(ih))
        mismatches += 1
    else:
        print(f"OK  {fn:38s}  line={iline:3d}  proof_lines={plines}")

assert mismatches == 0, f"Found {mismatches} theorem mismatches!"

# Check public declarations
pub_decls = []
for idx, line in enumerate(impl_text.splitlines(), 1):
    if re.match(r"^(def|theorem|lemma|structure|inductive|abbrev|class|instance|opaque|axiom)\b", line):
        pub_decls.append((idx, line.split()[0], line.split()[1]))

print(f"\nPublic declarations count: {len(pub_decls)} (expected 41: Seg.withSource + 40 theorems)")
assert len(pub_decls) == 41, f"Unexpected public declarations: {pub_decls}"
assert pub_decls[0][1] == "def" and pub_decls[0][2] == "Seg.withSource"

# Check forbidden tokens
forbidden = ["axiom", "sorry", "admit", "native_decide", "unsafe", "extern", "implemented_by", "partial", "set_option", "#eval", "import Mathlib"]
for tok in forbidden:
    if tok in impl_text:
        raise AssertionError(f"Forbidden token found: {tok}")
print("Forbidden token check: PASSED")

# Check docstrings against banned words (excluding exact copies from frozen)
frozen_docs = set(re.findall(r"/--[\s\S]*?-/", frozen_text))
impl_docs = re.findall(r"/--[\s\S]*?-/", impl_text)
module_docs = re.findall(r"/-![\s\S]*?-/", impl_text)

banned_doc_words = ["全部", "均", "仅当", "最小", "主干已有", "本 PR", "—", "--"]
for d in module_docs + impl_docs:
    if d in frozen_docs:
        continue
    # ignore the `/--` and `-/` delimiters when checking `--`
    inner = d[3:-2]
    for w in banned_doc_words:
        if w in inner:
            print(f"BANNED WORD '{w}' in new doc: {d}")
            raise AssertionError(f"Banned word {w} in doc")
print("Docstring check: PASSED")

# Check every frozen doc is preserved verbatim
for fd in frozen_docs:
    if fd not in impl_text:
        raise AssertionError(f"Frozen docstring missing or altered: {fd}")
print(f"Frozen docstrings preserved ({len(frozen_docs)}): PASSED")
