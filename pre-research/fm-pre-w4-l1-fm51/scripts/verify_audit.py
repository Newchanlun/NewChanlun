#!/usr/bin/env python3
import hashlib
import re
from pathlib import Path

frozen_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm51/Fm51Frozen.lean")
impl_path = Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm51/repo/formal_math/Chan/Proofs/HypothesesBasics.lean")
wit_frozen_path = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm51/Fm51Witnesses.lean")
wit_impl_path = Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm51/repo/formal_math/ChanTest/HypothesesWitnesses.lean")

frozen = frozen_path.read_text()
impl = impl_path.read_text()

# 1. Check witness SHA-256
h_wit_f = hashlib.sha256(wit_frozen_path.read_bytes()).hexdigest()
h_wit_i = hashlib.sha256(wit_impl_path.read_bytes()).hexdigest()
assert h_wit_f == h_wit_i == "9b6e47193fff434b48e40003c8f4b92d00017e86aec4bcd85ad62ae4d65c12fc", (h_wit_f, h_wit_i)
print("Witness SHA-256 exact match:", h_wit_i)
print("Witness line count:", len(wit_impl_path.read_text().splitlines()))
print("Impl line count:", len(impl.splitlines()))

# 2. Extract public defs and theorems from frozen and impl
def extract_decls(text):
    lines = text.splitlines()
    public_decls = []
    i = 0
    while i < len(lines):
        m = re.match(r"^(def|theorem|abbrev|structure|inductive|opaque|instance|axiom)\s+([A-Za-z0-9_'.]+)", lines[i])
        if m:
            kind, name = m.group(1), m.group(2)
            start = i
            j = i
            if kind == "theorem":
                # collect up to := by
                sig_lines = []
                while j < len(lines):
                    sig_lines.append(lines[j])
                    if lines[j].rstrip().endswith(":= by"):
                        break
                    j += 1
                sig = "\n".join(sig_lines)
                # find end of proof (next top-level blank/doc/decl/end)
                k = j + 1
                while k < len(lines):
                    if lines[k] and not lines[k].startswith(" "):
                        break
                    k += 1
                # strip trailing empty lines
                while k > j + 1 and lines[k - 1].strip() == "":
                    k -= 1
                proof_lines = k - (j + 1)
                public_decls.append((kind, name, sig, proof_lines, start + 1))
                i = k
                continue
            else:
                # collect entire def body up to next top-level blank+non-indented or next decl
                body_lines = [lines[j]]
                k = j + 1
                while k < len(lines):
                    if lines[k] and not lines[k].startswith(" "):
                        break
                    body_lines.append(lines[k])
                    k += 1
                while len(body_lines) > 1 and body_lines[-1].strip() == "":
                    body_lines.pop()
                public_decls.append((kind, name, "\n".join(body_lines), 0, start + 1))
                i = k
                continue
        i += 1
    return public_decls

f_decls = extract_decls(frozen)
i_decls = extract_decls(impl)

f_defs = {n: body for k, n, body, _, _ in f_decls if k == "def"}
i_defs = {n: body for k, n, body, _, _ in i_decls if k == "def"}
f_thms = [(n, sig) for k, n, sig, _, _ in f_decls if k == "theorem"]
i_thms = {n: (sig, pl, ln) for k, n, sig, pl, ln in i_decls if k == "theorem"}

print(f"Frozen: {len(f_defs)} defs, {len(f_thms)} thms")
print(f"Impl:   {len(i_defs)} defs, {len(i_thms)} thms")
other_public = [x for x in i_decls if x[0] not in ("def", "theorem")]
assert not other_public, f"Unexpected public decls: {other_public}"
assert set(f_defs.keys()) == set(i_defs.keys()), (set(f_defs) ^ set(i_defs))
for name in f_defs:
    assert f_defs[name] == i_defs[name], f"Def mismatch for {name}:\nFROZEN:\n{f_defs[name]}\nIMPL:\n{i_defs[name]}"
print("All 11 auxiliary defs match verbatim!")

assert set(n for n, _ in f_thms) == set(i_thms.keys()), (set(n for n, _ in f_thms) ^ set(i_thms))
for idx, (name, fsig) in enumerate(f_thms, 1):
    isig, pl, ln = i_thms[name]
    assert fsig == isig, f"Theorem signature mismatch for {name}:\nFROZEN:\n{fsig}\nIMPL:\n{isig}"
    print(f"  {idx:2d}. {name:50s} proof_lines={pl:3d}  line={ln}")
print("All 27 theorem signatures match frozen file character-for-character!")

# 3. Forbidden tokens check (outside comments/docstrings)
# Also raw scan for sorry/admit/native_decide/unsafe/extern/implemented_by/partial/set_option/#eval/axiom
for label, txt in [("HypothesesBasics.lean", impl), ("HypothesesWitnesses.lean", wit_impl_path.read_text())]:
    for tok in ["sorry", "admit", "native_decide", "unsafe", "extern", "implemented_by", "partial", "set_option", "#eval", "axiom"]:
        hits = [f"L{ln}: {line}" for ln, line in enumerate(txt.splitlines(), 1) if re.search(rf"\b{re.escape(tok)}\b" if tok[0].isalpha() else re.escape(tok), line)]
        if hits:
            print(f"SCAN HIT [{label}] {tok}:")
            for h in hits:
                print("   ", h)
