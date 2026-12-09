#!/usr/bin/env python3
import re, hashlib, pathlib, sys

frozen_path = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm34/frozen/Fm34Frozen.lean")
impl_path = pathlib.Path("/var/tmp/fm-pre-w4-l1-fm34/repo/formal_math/Chan/Proofs/BaseInstanceBasics.lean")
wit_frozen = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm34/frozen/Fm34Witnesses.lean")
wit_impl = pathlib.Path("/var/tmp/fm-pre-w4-l1-fm34/repo/formal_math/ChanTest/BaseInstanceWitnesses.lean")

assert wit_frozen.read_bytes() == wit_impl.read_bytes(), "Witness file differs from frozen!"
print("Witness SHA256:", hashlib.sha256(wit_impl.read_bytes()).hexdigest())
print("Witness lines:", len(wit_impl.read_text().splitlines()))

frozen_txt = frozen_path.read_text()
impl_txt = impl_path.read_text()
print("BaseInstanceBasics lines:", len(impl_txt.splitlines()))

# Extract public decls (non-private def/theorem/abbrev/structure/inductive)
decl_re = re.compile(r'^(def|theorem|lemma|abbrev|structure|inductive)\s+([A-Za-z0-9_\']+)', re.M)
frozen_decls = decl_re.findall(frozen_txt)
impl_decls = decl_re.findall(impl_txt)
print("Frozen public decls:", len(frozen_decls))
print("Impl public decls:", len(impl_decls))
assert frozen_decls == impl_decls, f"Mismatch:\n{frozen_decls}\nvs\n{impl_decls}"

# Check exact theorem signature match (from 'theorem <name>' up to ':=')
def extract_sigs(txt):
    sigs = {}
    for m in re.finditer(r'(?m)^theorem\s+([A-Za-z0-9_\']+)(.*?):=', txt, re.S):
        sigs[m.group(1)] = m.group(2).strip()
    return sigs

fsigs = extract_sigs(frozen_txt)
isigs = extract_sigs(impl_txt)
assert set(fsigs.keys()) == set(isigs.keys()), "Theorem names mismatch!"
for name in fsigs:
    assert fsigs[name] == isigs[name], f"Signature mismatch for {name}:\nFROZEN:\n{fsigs[name]}\nIMPL:\n{isigs[name]}"
print("All 18 theorem signatures match frozen verbatim!")

# Check helper defs verbatim
def extract_defs(txt):
    defs = {}
    for m in re.finditer(r'(?m)^def\s+([A-Za-z0-9_\']+)(.*?)(?=\n\n|\nend Helpers)', txt, re.S):
        defs[m.group(1)] = m.group(2).strip()
    return defs

fdefs = extract_defs(frozen_txt)
idefs = extract_defs(impl_txt)
assert fdefs == idefs, f"Helper defs mismatch!\n{fdefs}\nvs\n{idefs}"
print("All 6 helper defs match frozen verbatim!")

# Check forbidden tokens outside doc comments
no_comments = re.sub(r'/-.*?-/', '', impl_txt, flags=re.S)
no_comments = re.sub(r'--.*', '', no_comments)
for tok in ["axiom", "sorry", "admit", "native_decide", "unsafe", "extern", "implemented_by", "partial", "set_option", "#eval"]:
    hits = re.findall(rf'\b{re.escape(tok)}\b' if tok[0].isalpha() else re.escape(tok), no_comments)
    assert not hits, f"Forbidden token {tok} found: {hits}"
print("Zero forbidden tokens in code!")

# Count proof lines per theorem
lines = impl_txt.splitlines()
thm_starts = []
for idx, line in enumerate(lines, 1):
    m = re.match(r'^theorem\s+([A-Za-z0-9_\']+)', line)
    if m:
        thm_starts.append((m.group(1), idx))

for i, (name, start) in enumerate(thm_starts):
    # find ':=' line
    assign_line = start
    while assign_line <= len(lines) and ':=' not in lines[assign_line - 1]:
        assign_line += 1
    # find end of theorem (blank line before next doc/end/theorem)
    end_line = assign_line
    while end_line < len(lines) and lines[end_line].strip() != '':
        end_line += 1
    proof_lines = end_line - assign_line
    if lines[assign_line - 1].strip().endswith(':= by'):
        pass
    elif ':=' in lines[assign_line - 1] and lines[assign_line - 1].split(':=')[1].strip():
        proof_lines = max(1, end_line - assign_line + 1)
    print(f"THM {i+1:2d} {name}: start={start}, assign={assign_line}, end={end_line}, proof_lines={proof_lines}")
