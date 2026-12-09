#!/usr/bin/env python3
import re
import subprocess
from pathlib import Path

FROZEN = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm25/inputs/Fm25Frozen.lean").read_text()
IMPL = Path("/var/tmp/fm-pre-w4-l1-fm25/formal_math/Chan/Proofs/SignalBasics.lean").read_text()
WIT_FROZEN = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm25/inputs/Fm25Witnesses.lean").read_bytes()
WIT_IMPL = Path("/var/tmp/fm-pre-w4-l1-fm25/formal_math/ChanTest/SignalWitnesses.lean").read_bytes()

assert WIT_FROZEN == WIT_IMPL, "SignalWitnesses.lean differs from frozen!"
print("WITNESS_EXACT_MATCH: OK")

def extract_public_decls(text):
    # Extract every non-private def/theorem header up to `:=`
    lines = text.splitlines()
    decls = []
    i = 0
    while i < len(lines):
        m = re.match(r"^(theorem|def)\s+([A-Za-z0-9_?'`]+)", lines[i])
        if m:
            kind, name = m.group(1), m.group(2)
            start = i
            buf = [lines[i]]
            if kind == "theorem":
                while ":=" not in lines[i]:
                    i += 1
                    buf.append(lines[i])
                header = "\n".join(buf).split(":= by")[0].strip()
                j = i + 1
                while j < len(lines) and lines[j].strip() != "" and not re.match(r"^(/--|theorem|def|private|end|section)", lines[j]):
                    j += 1
                proof_lines = j - (i + 1)
            else:
                j = i + 1
                while j < len(lines) and lines[j].strip() != "":
                    buf.append(lines[j])
                    j += 1
                header = "\n".join(buf).strip()
                proof_lines = 0
                i = j - 1
            decls.append((kind, name, header, proof_lines))
        i += 1
    return decls

f_decls = extract_public_decls(FROZEN)
i_decls = extract_public_decls(IMPL)

f_map = {name: (kind, hdr) for kind, name, hdr, _ in f_decls}
i_map = {name: (kind, hdr, pl) for kind, name, hdr, pl in i_decls}

assert set(f_map.keys()) == set(i_map.keys()), f"Key mismatch: {set(f_map.keys()) ^ set(i_map.keys())}"
for name, (fkind, fhdr) in f_map.items():
    ikind, ihdr, pl = i_map[name]
    assert fkind == ikind, f"Kind mismatch on {name}"
    assert fhdr == ihdr, f"Header/body mismatch on {name}:\n--- FROZEN ---\n{fhdr}\n--- IMPL ---\n{ihdr}"

print(f"DECL_EXACT_MATCH: OK ({len(f_decls)} public declarations: {sum(1 for k,_,_,_ in f_decls if k=='theorem')} theorems, {sum(1 for k,_,_,_ in f_decls if k=='def')} defs)")

print("\n=== PROOF LINE COUNTS (in frozen order) ===")
for idx, (kind, name, _, _) in enumerate(f_decls):
    if kind == "theorem":
        _, _, pl = i_map[name]
        print(f"{name}\t{pl}")
