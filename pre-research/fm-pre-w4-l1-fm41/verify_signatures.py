#!/usr/bin/env python3
import hashlib
import re
from pathlib import Path

FROZEN = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm41/frozen/Fm41Frozen.lean").read_text(encoding="utf-8")
FROZEN_WIT = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm41/frozen/Fm41Witnesses.lean").read_bytes()
IMPL = Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm41/NewChanlun/formal_math/Chan/Proofs/DivergenceBasics.lean").read_text(encoding="utf-8")
IMPL_WIT = Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm41/NewChanlun/formal_math/ChanTest/DivergenceWitnesses.lean").read_bytes()

# 1. Check witness byte-for-byte identity
assert FROZEN_WIT == IMPL_WIT, "Witness file differs from frozen!"
wit_sha = hashlib.sha256(IMPL_WIT).hexdigest()
assert wit_sha == "3f165baddd2f808128e15edd2de6ae768891251318208ed05ea404508aa90033", wit_sha
print(f"WITNESS_EXACT_MATCH: sha256={wit_sha}, lines={len(IMPL_WIT.decode().splitlines())}")

# 2. Check forbidden constructs in IMPL
forbidden = [
    r"\baxiom\b", r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b",
    r"\bunsafe\b", r"\bextern\b", r"\bimplemented_by\b", r"\bpartial\b",
    r"\bset_option\b", r"#eval\b", r"^\s*(?:public\s+)?import\s+Mathlib\s*$",
]
for pat in forbidden:
    m = re.search(pat, IMPL, re.MULTILINE)
    assert m is None, f"Forbidden pattern matched: {pat} -> {m.group(0)}"
print("FORBIDDEN_CHECK: PASS (0 hits)")

# 3. Extract all public declarations in FROZEN and IMPL
def extract_public_decls(text):
    lines = text.splitlines()
    decls = []
    i = 0
    while i < len(lines):
        line = lines[i]
        m = re.match(r"^(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque)\s+([A-Za-z0-9_'?.]+)", line)
        if m:
            kind, name = m.group(1), m.group(2)
            # collect preceding docstring if any
            doc_lines = []
            j = i - 1
            if j >= 0 and lines[j].rstrip().endswith("-/"):
                while j >= 0:
                    doc_lines.insert(0, lines[j])
                    if lines[j].lstrip().startswith("/--"):
                        break
                    j -= 1
            # collect signature up to ':='
            sig_lines = []
            k = i
            while k < len(lines):
                sig_lines.append(lines[k])
                if ":=" in lines[k]:
                    break
                k += 1
            sig_text = "\n".join(sig_lines)
            sig_before_assign = sig_text.split(":=", 1)[0].rstrip()
            # find end of declaration (next top-level non-indented non-empty line or EOF)
            p = k + 1
            while p < len(lines):
                if lines[p] != "" and not lines[p].startswith(" ") and not lines[p].startswith("\t"):
                    break
                p += 1
            # trim trailing empty lines
            end_line = p - 1
            while end_line >= k and lines[end_line].strip() == "":
                end_line -= 1
            # proof lines: if ':=' is followed by 'by', count lines after ':='; else count from line after ':=' or 1 if inline
            after_assign = sig_text.split(":=", 1)[1].strip()
            if after_assign == "by":
                proof_lines = end_line - k
            else:
                proof_lines = max(1, end_line - k + (1 if after_assign else 0))
            decls.append((kind, name, "\n".join(doc_lines), sig_before_assign, i + 1, end_line + 1, proof_lines))
            i = p
        else:
            i += 1
    return decls

f_decls = extract_public_decls(FROZEN)
i_decls = extract_public_decls(IMPL)

print(f"FROZEN_PUBLIC_COUNT={len(f_decls)}, IMPL_PUBLIC_COUNT={len(i_decls)}")
assert len(f_decls) == 24 and len(i_decls) == 24, (len(f_decls), len(i_decls))

for idx, (fd, id_) in enumerate(zip(f_decls, i_decls), 1):
    assert fd[0] == id_[0], f"Kind mismatch at {idx}: {fd[0]} vs {id_[0]}"
    assert fd[1] == id_[1], f"Name mismatch at {idx}: {fd[1]} vs {id_[1]}"
    assert fd[2] == id_[2], f"Docstring mismatch at {fd[1]}:\nFROZEN:\n{fd[2]}\nIMPL:\n{id_[2]}"
    assert fd[3] == id_[3], f"Signature mismatch at {fd[1]}:\nFROZEN:\n{fd[3]}\nIMPL:\n{id_[3]}"
    print(f"{idx:2d}. {id_[1]} | lines {id_[4]}-{id_[5]} | proof_lines={id_[6]}")

print(f"IMPL_TOTAL_LINES={len(IMPL.splitlines())}")
print("ALL_24_EXACT_MATCH: PASS")
