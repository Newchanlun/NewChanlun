#!/usr/bin/env python3
"""Audit Fm32Stmts.lean and Fm32Witnesses.lean against brief constraints."""
import os, re, pathlib

root = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm32")
stmts_path = root / "Fm32Stmts.lean"
wit_path = root / "Fm32Witnesses.lean"
fm_root = pathlib.Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-draft-fm32/formal_math")

FORBIDDEN = [
    ("native_decide", r"\bnative_decide\b"),
    ("axiom", r"\baxiom\b"),
    ("unsafe", r"\bunsafe\b"),
    ("implemented_by", r"\bimplemented_by\b"),
    ("set_option", r"\bset_option\b"),
    ("#eval", r"#eval\b"),
    ("em-dash", r"—"),
    ("lesson-cite", r"\[\d{3}:\d+\]|第\d+课"),
]

for p in [stmts_path, wit_path]:
    txt = p.read_text(encoding="utf-8")
    for label, pat in FORBIDDEN:
        m = re.findall(pat, txt)
        assert not m, f"FORBIDDEN {label} found in {p.name}: {m}"
    if p == wit_path:
        assert not re.search(r"\bsorry\b", txt), "sorry found in Fm32Witnesses.lean!"

decl_pat = re.compile(r"^(?:theorem|def|abbrev|lemma|structure|inductive)\s+([A-Za-z0-9_']+)", re.M)
stmts_decls = decl_pat.findall(stmts_path.read_text(encoding="utf-8"))
wit_decls = decl_pat.findall(wit_path.read_text(encoding="utf-8"))
stmts_thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", stmts_path.read_text(encoding="utf-8"), re.M)
wit_thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", wit_path.read_text(encoding="utf-8"), re.M)

# Collect existing public declarations on mainline (excluding our two new files)
existing = set()
for dirpath, _, filenames in os.walk(fm_root):
    if ".lake" in dirpath:
        continue
    for fn in filenames:
        if not fn.endswith(".lean"):
            continue
        fp = pathlib.Path(dirpath) / fn
        if fp.name in ("PenBasics.lean", "PenBasicsWitnesses.lean"):
            continue
        for name in decl_pat.findall(fp.read_text(encoding="utf-8", errors="ignore")):
            existing.add(name)

coll_stmts = sorted(set(stmts_decls) & existing)
coll_wit = sorted(set(wit_decls) & existing)
print(f"Fm32Stmts.lean: {len(stmts_decls)} public decls ({len(stmts_thms)} theorems), collisions with mainline: {coll_stmts}")
print(f"Fm32Witnesses.lean: {len(wit_decls)} public decls ({len(wit_thms)} theorems), collisions with mainline: {coll_wit}")
assert not coll_stmts, f"Name collisions in Fm32Stmts.lean: {coll_stmts}"
print("AUDIT PASSED!")
