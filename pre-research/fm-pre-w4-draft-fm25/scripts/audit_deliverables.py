#!/usr/bin/env python3
import hashlib
import os
import re
from pathlib import Path

BASE = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm25")
ORB_FM = Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-draft-fm25/formal_math")

STMTS = BASE / "Fm25Stmts.lean"
WITS = BASE / "Fm25Witnesses.lean"

FORBIDDEN_TOKENS = [
    r"\bnative_decide\b",
    r"\baxiom\b",
    r"\bunsafe\b",
    r"\bimplemented_by\b",
    r"\bset_option\b",
    r"#eval\b",
]
DASHES = ["——", "—", "–"]

def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def extract_decls(text: str):
    decls = []
    for lineno, line in enumerate(text.splitlines(), 1):
        m = re.match(r"^\s*(?:theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z0-9_'.?]+)", line)
        if m:
            kind = line.strip().split()[0]
            decls.append((lineno, kind, m.group(1)))
    return decls

def check_lean_file(p: Path, allow_sorry: bool):
    text = p.read_text(encoding="utf-8")
    lines = text.splitlines()
    print(f"=== {p.name} ===")
    print(f"  lines: {len(lines)}, bytes: {p.stat().st_size}, sha256: {sha256_file(p)}")
    for pat in FORBIDDEN_TOKENS:
        hits = [i for i, l in enumerate(lines, 1) if re.search(pat, l)]
        if hits:
            print(f"  [FAIL] forbidden {pat} at lines {hits}")
    for d in DASHES:
        hits = [i for i, l in enumerate(lines, 1) if d in l]
        if hits:
            print(f"  [FAIL] dash {d!r} at lines {hits}")
    sorry_hits = [i for i, l in enumerate(lines, 1) if re.search(r"\bsorry\b", l) and not l.strip().startswith("--") and not l.strip().startswith("/-")]
    print(f"  sorry_lines: {len(sorry_hits)} (allow_sorry={allow_sorry})")
    if not allow_sorry and sorry_hits:
        print(f"  [FAIL] unexpected sorry at lines {sorry_hits}")
    decls = extract_decls(text)
    thms = [d for d in decls if d[1] in ("theorem", "lemma")]
    defs = [d for d in decls if d[1] not in ("theorem", "lemma")]
    print(f"  theorems: {len(thms)}, defs/other: {len(defs)}")
    for ln, k, name in decls:
        print(f"    L{ln}: {k} {name}")
    return decls

def scan_main_decls():
    main_names = {}
    extra_files = [
        "Chan/Proofs/TrendTypeBasics.lean",
        "Chan/Proofs/RealEndpoints.lean",
        "Chan/Proofs/TowerCloseout.lean",
        "Chan/Proofs/SecondPointCandidatesCausality.lean",
        "Chan/Proofs/SecondPointCandidatesRules.lean",
        "ChanTest/Closeout2320Witnesses.lean",
        "ChanTest/Closeout2320Regressions.lean",
    ]
    print("\n=== Extra main files theorem listing ===")
    for rel in extra_files:
        fp = ORB_FM / rel
        if not fp.exists():
            print(f"  [MISSING] {rel}")
            continue
        decls = extract_decls(fp.read_text(encoding="utf-8"))
        thms = [d for d in decls if d[1] in ("theorem", "lemma")]
        print(f"  {rel}: {len(thms)} theorems")
        for ln, k, name in thms:
            print(f"    L{ln}: {name}")

    print("\n=== Checking namespace/name collisions across formal_math/ ===")
    for root, _, files in os.walk(ORB_FM):
        if ".lake" in root:
            continue
        for fn in files:
            if not fn.endswith(".lean"):
                continue
            fp = Path(root) / fn
            rel = fp.relative_to(ORB_FM)
            txt = fp.read_text(encoding="utf-8", errors="ignore")
            ns = ""
            for lineno, line in enumerate(txt.splitlines(), 1):
                m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)", line)
                if m_ns:
                    ns = m_ns.group(1)
                m = re.match(r"^\s*(?:theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z0-9_'.?]+)", line)
                if m:
                    nm = m.group(1)
                    fqn = f"{ns}.{nm}" if ns else nm
                    main_names.setdefault(nm, []).append((str(rel), lineno, fqn))
    return main_names

def check_phase_return_in_main():
    print("\n=== Grep phaseAt / 0, 1, 0, 3, 2, 3, 0 in formal_math/ ===")
    for root, _, files in os.walk(ORB_FM):
        if ".lake" in root:
            continue
        for fn in files:
            if not fn.endswith(".lean"):
                continue
            fp = Path(root) / fn
            rel = fp.relative_to(ORB_FM)
            txt = fp.read_text(encoding="utf-8", errors="ignore")
            for lineno, line in enumerate(txt.splitlines(), 1):
                if "0, 1, 0, 3" in line or "phaseAt" in line:
                    if str(rel).startswith("Chan/Defs/Signal/"):
                        continue
                    print(f"  {rel}:{lineno}: {line.strip()}")

def main():
    s_decls = check_lean_file(STMTS, allow_sorry=True)
    w_decls = check_lean_file(WITS, allow_sorry=False)
    main_names = scan_main_decls()
    print("\n=== Short-name collision check against formal_math/ ===")
    for label, decls, my_ns in [
        ("Fm25Stmts", s_decls, "Chan.Proofs.SignalBasics"),
        ("Fm25Witnesses", w_decls, "ChanTest.SignalWitnesses"),
    ]:
        collisions = 0
        for ln, k, nm in decls:
            if nm in main_names:
                collisions += 1
                print(f"  [{label}] {my_ns}.{nm} (L{ln}) shares short name with: {main_names[nm]}")
        if collisions == 0:
            print(f"  [{label}] 0 short-name collisions across entire formal_math/")
    check_phase_return_in_main()

if __name__ == "__main__":
    main()
