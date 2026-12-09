#!/usr/bin/env python3
import hashlib
import re
from pathlib import Path

BASE = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm34")
REPO = Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-draft-fm34/repo/formal_math")

STMTS = BASE / "Fm34Stmts.lean"
WITNESSES = BASE / "Fm34Witnesses.lean"

BANNED = ["native_decide", "axiom", "unsafe", "implemented_by", "set_option", "#eval"]
DECL_RE = re.compile(r"^\s*(?:private\s+)?(?:theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_'.]*)", re.M)
THM_RE = re.compile(r"^\s*theorem\s+([A-Za-z_][A-Za-z0-9_'.]*)", re.M)

def sha256(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()

def collect_mainnet_decls():
    names = set()
    for sub in ("Chan", "ChanTest"):
        for f in (REPO / sub).rglob("*.lean"):
            txt = f.read_text(encoding="utf-8", errors="ignore")
            for m in DECL_RE.finditer(txt):
                names.add(m.group(1))
    return names

mainnet_names = collect_mainnet_decls()
print(f"Mainnet declaration basenames scanned: {len(mainnet_names)}")

ok = True
for label, path, allow_sorry in [("Fm34Stmts.lean", STMTS, True), ("Fm34Witnesses.lean", WITNESSES, False)]:
    txt = path.read_text(encoding="utf-8")
    print(f"\n=== {label} ===")
    print(f"SHA-256: {sha256(path)}")
    print(f"Lines: {len(txt.splitlines())}")
    thms = THM_RE.findall(txt)
    decls = DECL_RE.findall(txt)
    print(f"Theorems ({len(thms)}): {thms}")
    print(f"All decls ({len(decls)}): {decls}")
    for b in BANNED:
        if re.search(rf"\b{re.escape(b)}\b" if b[0].isalpha() else re.escape(b), txt):
            print(f"FAIL: banned token '{b}' found in {label}")
            ok = False
    if not allow_sorry and re.search(r"\bsorry\b", txt):
        print(f"FAIL: sorry found in {label}")
        ok = False
    if "—" in txt:
        print(f"FAIL: em-dash found in {label}")
        ok = False
    collisions = [d for d in decls if d in mainnet_names]
    if collisions:
        print(f"WARN/CHECK: basename collisions with mainnet in {label}: {collisions}")
    else:
        print(f"OK: zero basename collisions with mainnet")

if not ok:
    raise SystemExit(1)
print("\nALL CHECKS PASSED")
