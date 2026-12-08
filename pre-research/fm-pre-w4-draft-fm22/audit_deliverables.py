#!/usr/bin/env python3
"""核查 Fm22Stmts.lean 与 Fm22Witnesses.lean 的命名冲突、禁用构造与 SHA-256。"""
import hashlib
import pathlib
import re

TASK_DIR = pathlib.Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm22")
REPO_FM = pathlib.Path("/var/tmp/fm-pre-w4-draft-fm22/repo/formal_math")

STMTS = TASK_DIR / "Fm22Stmts.lean"
WITS = TASK_DIR / "Fm22Witnesses.lean"

BANNED = [
    ("native_decide", r"\bnative_decide\b"),
    ("axiom", r"\baxiom\b"),
    ("unsafe", r"\bunsafe\b"),
    ("implemented_by", r"\bimplemented_by\b"),
    ("set_option", r"\bset_option\b"),
    ("#eval", r"#eval\b"),
    ("extern", r"@\[extern\b|\bextern\b"),
    ("partial", r"\bpartial\b"),
    ("lesson_cite", r"\[\d{3}:\d+\]"),
    ("em_dash", r"—|--\s*—"),
]

def extract_decls(text: str):
    return re.findall(r"^(?:theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z0-9_']+)", text, re.M)

def main():
    # 收集主干已有全部顶层声明名与命名空间
    existing_full = set()
    existing_short = set()
    for path in list((REPO_FM / "Chan").rglob("*.lean")) + list((REPO_FM / "ChanTest").rglob("*.lean")):
        txt = path.read_text(encoding="utf-8", errors="ignore")
        ns_matches = re.findall(r"^namespace\s+([A-Za-z0-9_.]+)", txt, re.M)
        ns = ns_matches[0] if ns_matches else ""
        for name in extract_decls(txt):
            existing_short.add(name)
            if ns:
                existing_full.add(f"{ns}.{name}")
            else:
                existing_full.add(name)

    for label, fp, ns in [
        ("Fm22Stmts.lean", STMTS, "Chan.Proofs.CarryNineBasics"),
        ("Fm22Witnesses.lean", WITS, "ChanTest.CarryNineWitnesses"),
    ]:
        data = fp.read_bytes()
        text = data.decode("utf-8")
        sha = hashlib.sha256(data).hexdigest()
        decls = extract_decls(text)
        thms = re.findall(r"^theorem\s+([A-Za-z0-9_']+)", text, re.M)
        defs = re.findall(r"^(?:def|abbrev|structure|inductive)\s+([A-Za-z0-9_']+)", text, re.M)
        print(f"=== {label} ===")
        print(f"  SHA-256: {sha}")
        print(f"  theorems ({len(thms)}): {thms}")
        print(f"  defs ({len(defs)}): {defs}")
        sorry_cnt = len(re.findall(r"\bsorry\b", text))
        print(f"  sorry count: {sorry_cnt}")
        for bname, pat in BANNED:
            hits = re.findall(pat, text)
            if hits:
                print(f"  [BANNED HIT] {bname}: {hits}")
        full_clash = [f"{ns}.{d}" for d in decls if f"{ns}.{d}" in existing_full]
        short_clash = [d for d in decls if d in existing_short]
        print(f"  full-name clashes with baseline: {full_clash}")
        print(f"  short-name overlaps with baseline (different namespace): {short_clash}")

if __name__ == "__main__":
    main()
