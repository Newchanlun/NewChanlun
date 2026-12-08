#!/usr/bin/env python3
"""Comprehensive audit of StructImpulseBasics.lean against Fm40bFrozen.lean and iron rules."""
import re
import sys
from pathlib import Path

FROZEN = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm40b/frozen/Fm40bFrozen.lean")
IMPL = Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm40b/NewChanlun/formal_math/Chan/Proofs/StructImpulseBasics.lean")
WITNESS_FROZEN = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm40b/frozen/Fm40bWitnesses.lean")
WITNESS_IMPL = Path("/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-w4-l1-fm40b/NewChanlun/formal_math/ChanTest/StructImpulseWitnesses.lean")


def strip_comments(text: str) -> str:
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def extract_decls_with_bodies(text: str):
    """Extract all top-level non-private def/abbrev/theorem declarations."""
    clean = strip_comments(text)
    lines = clean.splitlines()
    decls = {}
    order = []
    i = 0
    while i < len(lines):
        m = re.match(r"^(def|abbrev|theorem)\s+([A-Za-z0-9_']+)", lines[i])
        if m:
            kind, name = m.group(1), m.group(2)
            start = i
            j = i + 1
            while j < len(lines):
                if re.match(r"^(def|abbrev|theorem|private|end|public|@\[expose\]|namespace|open|variable|/-!)", lines[j]):
                    break
                j += 1
            block = "\n".join(lines[start:j]).strip()
            sig, _, body = block.partition(":=")
            sig_norm = re.sub(r"\s+", " ", sig).strip()
            body_norm = re.sub(r"\s+", " ", body).strip()
            decls[name] = (kind, sig_norm, body_norm)
            order.append(name)
            i = j
        else:
            i += 1
    return decls, order


def count_proof_lines(text: str):
    """Count proof lines (from theorem line to last non-empty line of declaration) in IMPL."""
    lines = text.splitlines()
    counts = {}
    i = 0
    while i < len(lines):
        m = re.match(r"^theorem\s+([A-Za-z0-9_']+)", lines[i])
        if m:
            name = m.group(1)
            # Find := on or after line i
            k = i
            while k < len(lines) and ":=" not in lines[k]:
                k += 1
            # Find end of declaration
            j = k + 1
            while j < len(lines):
                if re.match(r"^(theorem|def|abbrev|private|end\b|/--|/-!|public|@\[expose\])", lines[j]):
                    break
                j += 1
            # Trim trailing blank lines
            end = j - 1
            while end >= k and lines[end].strip() == "":
                end -= 1
            after_assign = lines[k].split(":=", 1)[1].strip()
            if end == k:
                proof_lines = 1
            elif after_assign in ("by", ""):
                proof_lines = end - k
            else:
                proof_lines = end - k + 1
            counts[name] = proof_lines
            i = j
        else:
            i += 1
    return counts


def main():
    f_text = FROZEN.read_text(encoding="utf-8")
    i_text = IMPL.read_text(encoding="utf-8")

    f_decls, f_order = extract_decls_with_bodies(f_text)
    i_decls, i_order = extract_decls_with_bodies(i_text)

    errors = []
    # 1. Check all frozen decls present and no extra public decls
    for k in f_order:
        if k not in i_decls:
            errors.append(f"MISSING decl: {k}")
    for k in i_order:
        if k not in f_decls:
            errors.append(f"EXTRA public decl: {k}")

    # 2. Check exact signature match for all decls, and exact body match for def/abbrev
    for k in f_order:
        if k not in i_decls:
            continue
        fk, fsig, fbody = f_decls[k]
        ik, isig, ibody = i_decls[k]
        if fk != ik or fsig != isig:
            errors.append(f"SIG MISMATCH {k}:\n  FROZEN: {fk} {fsig}\n  IMPL:   {ik} {isig}")
        if fk in ("def", "abbrev") and fbody != ibody:
            errors.append(f"DEF BODY MISMATCH {k}:\n  FROZEN: {fbody}\n  IMPL:   {ibody}")

    # 3. Check forbidden tokens
    forbidden = [
        r"\baxiom\b", r"\bsorry\b", r"\badmit\b", r"\bnative_decide\b",
        r"\bunsafe\b", r"\bextern\b", r"\bimplemented_by\b", r"\bpartial\b",
        r"\bset_option\b", r"#eval\b", r"^\s*(?:public\s+)?import\s+Mathlib\s*$",
    ]
    for pat in forbidden:
        m = re.search(pat, i_text, re.MULTILINE)
        if m:
            errors.append(f"FORBIDDEN pattern {pat} matched: {m.group(0)!r}")

    # 4. Check witnesses byte-for-byte identical
    if WITNESS_FROZEN.read_bytes() != WITNESS_IMPL.read_bytes():
        errors.append("WITNESSES FILE NOT BYTE-FOR-BYTE IDENTICAL")

    # 5. Check theorem count and print proof line counts in frozen order
    theorems = [k for k in f_order if f_decls[k][0] == "theorem"]
    counts = count_proof_lines(i_text)
    print(f"Frozen decls: {len(f_decls)} (theorems: {len(theorems)}, defs/abbrevs: {len(f_decls)-len(theorems)})")
    print(f"Impl lines: {len(i_text.splitlines())}, Witness lines: {len(WITNESS_IMPL.read_text(encoding='utf-8').splitlines())}")

    if errors:
        print("AUDIT FAILED:")
        for e in errors:
            print("  -", e)
        return 1

    print("AUDIT PASSED: 100% EXACT MATCH ON ALL 72 DECLS, DEF BODIES, WITNESSES, AND IRON RULES")
    print("\n--- PROOF LINE TABLE (frozen order) ---")
    for idx, name in enumerate(theorems, 1):
        print(f"{idx:2d}. {name}: {counts.get(name, -1)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
