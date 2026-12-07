#!/usr/bin/env python3
"""Verify that on FINAL_HEAD:
1. Changed files relative to FINAL_BASE are strictly the 12 target files.
2. Stripping all Lean comments & docstrings leaves all 12 files byte-identical to R1 head e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2.
"""
import hashlib, subprocess, sys
from pathlib import Path

R1_HEAD = "e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2"
FINAL_BASE = "92813154b5a82427a9604cb2ee24a1e4dbe33925"
FINAL_HEAD = "027f207bdb0f78ee78cba0904287a7d8a34bcb46"
REPO = Path("/Volumes/AgentStorage/fm/work/fm-pre-2570-rework/checkout")
FILES = [
    "formal_math/Chan/Proofs/DirectionReadersDefs.lean",
    "formal_math/Chan/Proofs/DirectionReadersStructure.lean",
    "formal_math/Chan/Proofs/DirectionReadersReachability.lean",
    "formal_math/Chan/Proofs/DirectionReadersCoupling.lean",
    "formal_math/ChanTest/Fm2555StructureWitnesses.lean",
    "formal_math/ChanTest/Fm2555OscReachabilityWitnesses.lean",
    "formal_math/ChanTest/Fm2555TrendReachabilityWitnesses.lean",
    "formal_math/ChanTest/Fm2555CasesWitnesses.lean",
    "formal_math/ChanTest/Fm2555CouplingWitnesses.lean",
    "formal_math/ChanTest/Fm2555MatrixAndExtraWitnesses.lean",
    "formal_math/ChanTest/Fm2555BridgeFramesWitnesses.lean",
    "formal_math/ChanTest/Fm2555JoinedFrameWitnesses.lean",
]

def strip_lean_comments(src: str) -> str:
    """Strip nested /- ... -/ (including /-! and /--) and -- line comments, respecting string literals."""
    out = []
    i, n = 0, len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i:i+2] == "/-":
                depth += 1; i += 2
            elif src[i:i+2] == "-/":
                depth -= 1; i += 2
            else:
                i += 1
        elif in_str:
            out.append(src[i])
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i+1]); i += 2
            elif src[i] == '"':
                in_str = False; i += 1
            else:
                i += 1
        else:
            if src[i] == '"':
                in_str = True; out.append(src[i]); i += 1
            elif src[i:i+2] == "/-":
                depth = 1; i += 2
            elif src[i:i+2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(src[i]); i += 1
    assert depth == 0 and not in_str, f"Unclosed comment/string: depth={depth}, in_str={in_str}"
    lines = [ln.rstrip() for ln in "".join(out).splitlines() if ln.strip() != ""]
    return "\n".join(lines) + "\n"

def main():
    changed = subprocess.check_output(
        ["git", "-C", str(REPO), "diff", "--name-only", FINAL_BASE, FINAL_HEAD], text=True
    ).splitlines()
    assert sorted(changed) == sorted(FILES), f"Path mismatch relative to {FINAL_BASE}: {changed}"
    print(f"Changed files relative to {FINAL_BASE}: {len(changed)} (strictly the 12 target files)")

    mismatches = 0
    for rel in FILES:
        old_src = subprocess.check_output(["git", "-C", str(REPO), "show", f"{R1_HEAD}:{rel}"], text=True)
        new_src = subprocess.check_output(["git", "-C", str(REPO), "show", f"{FINAL_HEAD}:{rel}"], text=True)
        old_stripped = strip_lean_comments(old_src)
        new_stripped = strip_lean_comments(new_src)
        h_old = hashlib.sha256(old_stripped.encode("utf-8")).hexdigest()[:16]
        h_new = hashlib.sha256(new_stripped.encode("utf-8")).hexdigest()[:16]
        ok = (old_stripped == new_stripped)
        print(f"  {'OK  ' if ok else 'DIFF'} {rel:60s} old={h_old} new={h_new}")
        if not ok:
            mismatches += 1
    if mismatches:
        sys.exit(1)
    print(f"PASS: all {len(FILES)} files at {FINAL_HEAD} are byte-identical to {R1_HEAD} after stripping comments and docstrings.")

if __name__ == "__main__":
    main()
