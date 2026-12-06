#!/usr/bin/env python3
"""
卫生检查、主干 56 文件 sha256 对照与产物 sha256 清单生成脚本。
"""
import hashlib
import re
import sys
from pathlib import Path

BASE = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2477-step2")
FM = BASE / "formal_math"
LOGS = BASE / "logs"

BANNED = ["sorry", "native_decide", "axiom", "unsafe", "implemented_by", "extern"]

def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()

def strip_lean_comments(src: str) -> str:
    # Remove nested /- ... -/ block comments and -- line comments
    out = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i:i+2] == "/-":
                depth += 1
                i += 2
            elif src[i:i+2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            out.append(src[i])
            if src[i] == "\\" and i + 1 < n:
                out.append(src[i + 1])
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if src[i] == '"':
                in_str = True
                out.append(src[i])
                i += 1
            elif src[i:i+2] == "/-":
                depth = 1
                i += 2
            elif src[i:i+2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)

def run_hygiene():
    lean_files = sorted((FM / "ChanExplore/Step2477").glob("*.lean"))
    lines = ["=== HYGIENE SCAN (ChanExplore/Step2477/*.lean) ==="]
    total_code_hits = 0
    for lf in lean_files:
        raw = lf.read_text(encoding="utf-8")
        code = strip_lean_comments(raw)
        rel = lf.relative_to(BASE)
        file_hits = []
        for tok in BANNED:
            pat = re.compile(r"\b" + re.escape(tok) + r"\b")
            for lineno, line in enumerate(code.splitlines(), 1):
                # Allow AuditAxioms.lean to use #print axioms (token is "axioms", not "axiom")
                if pat.search(line):
                    file_hits.append((tok, lineno, line.strip()))
        total_code_hits += len(file_hits)
        lines.append(f"  {rel}: code_hits={len(file_hits)}")
        for tok, ln, txt in file_hits:
            lines.append(f"    [HIT] {tok} L{ln}: {txt}")
    lines.append(f"TOTAL_CODE_HITS={total_code_hits}")
    (LOGS / "HYGIENE.log").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))
    return total_code_hits == 0

def run_baseline_diff():
    before_path = BASE / "baseline-before.sha256"
    after_path = BASE / "baseline-after.sha256"
    before_lines = [l.strip() for l in before_path.read_text().splitlines() if l.strip()]
    after_lines = []
    for line in before_lines:
        _, rel = line.split("  ", 1)
        p = FM / rel
        after_lines.append(f"{sha256_file(p)}  {rel}")
    after_path.write_text("\n".join(after_lines) + "\n", encoding="utf-8")

    diffs = []
    for b, a in zip(before_lines, after_lines):
        if b != a:
            diffs.append(f"BEFORE: {b}\nAFTER:  {a}")
    diff_out = [
        f"TRUNK_FILES_CHECKED={len(before_lines)}",
        f"DIFF_COUNT={len(diffs)}",
    ] + diffs
    (LOGS / "BASELINE_DIFF.log").write_text("\n".join(diff_out) + "\n", encoding="utf-8")
    print("\n".join(diff_out))
    return len(diffs) == 0

def write_artifacts_sha256():
    targets = []
    for p in sorted(BASE.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(BASE)
        parts = rel.parts
        if parts[0] in ("tmp_work", "private-lib", "build"):
            continue
        if parts[0] == "formal_math" and len(parts) > 1 and parts[1] == "Chan":
            continue
        if rel.name == "artifacts.sha256":
            continue
        targets.append(p)
    lines = [f"{sha256_file(p)}  {p.relative_to(BASE)}" for p in targets]
    (BASE / "artifacts.sha256").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"Wrote artifacts.sha256 ({len(lines)} files)")

def check_report_style():
    rpt = BASE / "REPORT.md"
    if not rpt.exists():
        print("REPORT.md not yet created; skipping style check")
        return True
    text = rpt.read_text(encoding="utf-8")
    dashes = [i + 1 for i, l in enumerate(text.splitlines()) if "—" in l]
    print(f"REPORT.md dash check: lines_with_em_dash={len(dashes)} {dashes[:10]}")
    return len(dashes) == 0

def main():
    ok1 = run_hygiene()
    ok2 = run_baseline_diff()
    write_artifacts_sha256()
    ok3 = check_report_style()
    if not (ok1 and ok2 and ok3):
        sys.exit(1)

if __name__ == "__main__":
    main()
