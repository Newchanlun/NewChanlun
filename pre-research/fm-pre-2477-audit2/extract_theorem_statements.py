#!/usr/bin/env python3
"""
从 Candidates.lean、StructureLaws.lean、Witnesses.lean 精确提取所有 theorem 声明原文
（从 theorem 到 `:=` 之前，保持原样逐字不改），供 REPORT.md 第六节逐字收录。
"""
import re
from pathlib import Path

BASE = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2477-step2")
FILES = [
    "formal_math/ChanExplore/Step2477/Candidates.lean",
    "formal_math/ChanExplore/Step2477/StructureLaws.lean",
    "formal_math/ChanExplore/Step2477/Witnesses.lean",
]

def extract_from_file(path: Path):
    lines = path.read_text(encoding="utf-8").splitlines()
    out = []
    i = 0
    n = len(lines)
    while i < n:
        m = re.match(r"^(private\s+)?theorem\s+(\S+)", lines[i])
        if m:
            start_ln = i + 1
            is_priv = bool(m.group(1))
            name = m.group(2)
            stmt_lines = []
            j = i
            while j < n:
                line = lines[j]
                if ":=" in line:
                    idx = line.find(":=")
                    stmt_lines.append(line[:idx].rstrip())
                    break
                else:
                    stmt_lines.append(line)
                j += 1
            out.append((start_ln, is_priv, name, "\n".join(stmt_lines)))
            i = j + 1
        else:
            i += 1
    return out

def main():
    md_lines = []
    total_pub = 0
    total_priv = 0
    for rel in FILES:
        p = BASE / rel
        thms = extract_from_file(p)
        pub = [t for t in thms if not t[1]]
        priv = [t for t in thms if t[1]]
        total_pub += len(pub)
        total_priv += len(priv)
        md_lines.append(f"### `{rel}`（公开定理 {len(pub)} 条，私有引理 {len(priv)} 条）")
        md_lines.append("")
        md_lines.append("```lean")
        for ln, is_priv, name, stmt in thms:
            md_lines.append(f"-- L{ln} ({'private' if is_priv else 'public'}): {name}")
            md_lines.append(stmt)
            md_lines.append("")
        md_lines.append("```")
        md_lines.append("")
    out_path = BASE / "build/theorems_verbatim.md"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(md_lines), encoding="utf-8")
    print(f"Extracted {total_pub} public + {total_priv} private = {total_pub + total_priv} theorems -> {out_path}")

if __name__ == "__main__":
    main()
