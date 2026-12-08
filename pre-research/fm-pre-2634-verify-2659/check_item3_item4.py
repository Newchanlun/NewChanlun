#!/usr/bin/env python3
"""独立核对阻断项 3（属性是否全部基于主线定义）与阻断项 4（backed_by 背书是否真实且与求值定义匹配）。"""

import json
from pathlib import Path
import re
import subprocess
import sys

REPO = Path("/var/tmp/fm-pre-2634-verify-2659/repo")
LOCAL_JSON = REPO / "formal_lab/tools/smallmodel/local.json"
VOCAB_JSON = REPO / "formal_lab/tools/smallmodel/vocab.json"
OUT_DIR = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2634-verify-2659")

# 允许的纯结构辅助（取下标、拆 Option、主线结果比较等）与主线 Chan.Defs 符号
ALLOWED_MAINLINE_OPS = {
    "overlapsList?",
    "Seg.range",
    "Center.CanSeedCenter",
    "Center.window?",
    "overlaps",
    "gapUp",
    "gapDown",
    "contains",
    "extRun",
    "extendsWith",
    "leavesUp",
    "leavesDown",
    "nineAt",
    "dir",
    "relPos",
    "zZone",
}


def check_item3():
    rows = json.loads(LOCAL_JSON.read_text(encoding="utf-8"))
    print(f"=== 阻断项 3：local.json 共 {len(rows)} 项 ===")
    # 检查是否出现直接比较价格或区间端点的写法（.lo / .hi / .start / .stop / < / > / ≤ / ≥ 但非 threshold ≤ extRun）
    suspicious = []
    summary_by_pattern = {}
    for row in rows:
        expr = row["lean"]
        # 剔除偏移数字以便归类审阅
        norm = re.sub(r"i\+[0-9]+", "i+K", expr)
        norm = re.sub(r"\b[3-9]\s*≤\s*extRun", "M ≤ extRun", norm)
        summary_by_pattern.setdefault(norm, []).append(row["id"])
        # 检查是否访问 .lo / .hi / .zigStart / .zigEnd 等价位或端点字段
        if re.search(r"\.(lo|hi|zigStart|zigEnd|prices)\b", expr):
            suspicious.append((row["id"], "访问价位或端点字段", expr))
        # 检查是否出现 < 或 >（除了 =>）
        cleaned = expr.replace("=>", "  ")
        if re.search(r"[<>]", cleaned):
            suspicious.append((row["id"], "包含原始序比较符号", expr))
        # 检查 ≤ / ≥ 是否仅用于常量与 extRun 比较
        if "≤" in cleaned or "≥" in cleaned:
            if not re.search(r"decide\s*\(\s*[0-9]+\s*≤\s*extRun\s+xs\s+\(i\+[0-9]+\)\s*\)", cleaned):
                suspicious.append((row["id"], "非 extRun 阈值的不等比较", expr))
    print(f"归类模式数：{len(summary_by_pattern)}")
    for pat, ids in summary_by_pattern.items():
        print(f"  [{len(ids):2d} 项] {ids[0]} .. {ids[-1]} : {pat}")
    print(f"可疑自算价位/端点项数：{len(suspicious)}")
    for item in suspicious:
        print("  SUSPICIOUS:", item)
    return rows, suspicious


def check_item4(local_rows):
    vocab_rows = json.loads(VOCAB_JSON.read_text(encoding="utf-8"))
    print(f"\n=== 阻断项 4：local.json ({len(local_rows)} 项) 与 vocab.json ({len(vocab_rows)} 项) 背书核查 ===")
    backing_map = {}
    for src_name, rows in (("local.json", local_rows), ("vocab.json", vocab_rows)):
        for r in rows:
            b = r.get("backed_by", "")
            if b:
                backing_map.setdefault(b, []).append((src_name, r["id"], r["lean"]))

    unique_names = sorted(backing_map.keys())
    print(f"去重后非空 backed_by 定理数：{len(unique_names)}")

    lean_lines = [
        "import Lean",
        "import Chan.Proofs.CleanSplitBase",
        "import Chan.Proofs.CenterBasics",
        "import Chan.Proofs.InterfaceLaws",
        "import Chan.Proofs.SymmetryBasics",
        "open Lean Meta",
        "def targetNames : List Name := [",
        "  " + ",\n  ".join(f"`{n}" for n in unique_names),
        "]",
        "run_cmd",
        "  let env ← getEnv",
        "  for n in targetNames do",
        "    match env.find? n with",
        "    | some info =>",
        "      let kind := match info with",
        "        | .thmInfo _ => \"theorem\"",
        "        | .defnInfo _ => \"def\"",
        "        | .axiomInfo _ => \"axiom\"",
        "        | _ => \"other\"",
        "      let tyStr ← Elab.Command.liftTermElabM do",
        "        let fmt ← Meta.ppExpr info.type",
        "        pure (fmt.pretty 120)",
        "      let modName := match env.getModuleIdxFor? n with",
        "        | some idx => (env.header.moduleNames[idx.toNat]?).map toString |>.getD \"unknown\"",
        "        | none => \"unknown\"",
        "      let obj := Json.mkObj [(\"name\", toJson n.toString), (\"exists\", toJson true), (\"kind\", toJson kind), (\"module\", toJson modName), (\"type\", toJson tyStr)]",
        "      liftM (IO.println obj.compress)",
        "    | none =>",
        "      let obj := Json.mkObj [(\"name\", toJson n.toString), (\"exists\", toJson false)]",
        "      liftM (IO.println obj.compress)",
    ]
    probe_lean = OUT_DIR / "probe_backed_by.lean"
    probe_lean.write_text("\n".join(lean_lines) + "\n", encoding="utf-8")

    proc = subprocess.run(
        ["lake", "env", "lean", str(probe_lean)],
        cwd=REPO / "formal_lab",
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    if proc.returncode != 0:
        print("Lean 核查脚本运行失败：", proc.returncode)
        print(proc.stdout)
        print(proc.stderr)
        sys.exit(2)

    results = {}
    for line in proc.stdout.splitlines():
        if line.strip().startswith("{"):
            rec = json.loads(line)
            results[rec["name"]] = rec

    missing = []
    report_rows = []
    for name in unique_names:
        rec = results.get(name, {"name": name, "exists": False})
        usages = backing_map[name]
        local_ids = [uid for src, uid, _ in usages if src == "local.json"]
        vocab_ids = [uid for src, uid, _ in usages if src == "vocab.json"]
        if not rec.get("exists") or rec.get("kind") != "theorem":
            missing.append((name, rec))
        report_rows.append(
            {
                "backed_by": name,
                "exists": rec.get("exists", False),
                "kind": rec.get("kind"),
                "module": rec.get("module"),
                "type": rec.get("type"),
                "local_count": len(local_ids),
                "local_sample": local_ids[:4],
                "vocab_count": len(vocab_ids),
                "vocab_sample": vocab_ids[:4],
            }
        )
        print(f"\n定理：{name}")
        print(f"  存在={rec.get('exists')} 类别={rec.get('kind')} 模块={rec.get('module')}")
        print(f"  类型：{rec.get('type')}")
        print(f"  local.json 引用 ({len(local_ids)}): {local_ids}")
        print(f"  vocab.json 引用 ({len(vocab_ids)}): {vocab_ids}")

    (OUT_DIR / "item4_backed_by_check.json").write_text(
        json.dumps(report_rows, ensure_ascii=False, indent=2) + "\n", encoding="utf-8"
    )
    print(f"\n缺失或非定理的 backed_by 数量：{len(missing)}")
    if missing:
        for m in missing:
            print("  MISSING:", m)
        sys.exit(1)


if __name__ == "__main__":
    local_rows, susp = check_item3()
    check_item4(local_rows)
    if susp:
        sys.exit(1)
