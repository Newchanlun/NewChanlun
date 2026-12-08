#!/usr/bin/env python3
import json
import subprocess
from pathlib import Path

REPO = Path("/var/tmp/fm-pre-w4-audit-verify-fm85/repo")
FM = REPO / "formal_math"

print("=== 1. B-42 in Literal/PenAndSegment.lean and Math/LiteralRefutations.lean ===")
for rel in ["Chan/Audit/Literal/PenAndSegment.lean", "Chan/Audit/Math/LiteralRefutations.lean"]:
    p = FM / rel
    lines = p.read_text(encoding="utf-8").splitlines()
    print(f"\n--- {rel} ---")
    for idx, l in enumerate(lines, 1):
        if "b42" in l.lower():
            start = max(1, idx - 5)
            end = min(len(lines), idx + 15)
            print(f"[lines {start}-{end}]")
            for k in range(start, end + 1):
                print(f"  {k}: {lines[k-1]}")

print("\n=== 2. FM60A-052 and FM60A-058 in inventory/cases.jsonl ===")
inv = {json.loads(l)["case_id"]: json.loads(l) for l in (FM / "sources/cases/fm60a/inventory/cases.jsonl").read_text(encoding="utf-8").splitlines() if l.strip()}
for cid in ["FM60A-052", "FM60A-058"]:
    print(cid, json.dumps(inv[cid], ensure_ascii=False))

print("\n=== 3. ChanTest witnesses referenced in draft REPORT.md ===")
for rel, pat in [
    ("ChanTest/Fm2555CasesWitnesses.lean", "case054"),
    ("ChanTest/Fm2597CasesAndReachWitnesses.lean", "eval_T7_054"),
]:
    p = FM / rel
    if p.exists():
        lines = p.read_text(encoding="utf-8").splitlines()
        print(f"\n--- {rel} ---")
        for idx, l in enumerate(lines, 1):
            if pat in l:
                for k in range(max(1, idx - 4), min(len(lines), idx + 18) + 1):
                    print(f"  {k}: {lines[k-1]}")
    else:
        print(f"MISSING: {rel}")

print("\n=== 4. Check Lean identifiers mentioned in draft REPORT.md ===")
idents = [
    "ConsolDiv", "macdSeq", "posSum", "negSum", "thirdBuyAt", "thirdSellAt",
    "thirdBuyEvent", "thirdSellEvent", "isFirstBuy", "isSecondBuy", "isSecondSell",
    "isThirdBuy", "isThirdSell", "isPseudoThirdSell", "MakesNewExtreme",
    "CanSeedCenter", "seedBounds", "LevelTower", "BlockRule", "nineAt",
    "NestedDivChain", "extendsWith", "newPenRule", "ValidPenPair", "parsePens",
    "SmallDivTriggersBigTurn", "klineNormalize", "scanLocalFractals", "extremeAt",
    "b42_penProofCase1Literal", "b42_penProofCase2Literal",
    "b42_penProofCasesPartitionLiteral", "refute_b42_penProofCasesPartitionLiteral",
]
all_lean = list((FM / "Chan").rglob("*.lean")) + list((FM / "ChanTest").rglob("*.lean"))
corpus = [(str(p.relative_to(FM)), p.read_text(encoding="utf-8")) for p in all_lean]
for name in idents:
    hits = [rel for rel, txt in corpus if name in txt]
    print(f"  {name}: {len(hits)} files -> {hits[:3]}")
