#!/usr/bin/env python3
import json, re
from pathlib import Path

idx = json.loads(Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-survey-b/logs/decl-index.json").read_text())

def search_decls(patterns, dirs=None):
    rx = re.compile("|".join(patterns), re.IGNORECASE)
    res = []
    for r in idx:
        if dirs and not any(r["file"].startswith(d) for d in dirs):
            continue
        if rx.search(r["fqn"]) or rx.search(r["raw"]):
            res.append(r)
    return res

queries = {
    "B15_ConsolDiv_TrendDiv": [r"\bb15\b", r"b15_", r"ConsolDiv", r"TrendDiv", r"w13", r"MakesNewExtreme", r"makesNewExtremeWith"],
    "B16_DivOnline_DivConfirmed": [r"\bb16\b", r"b16_", r"DivOnline", r"DivConfirmed", r"DivergenceObs", r"postHoc", r"circular", r"exAnte", r"exPost"],
    "B17_DivReturnsToCenter": [r"\bb17\b", r"b17_", r"DivReturnsToCenter", r"DivCrossedCore", r"DivTouchedCore", r"ReturnUnderBudget", r"PullbackHyp", r"w15", r"w26"],
    "B18_trendEndClassify": [r"\bb18\b", r"b18_", r"confirmedCase", r"trendEndClassify", r"TrendEndCase", r"internalReversal", r"reverseThird", r"exhaustive"],
    "B19_trendWindow_divJudge": [r"\bb19\b", r"b19_", r"trendWindow", r"divJudge", r"firstPointWith", r"trendFirstBuy_flip", r"connector_dir", r"maAvgForce"],
    "B20_NestedDivChain": [r"\bb20\b", r"b20_", r"NestedDivChain", r"StrictNestedDivChain", r"NestLevelRecord", r"checkedChain", r"PinnedNested", r"w17a"],
    "B21_SmallToBig": [r"\bb21\b", r"b21_", r"SmallDivTriggersBigTurn", r"TurnWithoutSameLevelDiv", r"SmallToBig", r"w18a", r"w18b", r"sameFrameRetrospective"],
    "B22_TrendType": [r"\bb22\b", r"b22_", r"classifyTrend", r"TrendFormingProspect", r"UpTrendCandidate", r"FormingAndCompleted"],
    "B23_HigherCenter": [r"\bb23\b", r"b23_", r"CompletedWave", r"B23CenterWitness", r"HigherCenter"],
}

for qname, pats in queries.items():
    hits = search_decls(pats)
    print(f"\n=== {qname} ({len(hits)} hits) ===")
    for h in hits[:40]:
        print(f"  {h['file']}:{h['line']} [{h['kind']}] {h['fqn']}")
    if len(hits) > 40:
        print(f"  ... ({len(hits)-40} more)")
