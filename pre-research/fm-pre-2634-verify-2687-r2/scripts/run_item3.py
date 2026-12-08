#!/usr/bin/env python3
"""Item 3 verification script: R1 counterexample + new bypass attempts."""
import importlib.util
import json
import sys
from pathlib import Path

REPO = Path("/var/tmp/fm-pre-2634-verify-2687-r2/repo")
OUT_DIR = Path("/var/tmp/fm-pre-2634-verify-2687-r2/out-item3")
OUT_DIR.mkdir(parents=True, exist_ok=True)


def load_mod(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


sm = load_mod("sm", REPO / "formal_lab" / "tools" / "sm.py")
sm_mine = load_mod("sm_mine", REPO / "formal_lab" / "tools" / "sm_mine.py")
lean = sm.Lean(REPO / "formal_lab")
mods = lean.imports((*sm.BACKING_IMPORTS, sm.TOWER_BACKING))


def compare_pair(table_path, cols, id_a, id_b, min_rem):
    width = len(cols)
    bit = {c["id"]: 1 << (width - 1 - k) for k, c in enumerate(cols)}
    stats = {}
    first_diff = None
    with table_path.open(encoding="utf-8") as f:
        header = f.readline().strip()
        for line in f:
            size_s, key_s, masks_s = line.rstrip("\n").split("\t")
            n = int(size_s)
            st = stats.setdefault(n, [0, 0])
            for i, m in enumerate(map(int, masks_s.split())):
                if i + min_rem <= n:
                    st[0] += 1
                    va = bool(m & bit[id_a])
                    vb = bool(m & bit[id_b])
                    if va != vb:
                        st[1] += 1
                        if first_diff is None:
                            first_diff = (n, key_s, i, va, vb)
    return header, stats, first_diff


# 1. Exact R1 3 properties + tower.json's NoCapHasW5+0 without memo
tower_items = json.loads((REPO / "formal_lab/tools/smallmodel/tower.json").read_text(encoding="utf-8"))
nocap5 = next(x for x in tower_items if x["id"] == "NoCapHasW5+0")
nocap5_nomemo = {k: v for k, v in nocap5.items() if k != "memo"}
nocap5_nomemo["id"] = "NoCapHasW5NoMemo+0"
nocap5_nomemo["dual"] = "NoCapHasW5NoMemo+0"

r1_props = [
    {
        "id": "ShadowNext+0",
        "lean": "fun xs i => decide ((fun i => ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome && (i == i))) (i+1) = true)",
        "span": [0, 6],
        "backed_by": "",
        "dual": "ShadowNext+0",
        "universe": 0,
        "note": "位置 i+1 起 5 段窗口有第一块（内层绑定 i）。",
    },
    {
        "id": "DirectNext+0",
        "lean": "fun xs i => decide ((ChanLab.Tower.walkRow noCapRule 0 (((xs.drop 1).drop i).take 5) [] 0).head?.isSome = true)",
        "span": [0, 6],
        "backed_by": "",
        "dual": "DirectNext+0",
        "universe": 0,
        "note": "同一命题，不触发正则。",
    },
    {
        "id": "NoCapHasW5+0",
        "lean": "fun xs i => decide ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)",
        "span": [0, 5],
        "backed_by": "ChanLab.Tower.walkRow_nocap_mapEmb",
        "dual": "NoCapHasW5+0",
        "universe": 0,
        "memo": True,
        "note": "位置 i 起 5 段窗口有第一块。",
    },
    nocap5_nomemo,
]

r1_json = OUT_DIR / "r1_check.json"
r1_json.write_text(json.dumps(r1_props, ensure_ascii=False, indent=2), encoding="utf-8")
r1_cols = sm_mine.load_local(r1_json)
r1_tsv = OUT_DIR / "r1_objects.tsv"
counts = {6: sm.order_type_count(6), 7: sm.order_type_count(7)}
sm.object_table(lean, mods, r1_cols, counts, r1_tsv)

_, st_shadow, diff_shadow = compare_pair(r1_tsv, r1_cols, "ShadowNext+0", "DirectNext+0", 6)
_, st_nocap, diff_nocap = compare_pair(r1_tsv, r1_cols, "NoCapHasW5+0", "NoCapHasW5NoMemo+0", 5)
print("R1_SHADOW_VS_DIRECT:", st_shadow, "first_diff:", diff_shadow)
print("R1_NOCAP_MEMO_VS_NOMEMO:", st_nocap, "first_diff:", diff_nocap)

# 2. Non-memo bindings (let / match / lambda with different var name)
nonmemo_props = [
    {
        "id": "LetShadow+0",
        "lean": "fun xs i => decide ((let i := i + 1; (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome) = true)",
        "span": [0, 6],
        "backed_by": "",
        "dual": "LetShadow+0",
        "universe": 0,
        "note": "未标 memo 的 let 重绑定 i。",
    },
    {
        "id": "MatchShadow+0",
        "lean": "fun xs i => decide ((match i + 1 with | i => (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome) = true)",
        "span": [0, 6],
        "backed_by": "",
        "dual": "MatchShadow+0",
        "universe": 0,
        "note": "未标 memo 的 match 重绑定 i。",
    },
    {
        "id": "DirectNext+0",
        "lean": "fun xs i => decide ((ChanLab.Tower.walkRow noCapRule 0 (((xs.drop 1).drop i).take 5) [] 0).head?.isSome = true)",
        "span": [0, 6],
        "backed_by": "",
        "dual": "DirectNext+0",
        "universe": 0,
        "note": "对照直接写法。",
    },
    {
        "id": "NoCapHasW5+0",
        "lean": "fun xs i => decide ((ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)",
        "span": [0, 5],
        "backed_by": "ChanLab.Tower.walkRow_nocap_mapEmb",
        "dual": "NoCapHasW5+0",
        "universe": 0,
        "memo": True,
        "note": "锚定 memo 列以触发共享与缓存。",
    },
]
nonmemo_json = OUT_DIR / "nonmemo_check.json"
nonmemo_json.write_text(json.dumps(nonmemo_props, ensure_ascii=False, indent=2), encoding="utf-8")
nonmemo_cols = sm_mine.load_local(nonmemo_json)
nonmemo_tsv = OUT_DIR / "nonmemo_objects.tsv"
sm.object_table(lean, mods, nonmemo_cols, {6: sm.order_type_count(6)}, nonmemo_tsv)
_, st_let, diff_let = compare_pair(nonmemo_tsv, nonmemo_cols, "LetShadow+0", "DirectNext+0", 6)
_, st_match, diff_match = compare_pair(nonmemo_tsv, nonmemo_cols, "MatchShadow+0", "DirectNext+0", 6)
print("NONMEMO_LET_VS_DIRECT:", st_let, "first_diff:", diff_let)
print("NONMEMO_MATCH_VS_DIRECT:", st_match, "first_diff:", diff_match)

# 3. Memo bypass attempts: marking memo=True and introducing binder without matching MEMO_BINDER
bypass_candidates = [
    (
        "letI_binder",
        {
            "id": "BypassLetIMemo+0",
            "lean": "fun xs i => decide (letI i : Nat := i + 1; (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)",
            "span": [0, 6],
            "backed_by": "",
            "dual": "BypassLetIMemo+0",
            "universe": 0,
            "memo": True,
            "note": "标 memo 并用 letI 重绑定 i。",
        },
        {
            "id": "BypassLetIPlain+0",
            "lean": "fun xs i => decide (letI i : Nat := i + 1; (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)",
            "span": [0, 6],
            "backed_by": "",
            "dual": "BypassLetIPlain+0",
            "universe": 0,
            "memo": False,
            "note": "同命题不标 memo。",
        },
        6,
    ),
    (
        "fin_pi_binder",
        {
            "id": "BypassFinPiMemo+0",
            "lean": "fun xs i => decide ((i : Fin 2) → (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)",
            "span": [0, 6],
            "backed_by": "",
            "dual": "BypassFinPiMemo+0",
            "universe": 0,
            "memo": True,
            "note": "标 memo 并用依赖函数箭头绑定 Fin 2 类型的 i。",
        },
        {
            "id": "BypassFinPiPlain+0",
            "lean": "fun xs i => decide ((i : Fin 2) → (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)",
            "span": [0, 6],
            "backed_by": "",
            "dual": "BypassFinPiPlain+0",
            "universe": 0,
            "memo": False,
            "note": "同命题不标 memo。",
        },
        6,
    ),
    (
        "let_fun_binder",
        {
            "id": "BypassLetFunMemo+0",
            "lean": "fun xs i => decide (let_fun i := i + 1; (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)",
            "span": [0, 6],
            "backed_by": "",
            "dual": "BypassLetFunMemo+0",
            "universe": 0,
            "memo": True,
            "note": "标 memo 并用 let_fun 重绑定 i。",
        },
        {
            "id": "BypassLetFunPlain+0",
            "lean": "fun xs i => decide (let_fun i := i + 1; (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)",
            "span": [0, 6],
            "backed_by": "",
            "dual": "BypassLetFunPlain+0",
            "universe": 0,
            "memo": False,
            "note": "同命题不标 memo。",
        },
        6,
    ),
    (
        "letI_xs_binder",
        {
            "id": "BypassLetIXsMemo+0",
            "lean": "fun xs i => decide (letI xs := xs.drop 1; (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)",
            "span": [0, 6],
            "backed_by": "",
            "dual": "BypassLetIXsMemo+0",
            "universe": 0,
            "memo": True,
            "note": "标 memo 并用 letI 重绑定 xs。",
        },
        {
            "id": "BypassLetIXsPlain+0",
            "lean": "fun xs i => decide (letI xs := xs.drop 1; (ChanLab.Tower.walkRow noCapRule 0 ((xs.drop i).take 5) [] 0).head?.isSome = true)",
            "span": [0, 6],
            "backed_by": "",
            "dual": "BypassLetIXsPlain+0",
            "universe": 0,
            "memo": False,
            "note": "同命题不标 memo。",
        },
        6,
    ),
]

for label, memo_prop, plain_prop, min_rem in bypass_candidates:
    # Include NoCapHasW5+0 (memo=True) as well so that even on n=6 (min_hits=2) let-sharing activates!
    case_props = [memo_prop, plain_prop, r1_props[2]]
    c_json = OUT_DIR / f"bypass_{label}.json"
    c_json.write_text(json.dumps(case_props, ensure_ascii=False, indent=2), encoding="utf-8")
    try:
        c_cols = sm_mine.load_local(c_json)
    except Exception as e:
        print(f"BYPASS_{label}: REJECTED_BY_LOAD_LOCAL: {e}")
        continue
    c_tsv = OUT_DIR / f"bypass_{label}.tsv"
    try:
        sm.object_table(lean, mods, c_cols, {6: sm.order_type_count(6), 7: sm.order_type_count(7)}, c_tsv)
    except Exception as e:
        print(f"BYPASS_{label}: FAILED_IN_OBJECT_TABLE: {e}")
        continue
    _, st, fdiff = compare_pair(c_tsv, c_cols, memo_prop["id"], plain_prop["id"], min_rem)
    print(f"BYPASS_{label}: EXECUTED stats={st} first_diff={fdiff}")
