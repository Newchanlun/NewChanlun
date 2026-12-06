import re
from pathlib import Path

root = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2493-measure")
samples_path = root / "samples_2493.txt"
out_path = root / "formal_math/ChanExplore/Measure2493/CrossCheck.lean"

lines = [l.strip() for l in samples_path.read_text().splitlines() if l.strip()]
samples = []
cur = None
for line in lines:
    if line.startswith("SAMPLE "):
        parts = line.split()
        idx = int(parts[1])
        ps = [int(x) for x in parts[2].split(",")]
        cur = {"idx": idx, "ps": ps, "rows": []}
        samples.append(cur)
    else:
        parts = line.split()
        r = int(parts[0])
        v = int(parts[1])
        depth = int(parts[2])
        l0cov = int(parts[3])
        l1seed = int(parts[4])
        hasrev = int(parts[5])
        nineupg = int(parts[6])
        cuts_str = parts[7]
        # parse [[...],[...]]
        if cuts_str == "[]":
            cuts = []
        else:
            inner = cuts_str[1:-1]
            row_strs = re.findall(r"\[[^\]]*\]", inner)
            cuts = [[int(x) for x in rs[1:-1].split(",") if x] for rs in row_strs]
        cur["rows"].append((r, v, depth, l0cov, l1seed, hasrev, nineupg, cuts))

assert len(samples) == 50
for s in samples:
    assert len(s["rows"]) == 15

header = """import ChanExplore.Measure2493.BaseDefs
import ChanExplore.Measure2493.PartBGates

/-!
# C++ 枚举引擎与 Lean 真实主干规则的 750 组抽样全量对拍

从 `samples_2493.txt` 读入 50 条覆盖全部分支的折线（含默认九段门一与门二的 Filter/Veto 分歧各 12 条、
含逆向块 12 条、含九段升级 8 条、常规 6 条），对全部 3 规则 × 5 变体 = 750 组结果，
直接运行主干 `BlockRule.ends`、`BlockRule.preferred`、`Stage.ascend` 与 `PartBGates` 加门规则，
逐位比对切点表、塔深度、第 0 层被覆盖段数、第 1 层是否成核、第 0 层是否含逆向块、第 0 层九段升级块数。
-/

namespace ChanExplore.Measure2493.CrossCheck

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower
open ChanExplore.Measure2493 ChanExplore.Measure2493.PartB

/-- 按主干规则 `r.ends` / `r.preferred` 构造从起点 0 出发的唯一占优切点行（以燃料终止）。 -/
def walkRow (r : BlockRule.{0}) (k : Nat) (xs : List (Seg Nat)) :
    Nat → List Nat → Nat → List Nat
  | 0, _, i => [i]
  | fuel + 1, past, i =>
    let ws := ((r.ends k xs past i).filter (fun p => r.preferred k xs past i p.1)).map Prod.fst
    match ws with
    | [j] => i :: walkRow r k xs fuel (i :: past) j
    | _ => [i]

/-- 逐层上升生成规范塔的原始切点表及各层段列（以燃料终止）。 -/
def buildCanonical (r : BlockRule.{0}) (xs : List (Seg Nat)) :
    Nat → Nat → Stage Nat → List (List Nat) × Stage Nat
  | 0, _, st => ([], st)
  | fuel + 1, k, st =>
    let lcuts := walkRow r k st.items (st.items.length + 1) [] 0
    if lcuts.length < 2 then ([], st)
    else
      let rawRow := lcuts.filterMap (fun idx => st.raw[idx]?)
      match st.ascend .firstSegment rawRow with
      | none => ([], st)
      | some (_, up) =>
        let (rest, top) := buildCanonical r xs fuel (k + 1) up
        (rawRow :: rest, top)

/-- 由索引 `(rIdx, vIdx)` 映射到 15 个规则变体（3 条现行规则 × 5 种门处理）。 -/
def ruleOf (rIdx vIdx : Nat) : BlockRule.{0} :=
  match rIdx, vIdx with
  | 0, 0 => rCarryNine
  | 0, 1 => carryNineFilterGate .default gate1.{0}
  | 0, 2 => carryNineVeto .default gate1.{0}
  | 0, 3 => carryNineFilterGate .default gate2.{0}
  | 0, 4 => carryNineVeto .default gate2.{0}
  | 1, 0 => rNoCap
  | 1, 1 => noCapFilterGate gate1.{0}
  | 1, 2 => noCapVeto gate1.{0}
  | 1, 3 => noCapFilterGate gate2.{0}
  | 1, 4 => noCapVeto gate2.{0}
  | 2, 0 => rSameLevel0
  | 2, 1 => sameLevel0FilterGate gate1.{0}
  | 2, 2 => sameLevel0Veto rCarryNine gate1.{0}
  | 2, 3 => sameLevel0FilterGate gate2.{0}
  | _, _ => sameLevel0Veto rCarryNine gate2.{0}

/-- 计算单条价格折线在指定规则变体 `(rIdx, vIdx)` 下的全部对拍指标。 -/
def evalOne (ps : List Nat) (rIdx vIdx : Nat) :
    Nat × Nat × Bool × Bool × Nat × List (List Nat) :=
  let xs := prices ps
  let r := ruleOf rIdx vIdx
  let st0 : Stage Nat := ⟨xs, List.range (xs.length + 1)⟩
  let (cuts, _) := buildCanonical r xs (xs.length + 1) 0 st0
  let depth := cuts.length
  let (l0Cov, l1Seed, hasRevL0, nineUpgL0) :=
    match cuts with
    | [] => (0, false, false, 0)
    | row0 :: _ =>
      let pairs := row0.zip row0.tail
      let cov := pairs.foldl (fun acc p => acc + (p.2 - p.1)) 0
      let rev := pairs.any (fun p => isReversedBlock xs p.1 p.2)
      let upg := pairs.foldl (fun acc p =>
        let isNine := match firstSeedFrom xs p.1 with
          | some s => (p.2 == s + 9) && nineAt xs s
          | none => false
        if isNine then acc + 1 else acc) 0
      let l1s := match st0.ascend .firstSegment row0 with
        | some (_, up1) => (firstSeedFrom up1.items 0).isSome
        | none => false
      (cov, l1s, rev, upg)
  (depth, l0Cov, l1Seed, hasRevL0, nineUpgL0, cuts)

/-- 校验一条记录是否与 C++ 引擎完全一致。 -/
def checkEntry (ps : List Nat)
    (e : Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) : Bool :=
  let (rIdx, vIdx, d, cov, l1s, rev, upg, cuts) := e
  evalOne ps rIdx vIdx == (d, cov, l1s, rev, upg, cuts)

/-- 校验单条样本的全部 15 个规则变体是否全部一致。 -/
def checkSample (s : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat))) : Bool :=
  s.2.all (checkEntry s.1)

"""

def fmt_list(lst):
    return "[" + ", ".join(str(x) for x in lst) + "]"

def fmt_cuts(cuts):
    return "[" + ", ".join(fmt_list(r) for r in cuts) + "]"

parts = [header]
for s in samples:
    idx = s["idx"]
    ps_s = fmt_list(s["ps"])
    rows_s = []
    for (r, v, d, cov, l1s, rev, upg, cuts) in s["rows"]:
        b1 = "true" if l1s else "false"
        b2 = "true" if rev else "false"
        rows_s.append(f"  ({r}, {v}, {d}, {cov}, {b1}, {b2}, {upg}, {fmt_cuts(cuts)})")
    parts.append(f"def sample{idx:02d} : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=\n  ({ps_s}, [\n" + ",\n".join(rows_s) + "\n  ])\n")

parts.append("def allSamples : List (List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat))) := [\n  " +
             ", ".join(f"sample{s['idx']:02d}" for s in samples) + "\n]\n")

# Create 5 batches of 10 samples each for clean kernel checking with generous heartbeats
for b in range(5):
    lo = b * 10 + 1
    hi = lo + 9
    group = ", ".join(f"sample{i:02d}" for i in range(lo, hi + 1))
    parts.append(f"""set_option maxHeartbeats 16000000 in
/-- 内核全量对拍第 {b+1} 批（样本 {lo} 至 {hi}，每批 150 组规则变体与 C++ 引擎零分歧）。 -/
theorem crosscheck_batch_{b+1} :
    ([{group}].all checkSample) = true := by
  decide +kernel
""")

parts.append("""/-- 全部 50 条样本共 750 组规则变体的 Lean 内核零分歧汇总定理。 -/
theorem crosscheck_all_750 :
    allSamples.all checkSample = true := by
  have h1 := crosscheck_batch_1
  have h2 := crosscheck_batch_2
  have h3 := crosscheck_batch_3
  have h4 := crosscheck_batch_4
  have h5 := crosscheck_batch_5
  simp only [allSamples, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1 h2 h3 h4 h5 ⊢
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1,
    h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2,
    h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2,
    h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2.1, h3.2.2.2.2.2.2.1,
    h3.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.1, h3.2.2.2.2.2.2.2.2.2,
    h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1,
    h4.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2.2,
    h5.1, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2.1, h5.2.2.2.2.2.2.1,
    h5.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.1, h5.2.2.2.2.2.2.2.2.2⟩

end ChanExplore.Measure2493.CrossCheck
""")

out_path.write_text("\n".join(parts))
print(f"Generated {out_path} ({len(samples)} samples, 750 entries)")
