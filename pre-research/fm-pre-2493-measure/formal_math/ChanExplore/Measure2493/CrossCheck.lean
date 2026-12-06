import ChanExplore.Measure2493.BaseDefs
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


def sample01 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([2, 0, 5, 1, 4, 0, 5, 0, 2], [
  (0, 0, 0, 0, false, false, 0, []),
  (0, 1, 0, 0, false, false, 0, []),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 0, 0, false, false, 0, []),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 1, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 2, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample02 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([3, 2, 5, 0, 2, 1, 2, 0, 5, 1], [
  (0, 0, 1, 9, false, false, 1, [[0, 9]]),
  (0, 1, 1, 9, false, false, 1, [[0, 9]]),
  (0, 2, 1, 9, false, false, 1, [[0, 9]]),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 0, 0, false, false, 0, []),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 1, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 2, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample03 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([2, 3, 1, 2, 1, 2, 1, 5, 4, 5, 1], [
  (0, 0, 1, 10, false, true, 0, [[0, 10]]),
  (0, 1, 1, 7, false, false, 0, [[0, 7]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 7, false, false, 0, [[0, 7]]),
  (1, 1, 1, 7, false, false, 0, [[0, 7]]),
  (1, 2, 1, 7, false, false, 0, [[0, 7]]),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 1, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 2, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample04 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([3, 5, 2, 3, 2, 5, 0, 5, 0, 5, 3, 4], [
  (0, 0, 1, 9, false, false, 1, [[0, 9]]),
  (0, 1, 1, 9, false, false, 1, [[0, 9]]),
  (0, 2, 1, 9, false, false, 1, [[0, 9]]),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 0, 0, false, false, 0, []),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 1, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 2, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample05 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([1, 3, 0, 2, 0, 2, 0, 3, 1, 3, 0, 1, 0], [
  (0, 0, 1, 9, false, false, 1, [[0, 9]]),
  (0, 1, 1, 9, false, false, 1, [[0, 9]]),
  (0, 2, 1, 9, false, false, 1, [[0, 9]]),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 0, 0, false, false, 0, []),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 1, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 2, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample06 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([1, 5, 0, 4, 0, 5, 2, 4, 3, 4, 1, 4, 2, 3], [
  (0, 0, 1, 9, false, false, 1, [[0, 9]]),
  (0, 1, 1, 9, false, false, 1, [[0, 9]]),
  (0, 2, 1, 9, false, false, 1, [[0, 9]]),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 0, 0, false, false, 0, []),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 1, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 2, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample07 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([2, 4, 3, 4, 1, 4, 1, 5, 2, 3, 2, 5, 1, 3, 1], [
  (0, 0, 1, 9, false, false, 1, [[0, 9]]),
  (0, 1, 1, 9, false, false, 1, [[0, 9]]),
  (0, 2, 1, 9, false, false, 1, [[0, 9]]),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 0, 0, false, false, 0, []),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 1, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 2, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 3, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 4, 1, 6, false, false, 0, [[0, 3, 6]])
  ])

def sample08 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([5, 0, 5, 1, 3, 2, 4, 2, 5, 2, 3, 0, 4, 1, 3, 2], [
  (0, 0, 1, 9, false, false, 1, [[0, 9]]),
  (0, 1, 1, 9, false, false, 1, [[0, 9]]),
  (0, 2, 1, 9, false, false, 1, [[0, 9]]),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 0, 0, false, false, 0, []),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 1, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 2, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample09 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([2, 4, 2, 3, 1, 4, 0, 5, 1, 4, 0, 1, 0, 3, 2, 5, 2], [
  (0, 0, 1, 16, false, false, 1, [[0, 9, 16]]),
  (0, 1, 1, 16, false, false, 1, [[0, 9, 16]]),
  (0, 2, 1, 16, false, false, 1, [[0, 9, 16]]),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 10, false, true, 0, [[0, 10]]),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 1, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 2, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample10 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([2, 5, 1, 5, 0, 1, 0, 5, 0, 1, 0, 3, 2, 5, 1, 2, 1, 4], [
  (0, 0, 1, 14, false, false, 0, [[0, 7, 14]]),
  (0, 1, 1, 14, false, false, 0, [[0, 7, 14]]),
  (0, 2, 1, 14, false, false, 0, [[0, 7, 14]]),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 11, false, true, 0, [[0, 4, 11]]),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 1, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 2, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample11 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([1, 0, 5, 1, 5, 1, 2, 0, 3, 2, 4, 1, 2, 1, 3, 2, 5, 3, 5], [
  (0, 0, 1, 17, false, true, 1, [[0, 8, 17]]),
  (0, 1, 0, 0, false, false, 0, []),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 8, false, true, 0, [[0, 8]]),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 18, true, false, 0, [[0, 3, 6, 9, 12, 15, 18]]),
  (2, 1, 1, 18, true, false, 0, [[0, 3, 6, 9, 12, 15, 18]]),
  (2, 2, 1, 18, true, false, 0, [[0, 3, 6, 9, 12, 15, 18]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample12 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([3, 2, 3, 0, 2, 0, 1, 0, 5], [
  (0, 0, 1, 8, false, true, 0, [[0, 8]]),
  (0, 1, 1, 5, false, false, 0, [[0, 5]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 1, 5, false, false, 0, [[0, 5]]),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 5, false, false, 0, [[0, 5]]),
  (1, 1, 1, 5, false, false, 0, [[0, 5]]),
  (1, 2, 1, 5, false, false, 0, [[0, 5]]),
  (1, 3, 1, 5, false, false, 0, [[0, 5]]),
  (1, 4, 1, 5, false, false, 0, [[0, 5]]),
  (2, 0, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 1, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 2, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 3, 1, 3, false, false, 0, [[0, 3]]),
  (2, 4, 1, 3, false, false, 0, [[0, 3]])
  ])

def sample13 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([5, 0, 1, 0, 1, 0, 3, 2, 3, 2], [
  (0, 0, 1, 9, false, false, 0, [[0, 9]]),
  (0, 1, 1, 9, false, false, 0, [[0, 9]]),
  (0, 2, 1, 9, false, false, 0, [[0, 9]]),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 6, false, false, 0, [[0, 6]]),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 1, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 2, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 3, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 4, 1, 9, true, false, 0, [[0, 3, 6, 9]])
  ])

def sample14 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([2, 1, 3, 0, 4, 2, 5, 4, 5, 2, 5], [
  (0, 0, 1, 9, false, false, 0, [[0, 9]]),
  (0, 1, 1, 9, false, false, 0, [[0, 9]]),
  (0, 2, 1, 9, false, false, 0, [[0, 9]]),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 6, false, true, 0, [[0, 6]]),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 1, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 2, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample15 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([0, 4, 1, 3, 1, 2, 1, 2, 0, 3, 2, 4], [
  (0, 0, 1, 9, false, false, 1, [[0, 9]]),
  (0, 1, 1, 9, false, false, 1, [[0, 9]]),
  (0, 2, 1, 9, false, false, 1, [[0, 9]]),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 0, 0, false, false, 0, []),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 1, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 2, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample16 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([3, 1, 3, 0, 2, 0, 2, 1, 2, 1, 5, 3, 5], [
  (0, 0, 1, 9, false, false, 1, [[0, 9]]),
  (0, 1, 1, 9, false, false, 1, [[0, 9]]),
  (0, 2, 1, 9, false, false, 1, [[0, 9]]),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 0, 0, false, false, 0, []),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 1, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 2, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 3, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 4, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]])
  ])

def sample17 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([4, 5, 1, 4, 3, 5, 3, 5, 3, 5, 4, 5, 1, 2], [
  (0, 0, 1, 12, false, false, 1, [[0, 9, 12]]),
  (0, 1, 1, 12, false, false, 1, [[0, 9, 12]]),
  (0, 2, 1, 12, false, false, 1, [[0, 9, 12]]),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 12, false, true, 0, [[0, 12]]),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 1, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 2, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample18 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([5, 2, 5, 3, 4, 1, 3, 0, 2, 0, 4, 1, 4, 2, 3, 1, 2, 1, 4], [
  (0, 0, 1, 10, false, false, 0, [[0, 10]]),
  (0, 1, 1, 11, false, false, 0, [[0, 11]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 1, 7, false, false, 0, [[0, 7]]),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 7, false, false, 0, [[0, 7]]),
  (1, 1, 1, 7, false, false, 0, [[0, 7]]),
  (1, 2, 1, 7, false, false, 0, [[0, 7]]),
  (1, 3, 1, 7, false, false, 0, [[0, 7]]),
  (1, 4, 1, 7, false, false, 0, [[0, 7]]),
  (2, 0, 1, 18, true, false, 0, [[0, 3, 6, 9, 12, 15, 18]]),
  (2, 1, 1, 18, true, false, 0, [[0, 3, 6, 9, 12, 15, 18]]),
  (2, 2, 1, 18, true, false, 0, [[0, 3, 6, 9, 12, 15, 18]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample19 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([5, 0, 5, 4, 5, 0, 1, 0, 3, 2, 4, 1, 3], [
  (0, 0, 1, 8, false, false, 0, [[0, 8]]),
  (0, 1, 1, 8, false, false, 0, [[0, 5, 8]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 1, 8, false, false, 0, [[0, 5, 8]]),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 5, false, false, 0, [[0, 5]]),
  (1, 1, 1, 5, false, false, 0, [[0, 5]]),
  (1, 2, 1, 5, false, false, 0, [[0, 5]]),
  (1, 3, 1, 5, false, false, 0, [[0, 5]]),
  (1, 4, 1, 5, false, false, 0, [[0, 5]]),
  (2, 0, 1, 3, false, false, 0, [[0, 3]]),
  (2, 1, 1, 3, false, false, 0, [[0, 3]]),
  (2, 2, 1, 3, false, false, 0, [[0, 3]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample20 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([0, 4, 3, 5, 0, 2, 0, 2, 1, 5, 2, 5, 3, 5], [
  (0, 0, 1, 11, false, true, 0, [[0, 7, 11]]),
  (0, 1, 1, 7, false, false, 0, [[0, 7]]),
  (0, 2, 1, 7, false, false, 0, [[0, 7]]),
  (0, 3, 1, 9, false, false, 0, [[0, 9]]),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 11, false, false, 0, [[0, 4, 11]]),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 1, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 2, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 3, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 4, 1, 9, true, false, 0, [[0, 3, 6, 9]])
  ])

def sample21 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([3, 2, 5, 0, 4, 1, 2, 1, 2, 1, 5, 2, 5, 0, 1, 0], [
  (0, 0, 1, 13, false, true, 1, [[0, 9, 13]]),
  (0, 1, 1, 9, false, false, 1, [[0, 9]]),
  (0, 2, 1, 9, false, false, 1, [[0, 9]]),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 13, false, false, 0, [[0, 13]]),
  (1, 1, 1, 13, false, false, 0, [[0, 13]]),
  (1, 2, 1, 13, false, false, 0, [[0, 13]]),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 1, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 2, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample22 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([4, 5, 1, 2, 0, 1, 0, 3, 1, 5, 0, 3, 0, 5, 3, 5, 2], [
  (0, 0, 1, 10, false, true, 1, [[0, 10]]),
  (0, 1, 0, 0, false, false, 0, []),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 13, false, false, 0, [[0, 13]]),
  (1, 1, 1, 13, false, false, 0, [[0, 13]]),
  (1, 2, 1, 13, false, false, 0, [[0, 13]]),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 0, 0, false, false, 0, []),
  (2, 1, 0, 0, false, false, 0, []),
  (2, 2, 0, 0, false, false, 0, []),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample23 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([1, 3, 0, 5, 1, 3, 2, 5, 3, 4, 0, 2, 1, 4, 1, 5, 4, 5], [
  (0, 0, 1, 15, false, true, 1, [[0, 9, 15]]),
  (0, 1, 1, 9, false, false, 1, [[0, 9]]),
  (0, 2, 1, 9, false, false, 1, [[0, 9]]),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 15, false, false, 0, [[0, 15]]),
  (1, 1, 1, 15, false, false, 0, [[0, 15]]),
  (1, 2, 1, 15, false, false, 0, [[0, 15]]),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 1, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 2, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample24 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([1, 0, 4, 0, 5, 3, 5, 4, 5], [
  (0, 0, 1, 7, false, true, 0, [[0, 7]]),
  (0, 1, 0, 0, false, false, 0, []),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 4, false, true, 0, [[0, 4]]),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 1, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 2, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample25 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([1, 0, 2, 0, 1, 0, 1, 0, 4, 3, 5, 3], [
  (0, 0, 1, 8, false, true, 0, [[0, 8]]),
  (0, 1, 0, 0, false, false, 0, []),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 8, false, true, 0, [[0, 8]]),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 1, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 2, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample26 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([4, 3, 5, 2, 4, 0, 2, 1, 5, 3, 5, 4, 5], [
  (0, 0, 1, 8, false, true, 0, [[0, 8]]),
  (0, 1, 1, 8, false, false, 0, [[0, 5, 8]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 5, false, false, 0, [[0, 5]]),
  (1, 1, 1, 5, false, false, 0, [[0, 5]]),
  (1, 2, 1, 5, false, false, 0, [[0, 5]]),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 1, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 2, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample27 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([1, 2, 1, 5, 3, 5, 0, 3, 0, 2, 1, 3, 0, 4], [
  (0, 0, 1, 11, false, false, 0, [[0, 3, 11]]),
  (0, 1, 1, 12, false, false, 0, [[0, 3, 12]]),
  (0, 2, 1, 3, false, false, 0, [[0, 3]]),
  (0, 3, 1, 12, false, false, 0, [[0, 3, 12]]),
  (0, 4, 1, 3, false, false, 0, [[0, 3]]),
  (1, 0, 0, 0, false, false, 0, []),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 1, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 2, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 3, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 4, 1, 6, false, false, 0, [[0, 3, 6]])
  ])

def sample28 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([3, 0, 5, 3, 4, 3, 4, 1, 2, 1, 5, 4, 5, 1, 4, 2, 5, 0, 3], [
  (0, 0, 1, 17, false, true, 0, [[0, 10, 17]]),
  (0, 1, 1, 17, true, false, 0, [[0, 7, 10, 17]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 7, false, false, 0, [[0, 7]]),
  (1, 1, 1, 7, false, false, 0, [[0, 7]]),
  (1, 2, 1, 7, false, false, 0, [[0, 7]]),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 18, true, false, 0, [[0, 3, 6, 9, 12, 15, 18]]),
  (2, 1, 1, 18, true, false, 0, [[0, 3, 6, 9, 12, 15, 18]]),
  (2, 2, 1, 18, true, false, 0, [[0, 3, 6, 9, 12, 15, 18]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample29 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([1, 0, 2, 0, 3, 0, 5, 3], [
  (0, 0, 1, 6, false, true, 0, [[0, 6]]),
  (0, 1, 0, 0, false, false, 0, []),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 6, false, true, 0, [[0, 6]]),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 1, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 2, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample30 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([1, 0, 5, 3, 5, 1, 2, 0, 2, 0, 5], [
  (0, 0, 1, 8, false, true, 0, [[0, 8]]),
  (0, 1, 1, 9, false, false, 0, [[0, 9]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 5, false, false, 0, [[0, 5]]),
  (1, 1, 1, 5, false, false, 0, [[0, 5]]),
  (1, 2, 1, 5, false, false, 0, [[0, 5]]),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 0, 0, false, false, 0, []),
  (2, 1, 0, 0, false, false, 0, []),
  (2, 2, 0, 0, false, false, 0, []),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample31 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([2, 5, 1, 2, 1, 5, 4, 5, 2, 4, 0, 5, 0, 3, 0], [
  (0, 0, 1, 8, false, false, 0, [[0, 8]]),
  (0, 1, 1, 9, false, false, 0, [[0, 9]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 12, false, false, 0, [[0, 5, 12]]),
  (1, 1, 1, 12, false, false, 0, [[0, 5, 12]]),
  (1, 2, 1, 12, false, false, 0, [[0, 5, 12]]),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 3, false, false, 0, [[0, 3]]),
  (2, 1, 1, 3, false, false, 0, [[0, 3]]),
  (2, 2, 1, 3, false, false, 0, [[0, 3]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample32 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([2, 4, 0, 1, 0, 3, 1, 3, 2, 5, 1, 4, 3, 5, 2, 3, 2], [
  (0, 0, 1, 10, false, true, 0, [[0, 10]]),
  (0, 1, 1, 11, false, false, 0, [[0, 11]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 7, false, false, 0, [[0, 7]]),
  (1, 1, 1, 7, false, false, 0, [[0, 7]]),
  (1, 2, 1, 7, false, false, 0, [[0, 7]]),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 0, 0, false, false, 0, []),
  (2, 1, 0, 0, false, false, 0, []),
  (2, 2, 0, 0, false, false, 0, []),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample33 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([4, 5, 4, 5, 2, 4, 3, 5, 1, 2, 0, 3, 1, 3, 0, 5, 3, 5], [
  (0, 0, 1, 11, false, true, 0, [[0, 11]]),
  (0, 1, 1, 15, false, false, 0, [[0, 15]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 15, false, true, 0, [[0, 8, 15]]),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 1, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 2, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 3, 1, 3, false, false, 0, [[0, 3]]),
  (2, 4, 1, 3, false, false, 0, [[0, 3]])
  ])

def sample34 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([2, 0, 4, 0, 3, 2, 4, 1, 4, 3, 5, 3, 5, 0, 4, 0, 1, 0, 1], [
  (0, 0, 1, 18, false, true, 0, [[0, 8, 18]]),
  (0, 1, 0, 0, false, false, 0, []),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 15, false, true, 0, [[0, 8, 15]]),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 18, true, false, 0, [[0, 3, 6, 9, 12, 15, 18]]),
  (2, 1, 1, 18, true, false, 0, [[0, 3, 6, 9, 12, 15, 18]]),
  (2, 2, 1, 18, true, false, 0, [[0, 3, 6, 9, 12, 15, 18]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample35 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([4, 5, 3, 5, 0, 5, 4, 5, 1, 2, 0, 1, 0, 1, 0], [
  (0, 0, 1, 11, false, true, 0, [[0, 11]]),
  (0, 1, 0, 0, false, false, 0, []),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 8, false, true, 0, [[0, 8]]),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 1, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 2, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample36 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([3, 2, 5, 4, 5, 3, 5, 4, 5, 0, 5, 3, 5, 2, 3, 2], [
  (0, 0, 1, 10, false, true, 1, [[0, 10]]),
  (0, 1, 0, 0, false, false, 0, []),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 13, false, false, 0, [[0, 13]]),
  (1, 1, 1, 13, false, false, 0, [[0, 13]]),
  (1, 2, 1, 13, false, false, 0, [[0, 13]]),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 0, 0, false, false, 0, []),
  (2, 1, 0, 0, false, false, 0, []),
  (2, 2, 0, 0, false, false, 0, []),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample37 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([3, 4, 0, 2, 0, 4, 3, 5, 2, 3, 1, 3, 2, 5, 4, 5, 4, 5], [
  (0, 0, 1, 16, false, true, 0, [[0, 8, 16]]),
  (0, 1, 1, 9, false, false, 0, [[0, 9]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 5, false, false, 0, [[0, 5]]),
  (1, 1, 1, 5, false, false, 0, [[0, 5]]),
  (1, 2, 1, 5, false, false, 0, [[0, 5]]),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 0, 0, false, false, 0, []),
  (2, 1, 0, 0, false, false, 0, []),
  (2, 2, 0, 0, false, false, 0, []),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample38 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([2, 0, 5, 1, 2, 0, 5, 3, 5], [
  (0, 0, 1, 6, false, true, 0, [[0, 6]]),
  (0, 1, 0, 0, false, false, 0, []),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 6, false, true, 0, [[0, 6]]),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 1, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 2, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample39 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([5, 2, 3, 2, 5, 4, 5, 4, 5, 0, 2, 1], [
  (0, 0, 1, 7, false, false, 0, [[0, 7]]),
  (0, 1, 1, 7, false, false, 0, [[0, 7]]),
  (0, 2, 1, 7, false, false, 0, [[0, 7]]),
  (0, 3, 1, 9, false, false, 0, [[0, 9]]),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 9, false, false, 0, [[0, 4, 9]]),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 1, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 2, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 3, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 4, 1, 9, true, false, 0, [[0, 3, 6, 9]])
  ])

def sample40 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([2, 0, 5, 3, 5, 4, 5, 2, 3, 0, 2, 0, 4, 3, 4], [
  (0, 0, 1, 12, false, true, 0, [[0, 12]]),
  (0, 1, 1, 12, false, false, 0, [[0, 9, 12]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 0, 0, false, false, 0, []),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 9, false, false, 0, [[0, 9]]),
  (1, 1, 1, 9, false, false, 0, [[0, 9]]),
  (1, 2, 1, 9, false, false, 0, [[0, 9]]),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 0, 0, false, false, 0, []),
  (2, 1, 0, 0, false, false, 0, []),
  (2, 2, 0, 0, false, false, 0, []),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample41 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([5, 4, 5, 4, 5, 1, 2, 1, 5, 1, 3, 2, 5, 0, 2, 0], [
  (0, 0, 1, 8, false, false, 0, [[0, 8]]),
  (0, 1, 1, 9, false, false, 0, [[0, 9]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 1, 9, false, false, 0, [[0, 9]]),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 5, false, false, 0, [[0, 5]]),
  (1, 1, 1, 5, false, false, 0, [[0, 5]]),
  (1, 2, 1, 5, false, false, 0, [[0, 5]]),
  (1, 3, 1, 5, false, false, 0, [[0, 5]]),
  (1, 4, 1, 5, false, false, 0, [[0, 5]]),
  (2, 0, 1, 3, false, false, 0, [[0, 3]]),
  (2, 1, 1, 3, false, false, 0, [[0, 3]]),
  (2, 2, 1, 3, false, false, 0, [[0, 3]]),
  (2, 3, 1, 3, false, false, 0, [[0, 3]]),
  (2, 4, 1, 3, false, false, 0, [[0, 3]])
  ])

def sample42 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([1, 3, 2, 5, 4, 5, 2, 4, 1, 3, 1, 3, 0, 4, 2], [
  (0, 0, 1, 11, false, false, 0, [[0, 3, 11]]),
  (0, 1, 1, 12, false, false, 0, [[0, 3, 12]]),
  (0, 2, 1, 3, false, false, 0, [[0, 3]]),
  (0, 3, 1, 12, false, false, 0, [[0, 3, 12]]),
  (0, 4, 1, 3, false, false, 0, [[0, 3]]),
  (1, 0, 0, 0, false, false, 0, []),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 1, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 2, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 3, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 4, 1, 6, false, false, 0, [[0, 3, 6]])
  ])

def sample43 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([0, 1, 0, 4, 1, 4, 2, 3, 2, 5, 2, 3, 0], [
  (0, 0, 1, 8, false, false, 0, [[0, 8]]),
  (0, 1, 1, 9, false, false, 0, [[0, 9]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 1, 9, false, false, 0, [[0, 9]]),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 5, false, false, 0, [[0, 5]]),
  (1, 1, 1, 5, false, false, 0, [[0, 5]]),
  (1, 2, 1, 5, false, false, 0, [[0, 5]]),
  (1, 3, 1, 5, false, false, 0, [[0, 5]]),
  (1, 4, 1, 5, false, false, 0, [[0, 5]]),
  (2, 0, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 1, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 2, 1, 12, true, false, 0, [[0, 3, 6, 9, 12]]),
  (2, 3, 1, 3, false, false, 0, [[0, 3]]),
  (2, 4, 1, 3, false, false, 0, [[0, 3]])
  ])

def sample44 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([0, 2, 0, 4, 0, 5, 4, 5, 0, 3, 2, 4], [
  (0, 0, 1, 8, false, false, 0, [[0, 8]]),
  (0, 1, 1, 8, false, false, 0, [[0, 5, 8]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 1, 8, false, false, 0, [[0, 5, 8]]),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 5, false, false, 0, [[0, 5]]),
  (1, 1, 1, 5, false, false, 0, [[0, 5]]),
  (1, 2, 1, 5, false, false, 0, [[0, 5]]),
  (1, 3, 1, 5, false, false, 0, [[0, 5]]),
  (1, 4, 1, 5, false, false, 0, [[0, 5]]),
  (2, 0, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 1, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 2, 1, 6, false, false, 0, [[0, 3, 6]]),
  (2, 3, 1, 3, false, false, 0, [[0, 3]]),
  (2, 4, 1, 3, false, false, 0, [[0, 3]])
  ])

def sample45 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([5, 0, 1, 0, 4, 2, 4, 3, 4, 3, 4, 0, 1, 0], [
  (0, 0, 1, 11, false, true, 0, [[0, 7, 11]]),
  (0, 1, 1, 7, false, false, 0, [[0, 7]]),
  (0, 2, 1, 7, false, false, 0, [[0, 7]]),
  (0, 3, 1, 11, false, false, 0, [[0, 11]]),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 11, false, false, 0, [[0, 4, 11]]),
  (1, 1, 0, 0, false, false, 0, []),
  (1, 2, 0, 0, false, false, 0, []),
  (1, 3, 0, 0, false, false, 0, []),
  (1, 4, 0, 0, false, false, 0, []),
  (2, 0, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 1, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 2, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 3, 1, 9, true, false, 0, [[0, 3, 6, 9]]),
  (2, 4, 1, 9, true, false, 0, [[0, 3, 6, 9]])
  ])

def sample46 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([5, 1, 4, 2, 3, 0, 1, 0, 1, 0, 1, 0, 4], [
  (0, 0, 1, 8, false, false, 0, [[0, 8]]),
  (0, 1, 1, 9, false, false, 0, [[0, 9]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 1, 9, false, false, 0, [[0, 9]]),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 5, false, false, 0, [[0, 5]]),
  (1, 1, 1, 5, false, false, 0, [[0, 5]]),
  (1, 2, 1, 5, false, false, 0, [[0, 5]]),
  (1, 3, 1, 5, false, false, 0, [[0, 5]]),
  (1, 4, 1, 5, false, false, 0, [[0, 5]]),
  (2, 0, 1, 3, false, false, 0, [[0, 3]]),
  (2, 1, 1, 3, false, false, 0, [[0, 3]]),
  (2, 2, 1, 3, false, false, 0, [[0, 3]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def sample47 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([5, 4, 5, 1, 4, 2, 5, 1, 3, 0, 2, 1, 2, 0, 1, 0, 4], [
  (0, 0, 1, 10, false, false, 0, [[0, 10]]),
  (0, 1, 1, 11, false, false, 0, [[0, 11]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 1, 7, false, false, 0, [[0, 7]]),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 7, false, false, 0, [[0, 7]]),
  (1, 1, 1, 7, false, false, 0, [[0, 7]]),
  (1, 2, 1, 7, false, false, 0, [[0, 7]]),
  (1, 3, 1, 7, false, false, 0, [[0, 7]]),
  (1, 4, 1, 7, false, false, 0, [[0, 7]]),
  (2, 0, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 1, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 2, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 3, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 4, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]])
  ])

def sample48 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([0, 1, 0, 2, 1, 3, 0, 3, 2, 5, 0, 2, 0, 3, 0, 5, 1], [
  (0, 0, 1, 10, false, false, 0, [[0, 10]]),
  (0, 1, 1, 11, false, false, 0, [[0, 11]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 1, 7, false, false, 0, [[0, 7]]),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 7, false, false, 0, [[0, 7]]),
  (1, 1, 1, 7, false, false, 0, [[0, 7]]),
  (1, 2, 1, 7, false, false, 0, [[0, 7]]),
  (1, 3, 1, 7, false, false, 0, [[0, 7]]),
  (1, 4, 1, 7, false, false, 0, [[0, 7]]),
  (2, 0, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 1, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 2, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 3, 1, 3, false, false, 0, [[0, 3]]),
  (2, 4, 1, 3, false, false, 0, [[0, 3]])
  ])

def sample49 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([5, 4, 5, 4, 5, 1, 2, 0, 5, 1, 3, 2, 5], [
  (0, 0, 1, 8, false, false, 0, [[0, 8]]),
  (0, 1, 1, 9, false, false, 0, [[0, 9]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 1, 5, false, false, 0, [[0, 5]]),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 5, false, false, 0, [[0, 5]]),
  (1, 1, 1, 5, false, false, 0, [[0, 5]]),
  (1, 2, 1, 5, false, false, 0, [[0, 5]]),
  (1, 3, 1, 5, false, false, 0, [[0, 5]]),
  (1, 4, 1, 5, false, false, 0, [[0, 5]]),
  (2, 0, 1, 3, false, false, 0, [[0, 3]]),
  (2, 1, 1, 3, false, false, 0, [[0, 3]]),
  (2, 2, 1, 3, false, false, 0, [[0, 3]]),
  (2, 3, 1, 3, false, false, 0, [[0, 3]]),
  (2, 4, 1, 3, false, false, 0, [[0, 3]])
  ])

def sample50 : List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat)) :=
  ([5, 0, 5, 2, 3, 2, 3, 0, 1, 0, 1, 0, 4, 2, 5, 2], [
  (0, 0, 1, 10, false, false, 0, [[0, 10]]),
  (0, 1, 1, 11, false, false, 0, [[0, 11]]),
  (0, 2, 0, 0, false, false, 0, []),
  (0, 3, 1, 11, false, false, 0, [[0, 11]]),
  (0, 4, 0, 0, false, false, 0, []),
  (1, 0, 1, 12, false, false, 0, [[0, 7, 12]]),
  (1, 1, 1, 12, false, false, 0, [[0, 7, 12]]),
  (1, 2, 1, 12, false, false, 0, [[0, 7, 12]]),
  (1, 3, 1, 12, false, false, 0, [[0, 7, 12]]),
  (1, 4, 1, 12, false, false, 0, [[0, 7, 12]]),
  (2, 0, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 1, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 2, 1, 15, true, false, 0, [[0, 3, 6, 9, 12, 15]]),
  (2, 3, 0, 0, false, false, 0, []),
  (2, 4, 0, 0, false, false, 0, [])
  ])

def allSamples : List (List Nat × List (Nat × Nat × Nat × Nat × Bool × Bool × Nat × List (List Nat))) := [
  sample01, sample02, sample03, sample04, sample05, sample06, sample07, sample08, sample09, sample10, sample11, sample12, sample13, sample14, sample15, sample16, sample17, sample18, sample19, sample20, sample21, sample22, sample23, sample24, sample25, sample26, sample27, sample28, sample29, sample30, sample31, sample32, sample33, sample34, sample35, sample36, sample37, sample38, sample39, sample40, sample41, sample42, sample43, sample44, sample45, sample46, sample47, sample48, sample49, sample50
]

set_option maxHeartbeats 16000000 in
/-- 内核全量对拍第 1 批（样本 1 至 10，每批 150 组规则变体与 C++ 引擎零分歧）。 -/
theorem crosscheck_batch_1 :
    ([sample01, sample02, sample03, sample04, sample05, sample06, sample07, sample08, sample09, sample10].all checkSample) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
/-- 内核全量对拍第 2 批（样本 11 至 20，每批 150 组规则变体与 C++ 引擎零分歧）。 -/
theorem crosscheck_batch_2 :
    ([sample11, sample12, sample13, sample14, sample15, sample16, sample17, sample18, sample19, sample20].all checkSample) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
/-- 内核全量对拍第 3 批（样本 21 至 30，每批 150 组规则变体与 C++ 引擎零分歧）。 -/
theorem crosscheck_batch_3 :
    ([sample21, sample22, sample23, sample24, sample25, sample26, sample27, sample28, sample29, sample30].all checkSample) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
/-- 内核全量对拍第 4 批（样本 31 至 40，每批 150 组规则变体与 C++ 引擎零分歧）。 -/
theorem crosscheck_batch_4 :
    ([sample31, sample32, sample33, sample34, sample35, sample36, sample37, sample38, sample39, sample40].all checkSample) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
/-- 内核全量对拍第 5 批（样本 41 至 50，每批 150 组规则变体与 C++ 引擎零分歧）。 -/
theorem crosscheck_batch_5 :
    ([sample41, sample42, sample43, sample44, sample45, sample46, sample47, sample48, sample49, sample50].all checkSample) = true := by
  decide +kernel

/-- 全部 50 条样本共 750 组规则变体的 Lean 内核零分歧汇总定理。 -/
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
