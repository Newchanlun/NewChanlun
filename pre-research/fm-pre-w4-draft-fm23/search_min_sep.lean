import Chan.Proofs.LevelTowerBasics

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CanonicalTower.History Chan.Proofs.LevelTowerBasics

namespace SearchMinSep

def rC : BlockRule.{0} := carryNineRule CarryNineParams.default
def rN : BlockRule.{0} := noCapRule
def rS : BlockRule.{0} := sameLevelRule 0 noCapRule

def walkLayer (r : BlockRule.{0}) (k : Nat) (xs : List (Seg Nat)) : List Nat :=
  let rec go (fuel : Nat) (past : List Nat) (i : Nat) : List Nat :=
    match fuel with
    | 0 => [i]
    | fuel + 1 =>
      let ends := r.ends k xs past i
      let wins := (ends.filter fun q => r.preferred k xs past i q.1).map Prod.fst
      match wins with
      | [j] => i :: go fuel (i :: past) j
      | _ => [i]
  match go (xs.length + 1) [] 0 with
  | [_] => []
  | cuts => cuts

def canonicalCuts (r : BlockRule.{0}) (xs : List (Seg Nat)) : List (List Nat) :=
  let rec go (fuel : Nat) (k : Nat) (st : Stage Nat) : List (List Nat) :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      let lc := walkLayer r k st.items
      if lc.length < 2 then []
      else
        let raw := lc.filterMap fun idx => st.raw[idx]?
        match st.ascend .firstSegment raw with
        | none => []
        | some (_, up) => raw :: go fuel (k + 1) up
  go (xs.length + 2) 0 ⟨xs, List.range (xs.length + 1)⟩

def firstEnd (r : BlockRule.{0}) (xs : List (Seg Nat)) : Option Nat :=
  let ends := r.ends 0 xs [] 0
  let wins := (ends.filter fun q => r.preferred 0 xs [] 0 q.1).map Prod.fst
  match wins with
  | [j] => some j
  | _ => none

-- 正确结构递归生成所有长度为 len 的严格交替折线（起笔向上）
def genAltStep (maxVal : Nat) (needUp : Bool) (acc : List Nat) : Nat → List (List Nat)
  | 0 => [acc.reverse]
  | rem + 1 =>
    match acc with
    | [] => []
    | last :: _ =>
      let nexts := (List.range (maxVal + 1)).filter fun v =>
        if needUp then last < v else v < last
      nexts.flatMap fun v => genAltStep maxVal (!needUp) (v :: acc) rem

def genAltPaths (len maxVal : Nat) : List (List Nat) :=
  (List.range (maxVal + 1)).flatMap fun v => genAltStep maxVal true [v] len

def searchSep (len maxVal : Nat) : IO Unit := do
  let paths := genAltPaths len maxVal
  let mut anySep : Option (List Nat × List (List Nat) × List (List Nat) × List (List Nat)) := none
  let mut allNonemptyCuts : Option (List Nat × List (List Nat) × List (List Nat) × List (List Nat)) := none
  let mut allNonemptyEnds : Option (List Nat × Option Nat × Option Nat × Option Nat) := none
  for pts in paths do
    let xs := prices pts
    let cC := canonicalCuts rC xs
    let cN := canonicalCuts rN xs
    let cS := canonicalCuts rS xs
    if anySep.isNone && cC != cN && cC != cS && cN != cS then
      anySep := some (pts, cC, cN, cS)
    if allNonemptyCuts.isNone && !cC.isEmpty && !cN.isEmpty && !cS.isEmpty &&
        cC != cN && cC != cS && cN != cS then
      allNonemptyCuts := some (pts, cC, cN, cS)
    if allNonemptyEnds.isNone then
      let eC := firstEnd rC xs
      let eN := firstEnd rN xs
      let eS := firstEnd rS xs
      if eC.isSome && eN.isSome && eS.isSome && eC != eN && eC != eS && eN != eS then
        allNonemptyEnds := some (pts, eC, eN, eS)
    if anySep.isSome && allNonemptyCuts.isSome && allNonemptyEnds.isSome then
      break
  IO.println s!"[Zigzag] len={len} (maxVal={maxVal}, paths={paths.length}):"
  IO.println s!"  anySep         = {anySep}"
  IO.println s!"  allNonemptyCut = {allNonemptyCuts}"
  IO.println s!"  allNonemptyEnd = {allNonemptyEnds}"

#eval IO.println "=== Zigzag Exhaustive Search ==="
#eval searchSep 3 5
#eval searchSep 4 5
#eval searchSep 5 4
#eval searchSep 6 4
#eval searchSep 7 4

-- 再测试非共端（允许跳空）AltSeq：看看长度 4, 5, 6 是否有 allNonemptyCut / allNonemptyEnd！
-- 用区间 (lo, hi) 表示每段，值域在 0..maxVal，方向交替 .up / .down
def mkSegPair (d : Dir) (lo hi idx : Nat) : Seg Nat :=
  let a := min lo hi
  let b := max lo hi
  Seg.ofBounds d ⟨a, b, min_le_max⟩ ⟨idx, idx + 1, by omega⟩
    (if d == .up then a else b) (if d == .up then b else a)
    (by split <;> simp [min_le_max]) (by split <;> simp [min_le_max])

def allBars (maxVal : Nat) : List (Nat × Nat) :=
  (List.range (maxVal + 1)).flatMap fun a =>
    (List.range (maxVal + 1 - a)).map fun d => (a, a + d)

def searchGapLen (len maxVal : Nat) : IO Unit := do
  let bars := allBars maxVal
  -- 只搜前三段成核的（因为 same0 若非空必前三段成核）
  let mut anySep : Option (List (Nat × Nat) × List (List Nat) × List (List Nat) × List (List Nat)) := none
  let mut allNonemptyEnds : Option (List (Nat × Nat) × Option Nat × Option Nat × Option Nat) := none
  let mut allNonemptyCuts : Option (List (Nat × Nat) × List (List Nat) × List (List Nat) × List (List Nat)) := none
  let rec dfs (idx : Nat) (acc : List (Nat × Nat)) (xsAcc : List (Seg Nat)) : IO Unit := do
    if anySep.isSome && allNonemptyEnds.isSome && allNonemptyCuts.isSome then return
    if idx == len then
      let xs := xsAcc.reverse
      let cC := canonicalCuts rC xs
      let cN := canonicalCuts rN xs
      let cS := canonicalCuts rS xs
      if anySep.isNone && cC != cN && cC != cS && cN != cS then
        anySep := some (acc.reverse, cC, cN, cS)
      if allNonemptyCuts.isNone && !cC.isEmpty && !cN.isEmpty && !cS.isEmpty &&
          cC != cN && cC != cS && cN != cS then
        allNonemptyCuts := some (acc.reverse, cC, cN, cS)
      if allNonemptyEnds.isNone then
        let eC := firstEnd rC xs
        let eN := firstEnd rN xs
        let eS := firstEnd rS xs
        if eC.isSome && eN.isSome && eS.isSome && eC != eN && eC != eS && eN != eS then
          allNonemptyEnds := some (acc.reverse, eC, eN, eS)
    else
      let d := if idx % 2 == 0 then Dir.up else Dir.down
      for (a, b) in bars do
        -- 剪枝：若 idx == 2，跳过不成核的（因为若首三段不成核，len<=6 时 same0 为 []，但为了 anySep 我们不剪 idx==2）
        dfs (idx + 1) ((a, b) :: acc) (mkSegPair d a b idx :: xsAcc)
  dfs 0 [] []
  IO.println s!"[General AltSeq] len={len} (maxVal={maxVal}, bars={bars.length}):"
  IO.println s!"  anySep         = {anySep}"
  IO.println s!"  allNonemptyCut = {allNonemptyCuts}"
  IO.println s!"  allNonemptyEnd = {allNonemptyEnds}"

#eval IO.println "=== General AltSeq Exhaustive Search (len=4, 5) ==="
#eval searchGapLen 4 2
#eval searchGapLen 5 2

-- 也测一个手工 6 段跳空候选，看 allNonemptyCut / allNonemptyEnd 在 len=6 能否成立！
-- 想法：首 3 段核 [10,20]；若 same0=3，nocap 若非空且 ≠3，则 nocap ≥ 4；
-- carryNine 若非空且 ≠3 且 ≠nocap，必须走 earlyTimingPullback 或 coreBroken 在不同处。
-- 测一下：核 [10,20] (0,1,2)，第 3 段 [15,30] (触核且越核)，第 4 段 [25,35] (3买回试! nocap=4!)，第 5 段 [22,30] (与前枢扩展?)
-- 注意 hasExpansionAfter/earlyTimingPullback 需要第二个中枢至少 3 段！
-- 让我们验证 6 段跳空能不能构造：
--   z = [0, 3) (3段)，离开 k = 3 (1段)，第二枢需要 n = k+1 = 4 起至少 3 段：4, 5, 6 ⟹ 长度至少 7！
-- 等等！那如果 nocap 走的是跳空离开或延迟到后面，而 carryNine 走 coreBroken 在 4，nocap 走连续破坏在 5？
-- 试一下：0,1,2 核 [10,20]，3 触核 [10,20]，4 脱核 [25,35] (carryNine coreBroken=4!)，5 [22,35] (跳空 3 买！nocap cutEnd = k = 4，又撞了！)
-- 等等！如果 4 是 [25,35] (离开核)，5 是 [15,30] (回核，不算 3 买！)：那 nocap 还不闭，carryNine 闭 4，same0 闭 3！
-- 若 6 段里 nocap 也要闭块且 ≠ 3 且 ≠ 4：
--   nocap=5 需要 k=4 (连续离开) 且 back=5，但若 k=4 连续离开，z.stop 必为 5（即第 4 段触核！），于是 carryNine coreBroken 也在 5 闭块！又撞了！
-- 啊哈！！这就是数学机理！！让我们再检查 len=6 能不能让 carryNine 和 nocap 在第 2 块上不同，或者在首块上不同！

def checkOsc81 : IO Unit := do
  let oscPts (n : Nat) : List Nat := (List.range (n + 1)).map fun i => if i % 2 == 0 then 10 else 20
  let xs81 := prices (oscPts 81)
  IO.println s!"osc81 noCap cuts = {canonicalCuts rN xs81}"
  IO.println s!"osc81 carry cuts = {canonicalCuts rC xs81}"

#eval checkOsc81

end SearchMinSep
