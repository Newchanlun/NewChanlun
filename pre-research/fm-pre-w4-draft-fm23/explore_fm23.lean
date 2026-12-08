import Chan.Proofs.LevelTowerBasics

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CanonicalTower.History Chan.Proofs.LevelTowerBasics

namespace ExploreFm23

def rC : BlockRule.{0} := carryNineRule CarryNineParams.default
def rN : BlockRule.{0} := noCapRule
def rS : BlockRule.{0} := sameLevelRule 0 noCapRule

-- 计算局部规范单层切点（带燃料）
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

-- 计算完整局部规范塔切点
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

-- 1. 第 3 项：不设上限规则违反 CarryBoundedProp 的构造族
def oscPts (n : Nat) : List Nat :=
  (List.range (n + 1)).map fun i => if i % 2 == 0 then 10 else 20

-- m 为偶数（至少 4）：前 m 段在 [10,20] 交替（止于 10），再接 [10,30]（.up）与 [30,25]（.down）
def nocapLongBreakPts (m : Nat) : List Nat :=
  oscPts m ++ [30, 25]

def checkNocapBound (bound : Nat) : String :=
  let m := 2 * (bound + 2)
  let xs := prices (nocapLongBreakPts m)
  let ends0 := rN.ends 0 xs [] 0
  let cb := CarryBounded rN bound 0 xs [] 0
  let blb := BlockLengthBounded rN bound 0 xs [] 0
  let ext0 := extRun (xs.extract 0 (m + 1)) 0
  s!"bound={bound}, m={m}, len={xs.length}, ends0={ends0}, ext0={ext0}, CarryBounded={cb}, BlockLenBounded={blb}"

#eval IO.println "=== [Item 3] noCapRule CarryBounded tests ==="
#eval for b in [0, 1, 2, 3, 5, 9, 10] do IO.println (checkNocapBound b)

-- 2. 第 4 项：永久震荡 oscPts n
#eval IO.println "=== [Item 4] Permanent oscillation oscPts n ==="
#eval for n in [0, 1, 2, 3, 4, 8, 9, 10, 18, 27, 28, 30] do
  let xs := prices (oscPts n)
  IO.println s!"n={n}: noCap={canonicalCuts rN xs} (ends={rN.ends 0 xs [] 0}) | carry={canonicalCuts rC xs} (ends={rC.ends 0 xs [] 0}) | same0={canonicalCuts rS xs}"

-- 也测一个在 [10,20] 震荡 30 段后看 carryNine 上层（27 段时是否 3 块构成 1 层）
#eval IO.println s!"n=27 carry cuts={canonicalCuts rC (prices (oscPts 27))}"
#eval IO.println s!"n=36 carry cuts={canonicalCuts rC (prices (oscPts 36))}"

-- 检查 bPos 上三个规则的表现！
#eval IO.println "=== [Check bPos] ==="
#eval do
  let xs := bPos.items
  IO.println s!"bPos len={xs.length}: carry ends={rC.ends 0 xs [] 0} cuts={canonicalCuts rC xs}"
  IO.println s!"bPos len={xs.length}: nocap ends={rN.ends 0 xs [] 0} cuts={canonicalCuts rN xs}"
  IO.println s!"bPos len={xs.length}: same0 ends={rS.ends 0 xs [] 0} cuts={canonicalCuts rS xs}"

-- 3. 第 5 项：有界穷举三实例分离最小例（严格共端交替折线）
-- 生成所有长度 len 的严格交替折线（起点方向 .up，即 p0 < p1 > p2 < p3 ...），价位在 0..maxVal
def genAltPaths (len maxVal : Nat) : List (List Nat) :=
  let rec go (rem : Nat) (needUp : Bool) (acc : List Nat) : List (List Nat) :=
    match rem with
    | 0 => [acc.reverse]
    | rem + 1 =>
      match acc with
      | [] => (List.range (maxVal + 1)).flatMap fun v => go (rem + 1) needUp [v]
      | last :: _ =>
        let nexts := (List.range (maxVal + 1)).filter fun v =>
          if needUp then last < v else v < last
        nexts.flatMap fun v => go rem (!needUp) (v :: acc)
  (List.range (maxVal + 1)).flatMap fun v => go len true [v]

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
  IO.println s!"len={len} (maxVal={maxVal}, paths={paths.length}):"
  IO.println s!"  anySep         = {anySep}"
  IO.println s!"  allNonemptyCut = {allNonemptyCuts}"
  IO.println s!"  allNonemptyEnd = {allNonemptyEnds}"

#eval IO.println "=== [Item 5] Exhaustive search for 3-instance separation ==="
#eval searchSep 3 4
#eval searchSep 4 4
#eval searchSep 5 4
#eval searchSep 6 3

-- 测试 6 段、7 段、8 段、9 段、10 段手工候选看 allNonemptyEnds 最短能多短！
def checkManual (name : String) (pts : List Nat) : IO Unit := do
  let xs := prices pts
  IO.println s!"{name} (len={xs.length}): eC={firstEnd rC xs} eN={firstEnd rN xs} eS={firstEnd rS xs} | cC={canonicalCuts rC xs} cN={canonicalCuts rN xs} cS={canonicalCuts rS xs}"

#eval IO.println "=== [Item 5] Manual candidates for all-nonempty firstEnd separation ==="
-- 尝试 6 段、7 段、8 段：让 same0=3, carryNine=4 (coreBroken at 4) 或 carryNine=5/6 (earlyTimingPullback!), nocap=5/6/7!
-- 等等！在 bPos = [0,2,0,1,0,3,2] (6段) 上：eS=3, eC=?, eN=5! 已经看到了吗？！看看上面 bPos 的输出！
-- 再试一些 6-8 段：
#eval checkManual "bPos" [0, 2, 0, 1, 0, 3, 2]
#eval checkManual "cand6a" [10, 20, 10, 20, 10, 30, 25]
#eval checkManual "cand6b" [10, 20, 10, 20, 15, 30, 25]
#eval checkManual "cand7_pullback" [10, 20, 10, 20, 30, 25, 30, 15]

-- 4. 第 6 项 B：四段突破输入
#eval IO.println "=== [Item 6B] Four-segment breakout inputs ==="
#eval checkManual "break4_cont" [10, 20, 10, 20, 35]
#eval checkManual "break4_cont_plus5" [10, 20, 10, 20, 35, 25]
-- 跳空四段（非共端）
def mkSeg (d : Dir) (lo hi : Nat) (h : lo ≤ hi) (idx : Nat) : Seg Nat :=
  Seg.ofBounds d ⟨lo, hi, h⟩ ⟨idx, idx + 1, by omega⟩
    (if d == .up then lo else hi) (if d == .up then hi else lo)
    (by split <;> simp [h]) (by split <;> simp [h])

def gap4 : List (Seg Nat) :=
  [mkSeg .up 10 20 (by omega) 0, mkSeg .down 10 20 (by omega) 1,
   mkSeg .up 10 20 (by omega) 2, mkSeg .down 0 5 (by omega) 3]

def gap5 : List (Seg Nat) :=
  gap4 ++ [mkSeg .up 0 4 (by omega) 4]

#eval do
  IO.println s!"gap4: rC ends={rC.ends 0 gap4 [] 0}, rN ends={rN.ends 0 gap4 [] 0}, rS ends={rS.ends 0 gap4 [] 0}"
  IO.println s!"gap5: rC ends={rC.ends 0 gap5 [] 0}, rN ends={rN.ends 0 gap5 [] 0}, rS ends={rS.ends 0 gap5 [] 0}"

-- 5. 第 7 项：塔的移位（sameLevelRule 1 (sameLevelRule 0 noCapRule) 在 9 段上）
#eval IO.println "=== [Item 7] Tower shift on sameLevelRule ==="
#eval do
  let rSL1 := sameLevelRule 1 (sameLevelRule 0 noCapRule)
  let xs9 := prices (oscPts 9)
  IO.println s!"osc9 under sameLevelRule 1 (sameLevelRule 0 noCapRule): cuts={canonicalCuts rSL1 xs9}"
  let rSL1C := sameLevelRule 1 rC
  let xs27 := prices (oscPts 27)
  IO.println s!"osc27 under sameLevelRule 1 carryNine: cuts={canonicalCuts rSL1C xs27}"

end ExploreFm23
