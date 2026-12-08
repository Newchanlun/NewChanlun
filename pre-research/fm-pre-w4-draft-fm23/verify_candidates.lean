import Chan.Proofs.LevelTowerBasics

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CanonicalTower.History Chan.Proofs.LevelTowerBasics

namespace VerifyCandidates

def rC : BlockRule.{0} := carryNineRule CarryNineParams.default
def rN : BlockRule.{0} := noCapRule
def rS : BlockRule.{0} := sameLevelRule 0 noCapRule

-- 1. 第 3 项：12 段严格共端折线同时打破 bound = 9 与 bound = 10
def nocapBreak12Pts : List Nat := [10, 20, 10, 20, 10, 20, 10, 20, 10, 20, 10, 30, 25]
def nocapBreak12 : AltSeq Nat := ⟨prices nocapBreak12Pts, by decide +kernel⟩

theorem test_nocap_break12 :
    nocapBreak12.items.length = 12 ∧
    rN.ends 0 nocapBreak12.items [] 0 = [(11, 0)] ∧
    CarryBounded rN 9 0 nocapBreak12.items [] 0 = false ∧
    CarryBounded rN 10 0 nocapBreak12.items [] 0 = false ∧
    BlockLengthBounded rN 10 0 nocapBreak12.items [] 0 = false := by
  decide +kernel

-- 2. 第 5 项：三种口径最小例
-- 2a. 5 段非共端 AltSeq（每段严格非退化 lo < hi，方向交替）
def mkSegNat (d : Dir) (lo hi idx : Nat) (h : lo ≤ hi) : Seg Nat :=
  Seg.ofBounds d ⟨lo, hi, h⟩ ⟨idx, idx + 1, by omega⟩
    (if d == .up then lo else hi) (if d == .up then hi else lo)
    (by by_cases hd : (d == .up) = true <;> simp [hd, h])
    (by by_cases hd : (d == .up) = true <;> simp [hd, h])

def sep5Items : List (Seg Nat) :=
  [mkSegNat .up 10 20 0 (by decide),
   mkSegNat .down 10 20 1 (by decide),
   mkSegNat .up 10 20 2 (by decide),
   mkSegNat .down 10 20 3 (by decide),
   mkSegNat .up 25 30 4 (by decide)]

def sep5Base : AltSeq Nat := ⟨sep5Items, by decide⟩

#eval do
  IO.println s!"sep5 rC ends={rC.ends 0 sep5Base.items [] 0}, rN ends={rN.ends 0 sep5Base.items [] 0}, rS ends={rS.ends 0 sep5Base.items [] 0}"

-- 2b. 6 段严格共端 Zigzag
def sep6Base : AltSeq Nat := ⟨prices [0, 1, 0, 3, 2, 3, 0], by decide +kernel⟩
def sep6Zig : Zigzag Nat := ⟨sep6Base, by decide +kernel⟩

-- 2c. 7 段严格共端 Zigzag（三者全部非空且首块尾 7 / 4 / 3，规范塔切点 [[0,7]] / [[0,4]] / [[0,3,6]]）
def sep7Base : AltSeq Nat := ⟨prices [0, 3, 2, 3, 0, 1, 0, 1], by decide +kernel⟩
def sep7Zig : Zigzag Nat := ⟨sep7Base, by decide +kernel⟩

theorem test_sep7_ends :
    sep7Base.items.length = 7 ∧
    rC.ends 0 sep7Base.items [] 0 = [(4, 0), (7, 2)] ∧
    rC.preferred 0 sep7Base.items [] 0 7 = true ∧
    rN.ends 0 sep7Base.items [] 0 = [(4, 0)] ∧
    rS.ends 0 sep7Base.items [] 0 = [(3, 0)] := by
  decide +kernel

-- 3. 第 6 项 B：四段连续突破与跳空突破
def break4Base : AltSeq Nat := ⟨prices [10, 20, 10, 20, 35], by decide +kernel⟩
def break4Zig : Zigzag Nat := ⟨break4Base, by decide +kernel⟩
def break5Base : AltSeq Nat := ⟨prices [10, 20, 10, 20, 35, 25], by decide +kernel⟩
def break5Zig : Zigzag Nat := ⟨break5Base, by decide +kernel⟩

def gapBreak4Items : List (Seg Nat) :=
  [mkSegNat .up 10 20 0 (by decide),
   mkSegNat .down 10 20 1 (by decide),
   mkSegNat .up 10 20 2 (by decide),
   mkSegNat .down 25 35 3 (by decide)]
def gapBreak4Base : AltSeq Nat := ⟨gapBreak4Items, by decide⟩

theorem test_break4 :
    break4Base.items.length = 4 ∧
    rN.ends 0 break4Base.items [] 0 = [] ∧
    IsLocalCanonical (emptyTower rN .firstSegment break4Base) = true ∧
    IsLegacyAllStartsCanonical (emptyTower rN .firstSegment break4Base) = true ∧
    rS.ends 0 break4Base.items [] 0 = [(3, 0)] ∧
    rN.ends 0 break5Base.items [] 0 = [(4, 0)] ∧
    gapBreak4Base.items.length = 4 ∧
    rN.ends 0 gapBreak4Base.items [] 0 = [] ∧
    rC.ends 0 gapBreak4Base.items [] 0 = [(3, 0)] ∧
    IsLocalCanonical (emptyTower rN .firstSegment gapBreak4Base) = true ∧
    IsLegacyAllStartsCanonical (emptyTower rN .firstSegment gapBreak4Base) = true := by
  decide +kernel

-- 4. 第 7 项：27 段 osc27 上 sameLevelRule 1 (carryNineRule default) 从 k=1 重起（不平移 vs 平移）
def oscPts (n : Nat) : List Nat :=
  (List.range (n + 1)).map fun i => if i % 2 == 0 then 0 else 1

def osc27Base : AltSeq Nat := ⟨prices (oscPts 27), by decide +kernel⟩
def rSL1C : BlockRule.{0} := sameLevelRule 1 rC
def rSL0C : BlockRule.{0} := sameLevelRule 0 rC

#eval do
  let st0 := Stage.bottom osc27Base
  match st0.ascend .firstSegment [0, 9, 18, 27] with
  | none => IO.println "ascend failed"
  | some (_, st1) =>
    IO.println s!"osc27 st1 len={st1.items.length}"
    IO.println s!"  rSL1C ends at depth 1 = {rSL1C.ends 1 st1.items [] 0}"
    IO.println s!"  rSL1C ends at depth 0 (unshifted!) = {rSL1C.ends 0 st1.items [] 0}"
    IO.println s!"  rSL0C ends at depth 0 (shifted!)   = {rSL0C.ends 0 st1.items [] 0}"

-- 验证委托规则不匹配时（d=2, k=1，只移外层不移内层）
def rNested2 : BlockRule.{0} := sameLevelRule 2 (sameLevelRule 1 rC)
def rBadShift1 : BlockRule.{0} := sameLevelRule 1 (sameLevelRule 1 rC)
def rGoodShift1 : BlockRule.{0} := sameLevelRule 1 (sameLevelRule 0 rC)

#eval do
  let xs3 := prices [0, 1, 0, 1]
  IO.println s!"nested2 at depth 1+0=1: {rNested2.rank 1 xs3 [] 0 3}"
  IO.println s!"badShift1 at depth 0:   {rBadShift1.rank 0 xs3 [] 0 3}"
  IO.println s!"goodShift1 at depth 0:  {rGoodShift1.rank 0 xs3 [] 0 3}"

-- 验证 PUnit.{u+1} 上 LinearOrder 实例
example : LinearOrder (ULift Nat) := inferInstance
example : LinearOrder PUnit := inferInstance

end VerifyCandidates
