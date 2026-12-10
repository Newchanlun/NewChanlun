module

public import ChanLab.Proved.TrendType.Defs
public import Chan.Proofs.BaseInstanceBasics

/-!
# 走势类型作为上一层段的研究库定义（#2634 走势类型层）

区间取组内全部原子块的凸包，方向取首段入口到末段出口的净价格方向；平端时仅为了保留
`Seg` 而暂记为向下，`HasStrictPriceDir` 会把这个平端明确判为失败。现行对照仍用
`CoarseDirPolicy.firstSegment`。吸收判定只看上一层规范行实际产出的完成块，不用三段窗口代替完成块。
-/

namespace ChanLab.TrendType

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open ChanLab.Tower

universe u

@[expose] public section

/-- 按整块凸包粗化，并把 `dir` 改为首尾净价方向；平端暂记向下，由严格价格方向谓词拒绝。 -/
def netCoarsen {P : Type u} [LinearOrder P] (xs : List (Seg P)) (a b : Nat) : Option (Seg P) :=
  (BlockRule.coarsen xs a b .firstSegment).map fun s =>
    let d := if s.entry < s.exit then Dir.up else Dir.down
    { s with dir := d }

/-- 原子块组的起止边界。 -/
def trendGroupBounds {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (gs : List (List (AtomicBlock xs))) : List (Nat × Nat) :=
  gs.filterMap fun g =>
    match g.head?, g.getLast? with
    | some a, some b => some (a.first, b.stop)
    | _, _ => none

/-- 以走势类型组为上一层段：区间是整组凸包，方向是首尾净价方向。 -/
def trendTypeUpperSegs {P : Type u} [LinearOrder P] (xs : List (Seg P))
    (gs : List (List (AtomicBlock xs))) : List (Seg P) :=
  (trendGroupBounds gs).filterMap fun (a, b) => netCoarsen xs a b

/-- 现行对照：每个原子块仍按首段方向粗化。见证中的原子块就是原始规范块。 -/
def atomicUpperSegs {P : Type u} [LinearOrder P] (xs : List (Seg P))
    (abs : List (AtomicBlock xs)) : List (Seg P) :=
  abs.filterMap fun a => BlockRule.coarsen xs a.first a.stop .firstSegment

/-- 由不含起点 0 的切点行恢复右开块区间。 -/
def boundsOfCuts : List Nat → List (Nat × Nat)
  | [] => []
  | c :: cs => go 0 c cs
where
  go (a b : Nat) : List Nat → List (Nat × Nat)
    | [] => [(a, b)]
    | c :: cs => (a, b) :: go b c cs

/-- 第 `idx` 与 `idx + 1` 个上层段是否落在同一个默认九段规则完成块内。 -/
def absorbedAt (upper : List (Seg Nat)) (idx : Nat) : Bool :=
  let cuts := walkRow (carryNineRule CarryNineParams.default) 0 upper [] 0
  (boundsOfCuts cuts).any fun (a, b) => a ≤ idx && idx + 2 ≤ b

end

end ChanLab.TrendType
