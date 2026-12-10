module

public import Chan.Defs.Alt.Basic

/-! # 从折线价位构造段列 -/

namespace ChanLab.Tower

open Chan.Defs.Alt

@[expose] public section

/-- 由有限自然数价位列构造单段（方向由相邻端点严格大小决定）。 -/
def mkSegNat (a b : Nat) (h : a ≠ b) : Seg Nat :=
  if hlt : a < b then
    ⟨.up, ⟨a, b, Nat.le_of_lt hlt⟩, ⟨0, 1, Nat.zero_le 1⟩, a, b, ⟨le_rfl, Nat.le_of_lt hlt⟩, ⟨Nat.le_of_lt hlt, le_rfl⟩⟩
  else
    have hgt : b < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) h.symm
    ⟨.down, ⟨b, a, Nat.le_of_lt hgt⟩, ⟨0, 1, Nat.zero_le 1⟩, a, b, ⟨Nat.le_of_lt hgt, le_rfl⟩, ⟨le_rfl, Nat.le_of_lt hgt⟩⟩

/-- 相邻同价不成段；其余每段的来源固定为 ⟨0, 1⟩。 -/
def segsOfPricesNat : List Nat → List (Seg Nat)
  | [] => []
  | [_] => []
  | a :: b :: rest =>
    if h : a = b then
      segsOfPricesNat (b :: rest)
    else
      mkSegNat a b h :: segsOfPricesNat (b :: rest)

/-- 将价位映射 `f : Nat → Nat` 逐段作用于 `Seg Nat`（保方向，端点取 `min/max`；用于测试非单调或退化变换）。 -/
def mapSegTotalNat (f : Nat → Nat) (s : Seg Nat) : Seg Nat :=
  let a := f s.entry
  let b := f s.exit
  let lo' := min a b
  let hi' := max a b
  ⟨s.dir, ⟨lo', hi', (min_le_left a b).trans (le_max_left a b)⟩, s.source, a, b, ⟨min_le_left a b, le_max_left a b⟩,
    ⟨min_le_right a b, le_max_right a b⟩⟩

/-- 第 i 对相邻价生成来源为 ⟨i, i+1⟩ 的段；相等时也保留，方向为向下。 -/
def segsOfPts {P : Type _} [LinearOrder P] (ps : List P) : List (Seg P) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) =>
    Seg.ofBounds (if a < b then .up else .down)
      ⟨min a b, max a b, (min_le_left _ _).trans (le_max_left _ _)⟩ ⟨i, i + 1, by omega⟩ a b
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩

end

end ChanLab.Tower
