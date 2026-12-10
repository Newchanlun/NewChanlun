import BandDefs
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower ChanLab.Tower R2.CanonDeep
namespace R2.BandCert.Witness
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
-- 自然数折线构造与冻结定义相同；不用期权模块。
def mkSegNat (a b : Nat) (h : a ≠ b) : Seg Nat :=
  if hlt : a < b then
    ⟨.up, ⟨a, b, Nat.le_of_lt hlt⟩, ⟨0, 1, Nat.zero_le 1⟩, a, b, ⟨le_rfl, Nat.le_of_lt hlt⟩, ⟨Nat.le_of_lt hlt, le_rfl⟩⟩
  else
    have hgt : b < a := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) h.symm
    ⟨.down, ⟨b, a, Nat.le_of_lt hgt⟩, ⟨0, 1, Nat.zero_le 1⟩, a, b, ⟨Nat.le_of_lt hgt, le_rfl⟩, ⟨le_rfl, Nat.le_of_lt hgt⟩⟩

/-- 按价位列表直接构造 `Seg Nat` 段列（不依赖高阶包装，便于内核展开）。 -/
def segsOfPricesNat : List Nat → List (Seg Nat)
  | [] => []
  | [_] => []
  | a :: b :: rest =>
    if h : a = b then
      segsOfPricesNat (b :: rest)
    else
      mkSegNat a b h :: segsOfPricesNat (b :: rest)
def sawNat (w δ B : Nat) : List Nat := (List.range (w+5)).map fun t => B+(6*(w+1)+1)*(t%2)+δ*t
abbrev xs := segsOfPricesNat (sawNat 5 6 100)
abbrev ys := segsOfPricesNat (sawNat 5 1 70)
theorem band5 : AgreeOn (Band 5) xs ys := by
 apply ofFinite
 exact ⟨rfl,by decide +kernel,by decide +kernel,by unfold Band; decide +kernel⟩
theorem zx : xs.IsChain (fun a b=>a.dir≠b.dir) ∧ ∀p∈xs.zip xs.tail,p.1.zigEnd=p.2.zigStart := by
 refine ⟨by decide +kernel,(zipchain xs (fun a b=>a.zigEnd=b.zigStart)).mpr ?_⟩
 decide +kernel
theorem zy : ys.IsChain (fun a b=>a.dir≠b.dir) ∧ ∀p∈ys.zip ys.tail,p.1.zigEnd=p.2.zigStart := by
 exact zigTransfer band5 (by decide) zx.1 zx.2
theorem readouts : walkRow rule 0 xs [] 0=[7] ∧ walkRow rule 0 ys [] 0=[9] ∧
 confirmedRow rule 0 xs=[] ∧ confirmedRow rule 0 ys=[9] := by decide +kernel
#print axioms band5
#print axioms readouts
end R2.BandCert.Witness
