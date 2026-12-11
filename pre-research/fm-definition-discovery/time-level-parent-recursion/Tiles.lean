import Geometry
namespace Reach
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower
open Chan.Proofs.InterfaceLaws Chan.Proofs.CenterBasics
open Cross (rule)
variable {P : Type} [LinearOrder P]

/-- 价格守卫只看块内：前三片不相交时跳过一片，再取经过 p 的九片。
    不把现场数据替换为另造的父段。 -/
structure Tile (xs : List (Seg P)) (i j : Nat) where
  s : Nat
  pos : s = i ∨ s = i+1
  edge : j = s+9
  inside : j ≤ xs.length
  skipped : ∀ (_ : i < s) (h : i+2 < xs.length),
    (xs[i]'(by omega)).range.hi < (xs[i+2]'h).range.lo
  p : P
  common : ∀ u, s ≤ u → ∀ (hu : u < j),
    (xs[u]'(by have := inside; omega)).range.lo ≤ p ∧ p ≤ (xs[u]'(by have := inside; omega)).range.hi

/-- 块内守卫足以签本起点的真实确认。后续串不需要配合；
    母流已含任意长后缀，先前切点表也任意。 -/
theorem tile_walk (xs : List (Seg P)) {i j : Nat} (x : Tile xs i j) (past : List Nat) :
    confirmedWalk rule 0 xs past i = j :: confirmedWalk rule 0 xs (i::past) j := by
  obtain ⟨s,sp,rfl,inside,skip,p,all⟩ := x
  have le : i ≤ s := by omega
  have hit := shared (s := s) (j := s+3) (by omega) (by omega : s+3 ≤ xs.length) p
    (fun u a b => all u a (by omega))
  have seed : firstSeedFrom xs i = some s := by
    cases h : firstSeedFrom xs i with
    | none =>
      have mem : s ∈ (List.range (xs.length-i)).map (i+·) :=
        List.mem_map.mpr ⟨s-i,List.mem_range.mpr (by omega),by omega⟩
      exact ((List.find?_eq_none.mp h s mem) hit).elim
    | some u =>
      obtain ⟨lu,win,early⟩ := firstSeedFrom_info h
      rcases lt_trichotomy u s with lt|eq|gt
      · have ui : u = i := by omega
        subst u
        rw [gap (skip lt)] at win
        contradiction
      · rw [eq]
      · rw [early s le gt] at hit; contradiction
  exact Residual.cap_walk past seed (shared (by omega) inside p all)

/-- 连续签出的块不能被行走跳过；末尾确实是底层末边界时，不多发一块。 -/
inductive Tiling (xs : List (Seg P)) : Nat → List Nat → Prop where
  | stop : Tiling xs xs.length []
  | step {i j rest} : Tile xs i j → Tiling xs j rest → Tiling xs i (j::rest)

theorem tiling_walk {xs : List (Seg P)} {i : Nat} {cuts : List Nat} (h : Tiling xs i cuts) (past : List Nat) :
    confirmedWalk rule 0 xs past i = cuts := by
  induction h generalizing past with
  | stop => exact Residual.quiet (Residual.fresh_ok xs).2.2.2 past
  | step tile _ ih => rw [tile_walk xs tile past,ih]

end Reach
