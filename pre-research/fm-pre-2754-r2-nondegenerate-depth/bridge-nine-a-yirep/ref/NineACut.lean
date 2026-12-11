module
public import NineDraftA
public import NineGroups
@[expose] public section
namespace Nine
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Path Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.CleanSplit Chan.Proofs.CenterBasics
open Scratch.W5M9
universe u
variable {P : Type u} [LinearOrder P]

theorem next_eq (r : BlockRule.{u}) (xs : List (Seg P)) (p : List Nat) (k i : Nat) :
    subNext? r k xs p i = (winners r k xs p i).head? := by simp [subNext?,winners]

abbrev rowFrom (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) (f : Nat) (q : List Nat) (a : Nat) :=
    a::(subBlocksAux r k xs f q a).map fun v => v.2.1

theorem next_bound {r : BlockRule.{u}} {k i j : Nat} {xs : List (Seg P)} {q : List Nat}
    (h : subNext? r k xs q i = some j) : i < j ∧ j ≤ xs.length := by
  rw [next_eq] at h
  have hm : j ∈ winners r k xs q i := List.mem_of_mem_head? (show j ∈ (winners r k xs q i).head? by simp [h])
  unfold winners at hm
  obtain ⟨⟨a,sc⟩,hin,ee⟩ := List.mem_map.mp hm
  subst j
  have h' := mem_ends r k xs (List.mem_filter.mp hin).1
  exact ⟨h'.1,h'.2.1⟩

theorem rowCons {r : BlockRule.{u}} {k i j : Nat} {xs : List (Seg P)} {q : List Nat} (f : Nat)
    (h : subNext? r k xs q i = some j) :
    rowFrom r k xs (f+1) q i = i :: rowFrom r k xs f (i::q) j := by
  simp [rowFrom, subBlocksAux,h,(next_bound h).1]
theorem rowSingle {r : BlockRule.{u}} {k i : Nat} {xs : List (Seg P)} {q : List Nat} (f : Nat)
    (h : subNext? r k xs q i = none) : rowFrom r k xs (f+1) q i = [i] := by
  simp [rowFrom,subBlocksAux,h]

theorem rowFrom_ge (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) (f : Nat) (q : List Nat) (a : Nat) :
    ∀ c ∈ rowFrom r k xs f q a, a ≤ c := by
  induction f generalizing a q with
  | zero => simp [rowFrom,subBlocksAux]
  | succ f ih =>
    cases h : subNext? r k xs q a with
    | none => simp [rowSingle f h]
    | some j =>
      rw [rowCons f h]; intro c hc; rcases List.mem_cons.mp hc with rfl|hc
      · exact le_rfl
      · exact (next_bound h).1.le.trans (ih _ _ _ hc)

theorem followFrom (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) {t e : Nat}
    (ht : ∀ p, subNext? r k xs p t = some e) (f : Nat) (q : List Nat) (a : Nat)
    (rem : xs.length-a ≤ f) (mem : t ∈ rowFrom r k xs f q a) :
    e ∈ rowFrom r k xs f q a ∧ ∀ c ∈ rowFrom r k xs f q a, t<c → e≤c := by
  have hb := next_bound (ht [])
  induction f generalizing q a with
  | zero =>
    have ha : t=a := by simpa [rowFrom,subBlocksAux] using mem
    omega
  | succ f ih =>
    by_cases hat : a=t
    · subst a; rw [rowCons f (ht q)]
      refine ⟨.tail _ (.head _),?_⟩
      intro c hc htc
      rcases List.mem_cons.mp hc with rfl|hc
      · omega
      · exact rowFrom_ge _ _ _ _ _ _ _ hc
    · cases h : subNext? r k xs q a with
      | none => simp [rowSingle f h,Ne.symm hat] at mem
      | some j =>
        have hle := next_bound h
        rw [rowCons f h] at mem ⊢
        have mem' := (List.mem_cons.mp mem).resolve_left (Ne.symm hat)
        have ⟨hee,hh⟩ := ih (a:=j) (q:=a::q) (by omega) mem'
        refine ⟨.tail _ hee,?_⟩
        intro c hc htc
        rcases List.mem_cons.mp hc with rfl|hc
        · have := rowFrom_ge _ _ _ _ _ _ _ mem'; omega
        · exact hh _ hc htc

/-- A 原甲侧陈述的真加强：任意历史、层和无需共端的段列。 -/
theorem aCut (xs : List (Seg P)) (k i s : Nat) (hi : i ∈ subRow C k xs)
    (hs : firstSeedFrom xs i = some s) (hn : nineAt xs s = true) :
    s+9 ∈ subRow C k xs ∧ ∀ c ∈ subRow C k xs, i<c → s+9≤c := by
  exact followFrom C k xs (fun q => by rw [next_eq,(carryWins hs hn q k).1];rfl)
    _ [] 0 (by omega) hi
end Nine
