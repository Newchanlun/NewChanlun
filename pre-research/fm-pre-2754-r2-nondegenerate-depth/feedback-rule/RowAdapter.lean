import RuleIncidence
import Chan.Proofs.CleanSplitRelations
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level ChanLab.Tower ChanLab.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws R2.Feedback
namespace R2.RuleView
universe u
variable {P : Type u} [LinearOrder P]

/-- 行适配器：输入只包含本层段列，不缓存外部阶段或未来价；仅已发布的下一条边可评分。 -/
def rowAdapter (p : CenterPolicy) : BlockRule.{u} where
  rank k xs past i j := if next p k xs past i=some j then some 0 else none
  confirmed k xs past i j := decide (next p k xs past i=some j)

theorem rating {p : CenterPolicy} {k i j sc : Nat} {xs : List (Seg P)} {past : List Nat} :
    (rowAdapter p).rank k xs past i j=some sc ↔ next p k xs past i=some j ∧ sc=0 := by
  change (if _ then _ else _) = _ ↔ _
  split <;> simp_all [eq_comm]

theorem contracts (p : CenterPolicy) : LawContracts (rowAdapter.{u} p) := by
  intro A _ k xs past i j h
  obtain ⟨_,eq⟩:=Option.isSome_iff_exists.mp h
  obtain ⟨three,b,_⟩:= next_seed p k xs (rating.mp eq).1
  exact ⟨by omega,b⟩

theorem seeded (p : CenterPolicy) : LawSeeded (rowAdapter.{u} p) := by
  intro A _ k xs past i j h
  obtain ⟨_,eq⟩:=Option.isSome_iff_exists.mp h
  obtain ⟨three,_,seed⟩:=next_seed p k xs (rating.mp eq).1
  exact ⟨three,seed⟩

theorem minThree (p : CenterPolicy) : MinThree (rowAdapter.{u} p) := by
  intro A _ k xs past i j sc eq;exact (next_seed p k xs (rating.mp eq).1).1

theorem deterministic (p : CenterPolicy) : DeterministicRule (rowAdapter.{u} p) := by
  intro A _ k xs past i
  apply det_at
  intro j l hj hl
  obtain ⟨_,ej,_⟩ := pref_info _ hj;obtain ⟨_,el,_⟩ := pref_info _ hl
  exact Option.some.inj ((rating.mp ej).1.symm.trans (rating.mp el).1)

theorem unique (p : CenterPolicy) (base : AltSeq P) :
    LocalCanonicalUnique (rowAdapter p) .firstSegment base :=
  localCanonical_exists_unique (deterministic p) (minThree p)

theorem onlyWinner {p : CenterPolicy} {k i j : Nat} {xs : List (Seg P)} {past : List Nat}
    (h : next p k xs past i=some j) : winners (rowAdapter p) k xs past i=[j] := by
  have se:=next_seed p k xs h
  have le:=se.1
  apply Chan.Proofs.CleanSplit.winners_singleton_of_unique_rank (by omega) se.2.1 (rating.mpr ⟨h,rfl⟩)
  intro t ht;change (if _ then _ else _) = _
  simp [h,Ne.symm ht]

theorem noWinner {p : CenterPolicy} {k i : Nat} {xs : List (Seg P)} {past : List Nat}
    (h : next p k xs past i=none) : winners (rowAdapter p) k xs past i=[] := by
  have emp : (rowAdapter p).ends k xs past i=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨j,sc⟩ he
    obtain ⟨_,_,eq⟩:=mem_ends _ _ _ he
    have n := (rating.mp eq).1;rw [h] at n;contradiction
  simp [winners,emp]

theorem preferred {p : CenterPolicy} {k i j : Nat} {xs : List (Seg P)} {past : List Nat}
    (h : next p k xs past i=some j) : (rowAdapter p).preferred k xs past i j=true := by
  have win:=onlyWinner h
  have mem : j ∈ winners (rowAdapter p) k xs past i := by rw [win];simp
  obtain ⟨⟨t,_⟩,ht,eq⟩ := List.mem_map.mp mem
  exact eq ▸ (List.mem_filter.mp ht).2

theorem stable (p : CenterPolicy) : LawStable (rowAdapter.{u} p) := by
  intro A _ k xs ys past i j h hp
  have hx : next p k xs past i=some j := of_decide_eq_true h
  have hy := next_stable p k hp hx
  have rx := rating.mpr (And.intro hx (rfl : 0=0))
  have ry := rating.mpr (And.intro hy (rfl : 0=0))
  exact ⟨by simp [rx],preferred hx,ry.trans rx.symm,preferred hy,decide_eq_true hy⟩
#print axioms deterministic
#print axioms minThree
#print axioms seeded
#print axioms unique
#print axioms stable
end R2.RuleView
