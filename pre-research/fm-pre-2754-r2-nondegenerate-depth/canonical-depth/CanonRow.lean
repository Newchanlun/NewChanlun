import CellRank
import Realize
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower
namespace R2.CanonDeep
def AtCut (xs:List (Seg ℚ)) (k i j:Nat) : Prop :=
  ∀ past:List Nat, rule.rank k (xs.take j) past i j=some 2 ∧
    rule.confirmed k (xs.take j) past i j=true ∧
    rule.rank k xs past i j=some 2 ∧ rule.preferred k xs past i j=true ∧
    rule.confirmed k xs past i j=true ∧ winners rule k xs past i=[j]
theorem indexedCell (xs:List (Seg ℚ)) (i src h k:Nat) (e:E) (hne:e.1≠e.2) (hh:0<h)
    (hfit:i+9≤xs.length) (hex:xs.extract i (i+9)=nine e src h) :
    AtCut xs k i (i+9) := by
  intro past
  have hc := wholeCell (xs.take i) (xs.drop (i+9)) e hne src h k hh past
  dsimp only at hc
  have hp : xs.take i ++ nine e src h = xs.take (i+9) := by
    rw [←hex,List.extract_eq_drop_take']
    have hh := List.take_append_drop i (xs.take (i+9))
    simpa [List.take_take,Nat.min_eq_left (by omega : i ≤ i+9)] using hh
  rw [hp,List.take_append_drop,List.length_take,Nat.min_eq_left (by omega)] at hc
  exact hc
theorem rowAt (w:Nat→E) {n h:Nat} (hh:0<h) (hw:Strict w n) (k i:Nat) (hi:i<n) :
    AtCut (items (fine w) (9*n) h) k (9*i) (9*i+9) :=
  indexedCell _ _ _ _ _ _ (hw i hi) hh (by simp [items]; omega) (slice9 w hi h)

theorem noEnds {xs:List (Seg ℚ)} (k i:Nat) (past:List Nat) (hm:xs.length<i+3) :
    rule.ends k xs past i=[] := by
  by_contra hn
  obtain ⟨⟨j,s⟩,hs⟩:=List.exists_mem_of_ne_nil _ hn
  obtain ⟨_,hj,hr⟩:=mem_ends rule k xs hs
  have h3:=carry_minThree_param prm k xs past i j s hr
  omega

theorem detRow (w:Nat→E) {n h:Nat} (hh:0<h) (hw:Strict w n) (k:Nat) :
  DeterministicBlocks rule k (items (fine w) (9*n) h) (marks n 9)=true := by
  let xs:=items (fine w) (9*n) h
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · have hh0 : 0<(marks n 9).length:=by simp [marks]
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hh0]; simp [marks]
  · apply List.all_eq_true.mpr
    rintro ⟨a,i⟩ hmem
    obtain ⟨hi,hai⟩:=List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hmem)
    simp only [marks,vl_get] at hai
    subst a
    have hi' : i≤n := by simp [marks] at hi; omega
    change (match (marks n 9)[i+1]? with
          | some j=>decide (winners rule k xs ((marks n 9).take i).reverse (i*9)=[j])
          | none=>(rule.ends k xs ((marks n 9).take i).reverse (i*9)).isEmpty)=true
    by_cases hlt:i<n
    · rw [List.getElem?_eq_getElem (by simp [marks]; omega)]
      simp only [marks,vl_get,decide_eq_true_eq]
      simpa only [xs,marks,Nat.mul_comm i 9,Nat.add_mul,Nat.one_mul] using
        (rowAt w hh hw k i hlt ((marks n 9).take i).reverse).2.2.2.2.2
    · rw [List.getElem?_eq_none (by simp [marks];omega)]
      rw [noEnds _ _ _ (by simp [xs,items];omega)]
      rfl

theorem defaultRun (d h k:Nat) (hh:0<h) :
    Run rule .firstSegment k (st (word d) (count d) h) (rawRows d h) := by
  induction d generalizing h k with
  | zero=>exact .top (noEnds _ _ _ (by simp [st,items,count]))
  | succ d ih=>
    exact .next (ascendRow _ (countPos d) hh (wordStrict d)) (detRow _ hh (wordStrict d) k)
        (ih (9*h) (k+1) (by omega))

/-- 给出真实默认局部规范塔，切点等于显式行；并同时带同一基底上的严格、全覆盖趋势链。 -/
theorem arbitraryCanonicalDepth (d:Nat) :
  ∃ zz:Zigzag ℚ, zz.val.items=items (word d) (count d) 1 ∧
    ∃ t:LocalCanonicalDecomp rule .firstSegment zz.val, t.val.cuts=rawRows d 1 ∧
    t.val.stages?=some (localRows d 1,st (word 0) 1 (9^d)) ∧
    Through d (Stage.bottom zz.val) (st (word 0) 1 (9^d)) := by
  obtain ⟨zz,hz⟩:=zigItems (word d) (count d) 1 (wordSeam d)
  have hs : Stage.bottom zz.val=st (word d) (count d) 1 := by
    unfold Stage.bottom st; congr 1; rw [hz]; apply List.ext_getElem (by simp [marks,items])
    intro i _ _; simp [marks]
  obtain ⟨t,_⟩:=localCanonical_carry_default_unique (dir:=.firstSegment) (base:=zz.val)
  have hr:=run_of_localCanonical t.val t.property.2
  rw [hs] at hr
  have cuts := run_unique rule hr (defaultRun d 1 0 (by decide))
  refine ⟨zz,hz,t,cuts,?_,?_⟩
  · unfold LevelTower.stages?; rw [cuts,hs]; simpa using (realizedAllDepth d 1 (by decide)).2
  · rw [hs];simpa using iterated d 1 (by decide)
#print axioms rowAt
#print axioms defaultRun
#print axioms arbitraryCanonicalDepth
end R2.CanonDeep
