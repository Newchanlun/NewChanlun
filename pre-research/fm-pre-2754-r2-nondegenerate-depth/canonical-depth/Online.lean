import CanonRow
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower
namespace R2.CanonDeep
theorem neverEarlier {xs:List (Seg ℚ)} {k i j:Nat} (atJ:AtCut xs k i j) :
    ∀ v<j, ∀ past a, rule.confirmed k (xs.take v) past i a = false := by
  intro v hv past a
  apply Bool.eq_false_iff.mpr
  intro hcf
  have st := carryNine_stable prm k (xs.take v) xs past i a hcf (List.take_prefix _ _)
  have bd := carryNine_contracts prm k (xs.take v) past i a st.1
  have rr : (rule.rank k xs past i a).isSome := by rw [st.2.2.1]; exact st.1
  obtain ⟨sc,hsc⟩:=Option.isSome_iff_exists.mp rr
  have mem: (a,sc)∈rule.ends k xs past i :=
    ranked_mem rule bd.1 (by simp only [List.length_take] at bd;omega) hsc
  have win : a ∈ winners rule k xs past i := List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,st.2.2.2.1⟩,rfl⟩
  rw [(atJ past).2.2.2.2.2] at win
  have := List.mem_singleton.mp win
  simp only [List.length_take] at bd
  omega

/-- 每行明示的两套下标共用同一批完成块；到端即确认，此前同一起点没有任何已确认赢家。 -/
inductive Checked : Nat→Stage ℚ→List (List Nat)→List (Stage ℚ × List Nat)→Stage ℚ→Prop
  | top {k s} : rule.ends k s.items [] 0=[] → Checked k s [] [] s
  | next {k s t top bs cs raw lc} :
      CertifiedAt s t raw lc →
      DeterministicBlocks rule k s.items lc=true →
      (∀ p∈lc.zip lc.tail, AtCut s.items k p.1 p.2 ∧
        ∀ v<p.2, ∀ past a, rule.confirmed k (s.items.take v) past p.1 a=false) →
      Checked (k+1) t bs cs top → Checked k s (raw::bs) ((s,lc)::cs) top
theorem checkedRows (d h k:Nat) (hh:0<h) :
  Checked k (st (word d) (count d) h) (rawRows d h) (localRows d h) (st (word 0) 1 (9^d*h)) := by
  induction d generalizing h k with
  | zero=>simp only [count,rawRows,localRows,pow_zero,one_mul]; exact .top (noEnds _ _ _ (by simp [st,items]))
  | succ d ih=>
    rw [pow_succ,Nat.mul_assoc]
    refine .next (fixedStep _ (countPos d) hh (wordStrict d)) (detRow _ hh (wordStrict d) k) ?_ (ih (9*h) (k+1) (by omega))
    intro p hp
    rw [consecutive] at hp
    obtain ⟨a,ha,he⟩:=List.getElem_of_mem hp
    simp only [vl_len] at ha; simp only [vl_get] at he; subst p
    have ac := rowAt _ hh (wordStrict d) k a ha
    simpa only [st,word,count,Nat.mul_comm a 9] using And.intro ac (neverEarlier ac)

theorem canonicalOnline (d:Nat) :
  ∃ (zz:Zigzag ℚ) (t:LocalCanonicalDecomp rule .firstSegment zz.val),
    zz.val.items.length=9^d ∧
    (∀ s∈zz.val.items, s.entry≠s.exit ∧ s.entry=s.zigStart ∧ s.exit=s.zigEnd) ∧
    t.val.cuts=rawRows d 1 ∧ t.val.stages?=some (localRows d 1,st (word 0) 1 (9^d)) ∧
    Checked 0 (Stage.bottom zz.val) t.val.cuts (localRows d 1) (st (word 0) 1 (9^d)) := by
  obtain ⟨zz,hz,t,hcuts,ht,_⟩:=arbitraryCanonicalDepth d
  have hs : Stage.bottom zz.val=st (word d) (count d) 1 := by
    unfold Stage.bottom st;congr 1;rw [hz]; apply List.ext_getElem (by simp [marks,items])
    intro i _ _;simp [marks]
  have cp (j:Nat) : count j=9^j := by induction j with | zero=>rfl | succ n ih=>simp [count,ih,pow_succ,Nat.mul_comm]
  refine ⟨zz,t,by simp [hz,items,cp],?_,hcuts,ht,?_⟩
  · intro s hmem
    rw [hz] at hmem
    obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem hmem
    simp only [items,vl_len] at hi;have hn:=wordStrict d i hi
    simp only [items,vl_get]
    rcases lt_or_gt_of_ne hn with he|he
    · simp [seg,Seg.zigStart,Seg.zigEnd,orient,he,hn,min_eq_left he.le,max_eq_right he.le]
    · simp [seg,Seg.zigStart,Seg.zigEnd,orient,not_lt.mpr he.le,hn,min_eq_right he.le,max_eq_left he.le]
  · rw [hcuts,hs]; simpa using checkedRows d 1 0 (by decide)
#print axioms wholeCell
#print axioms neverEarlier
#print axioms canonicalOnline
end R2.CanonDeep
