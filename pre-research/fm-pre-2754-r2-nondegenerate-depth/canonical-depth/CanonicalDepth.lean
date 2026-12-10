import Published
import Trigger
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower ChanLab.Tower
namespace R2.CanonDeep
/-- 同一底本、同一座默认塔：可执行确认函数逐层吐出准确切点；同一切点上的分类账和确认时刻均被核验。 -/
theorem finiteCanonicalConfirmed (d:Nat) :
  ∃ (zz:Zigzag ℚ) (t:LocalCanonicalDecomp rule .firstSegment zz.val),
    zz.val.items = items (word d) (count d) 1 ∧ zz.val.items.length=9^d ∧
    (∀ s∈zz.val.items, s.entry≠s.exit ∧ s.entry=s.zigStart ∧ s.exit=s.zigEnd) ∧
    t.val.cuts=rawRows d 1 ∧ t.val.stages?=some (localRows d 1,st (word 0) 1 (9^d)) ∧
    canonicalCuts rule .firstSegment zz.val=t.val.cuts ∧ confirmedCuts rule .firstSegment zz.val=t.val.cuts ∧
    Checked 0 (Stage.bottom zz.val) t.val.cuts (localRows d 1) (st (word 0) 1 (9^d)) ∧
    ∀ base':AltSeq ℚ, zz.val.items <+: base'.items → ∀ (m:Nat) (row:List Nat),
      (t.val.cuts)[m]?=some row →
        (∃ cs,(canonicalCuts rule .firstSegment base')[m]?=some cs ∧ row <+: cs) ∧
        (∃ cs,(confirmedCuts rule .firstSegment base')[m]?=some cs ∧ row <+: cs) := by
  obtain ⟨zz,t,hz,hcuts,hconf,hstable⟩:=emittedFinite d
  have hs : Stage.bottom zz.val=st (word d) (count d) 1 := by
    unfold Stage.bottom st;congr 1;rw [hz];apply List.ext_getElem (by simp [marks,items]);intro i _ _;simp [marks]
  have cp (j:Nat) : count j=9^j := by induction j with | zero=>rfl | succ j ih=>simp [count,ih,pow_succ,Nat.mul_comm]
  refine ⟨zz,t,hz,by simp [hz,items,cp],?_,hcuts,?_,(localCanonical_carry_default_cuts_eq t.val t.property.2).symm,hconf,?_,hstable⟩
  · intro s hmem
    rw [hz] at hmem; obtain ⟨i,hi,rfl⟩:=List.getElem_of_mem hmem
    simp only [items,vl_len] at hi;have hn:=wordStrict d i hi
    simp only [items,vl_get]; rcases lt_or_gt_of_ne hn with he|he
    · simp [seg,Seg.zigStart,Seg.zigEnd,orient,he,hn,min_eq_left he.le,max_eq_right he.le]
    · simp [seg,Seg.zigStart,Seg.zigEnd,orient,not_lt.mpr he.le,hn,min_eq_right he.le,max_eq_left he.le]
  · unfold LevelTower.stages?;rw [hcuts,hs];simpa using (realizedAllDepth d 1 (by decide)).2
  · rw [hs,hcuts];simpa using checkedRows d 1 0 (by decide)
#print axioms finiteCanonicalConfirmed
#print axioms wholeCell
#print axioms referenceMechanism
end R2.CanonDeep
