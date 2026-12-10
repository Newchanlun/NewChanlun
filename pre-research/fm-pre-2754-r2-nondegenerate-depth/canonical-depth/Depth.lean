import Row
import Zig
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center
open Chan.Proofs.TrendTypeBasics
namespace R2.CanonDeep

/-- 一个已给区间划分的几何升层与分类证书。每块须为真趋势，分类方向必须等于所产粗段的净价方向。 -/
def trendOf (s:Seg ℚ) : Option TrendKind :=
  s.priceDir?.map fun d=>match d with | .up=>.uptrend | .down=>.downtrend
def CertifiedAt (s t:Stage ℚ) (raw lc: List Nat) : Prop :=
  ∃ blocks:List (Finished s.items),
    s.ascend .firstSegment raw = some (lc,t) ∧ IsClassifiedChain s.items blocks ∧
    blocks.map (fun b=>(b.first,b.stop)) = lc.zip lc.tail ∧
    blocks.map classifyTrend = t.items.map trendOf ∧
    ∀ b ∈ blocks, classifyTrend b=some .uptrend ∨ classifyTrend b=some .downtrend

def CertifiedStep (s t:Stage ℚ) : Prop := ∃ raw lc, CertifiedAt s t raw lc

theorem netSeg (e:E) (hne:e.1≠e.2) (i h:Nat) : trendOf (seg e i h) = some (kind e) := by
  rcases lt_or_gt_of_ne hne with he|he
  · simp [trendOf,seg,Seg.priceDir?,kind,he]
  · simp [trendOf,seg,Seg.priceDir?,kind,he,not_lt.mpr he.le]
theorem fixedStep (w:Nat→E) {n h:Nat} (hn:0<n) (hh:0<h) (hs:Strict w n) :
    CertifiedAt (st (fine w) (9*n) h) (st w n (9*h)) (marks n (9*h)) (marks n 9) := by
  let F := fun (j:Fin n) => Classical.choose (certifiedRow w hs j j.isLt (h:=h))
  have spec (j:Fin n) : (F j).first=9*j.val ∧ (F j).stop=9*j.val+9 ∧
      classifyTrend (F j)=some (kind (w j)) :=
    Classical.choose_spec (certifiedRow w hs j j.isLt)
  let bs := List.ofFn F
  have bl : bs.length=n := List.length_ofFn
  have get (j:Nat) (hj:j<bs.length) : bs[j] = F ⟨j,by omega⟩ := List.getElem_ofFn _
  have bne : bs≠[] := by intro he; simp [he] at bl; omega
  refine ⟨bs,ascendRow w hn hh hs,?_,?_,?_,?_⟩
  · refine ⟨bne,?_,?_,?_,?_⟩
    · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),get]
      simp [(spec ⟨0,hn⟩).1]
    · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega),get]
      simp only [Option.map_some,Option.some.injEq,(spec _).2.1]
      change _ = (items (fine w) (9*n) h).length
      rw [items,vl_len]; omega
    · rw [List.isChain_iff_getElem]
      intro i hi
      rw [get,get,(spec _).2.1,(spec _).1]; change 9*i+9=9*(i+1); omega
    · intro b hb
      obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem hb
      rw [get,(spec _).2.2]; rfl
  · rw [consecutive]
    apply List.ext_getElem (by simp [bl])
    intro i _ _; simp only [List.getElem_map,get,vl_get,(spec _).1,(spec _).2.1,Nat.mul_comm i 9]
  · apply List.ext_getElem
    · rw [List.length_map, List.length_map,bl]; simp [st,items]
    · intro j hj _
      have hi : j<n := by simpa only [List.length_map,bl] using hj
      rw [List.getElem_map,List.getElem_map,get,(spec _).2.2]
      change some (kind (w j)) = trendOf ((items w n (9*h))[j]'(by simpa [items] using hi))
      simp [items,netSeg _ (hs j hi)]
  · intro b hb
    obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem hb
    rw [get,(spec _).2.2]; unfold kind; split <;> simp

theorem step (w:Nat→E) {n h:Nat} (hn:0<n) (hh:0<h) (hs:Strict w n) :
    CertifiedStep (st (fine w) (9*n) h) (st w n (9*h)) := ⟨_,_,fixedStep w hn hh hs⟩

def count : Nat→Nat | 0=>1 | d+1=>9*count d
def word : Nat→Nat→E | 0=>fun _=>(0,10) | d+1=>fine (word d)
theorem countPos (d:Nat) : 0<count d := by induction d with | zero=>decide | succ d ih=>simp [count,ih]
theorem wordStrict (d:Nat) : Strict (word d) (count d) := by
  induction d with
  | zero=> intro i _; change (0:ℚ) ≠ 10; decide
  | succ d ih=>exact strictFine ih
theorem wordSeam (d:Nat) : Seam (word d) (count d) := by
  induction d with
  | zero=> intro i hi; change i+1<1 at hi; omega
  | succ d ih=>exact seamFine (wordStrict d) ih
/-- 链证明确保前一行实际产生的 t 原样作下一行输入。 -/
inductive Through : Nat→Stage ℚ→Stage ℚ→Prop
  | zero (s) : Through 0 s s
  | succ {d s t u} : CertifiedStep s t → Through d t u → Through (d+1) s u
theorem iterated (d h:Nat) (hh:0<h) :
    Through d (st (word d) (count d) h) (st (word 0) 1 (9^d*h)) := by
  induction d generalizing h with
  | zero=>simpa [count] using Through.zero (st (word 0) 1 h)
  | succ d ih=>
    have hbase := step (word d) (countPos d) hh (wordStrict d)
    have htail := ih (9*h) (by omega)
    rw [pow_succ,Nat.mul_assoc]
    exact Through.succ hbase htail
theorem arbitraryFiniteDepth (d:Nat) :
    ∃ zz : Zigzag ℚ,
      zz.val.items.length = 9^d ∧
      (∀ s ∈ zz.val.items, s.entry ≠ s.exit ∧ s.entry=s.zigStart ∧ s.exit=s.zigEnd) ∧
      Through d (Stage.bottom zz.val) (st (word 0) 1 (9^d)) := by
  obtain ⟨zz,hz⟩ := zigItems (word d) (count d) 1 (wordSeam d)
  have cp (t:Nat) : count t=9^t := by
    induction t with | zero=>rfl | succ j ih=>simp [count,ih,pow_succ,Nat.mul_comm]
  have hstage : Stage.bottom zz.val = st (word d) (count d) 1 := by
    unfold Stage.bottom st
    congr 1
    rw [hz]
    apply List.ext_getElem (by simp [marks,items])
    intro i _ _; simp [marks]
  refine ⟨zz,by simp [hz,items,cp],?_,?_⟩
  · intro s hmem
    rw [hz] at hmem
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hmem
    simp only [items,vl_len] at hi
    have hne := wordStrict d i hi
    simp only [items,vl_get]
    rcases lt_or_gt_of_ne hne with he|he
    · simp [seg,Seg.zigStart,Seg.zigEnd,orient,he,hne,min_eq_left he.le,max_eq_right he.le]
    · simp [seg,Seg.zigStart,Seg.zigEnd,orient,not_lt.mpr he.le,hne,min_eq_right he.le,max_eq_left he.le]
  · rw [hstage]
    simpa using iterated d 1 (by decide)

#print axioms step
#print axioms arbitraryFiniteDepth
end R2.CanonDeep
