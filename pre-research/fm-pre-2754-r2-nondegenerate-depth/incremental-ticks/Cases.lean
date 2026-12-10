import Interface
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Order
open R2.StreamDepth
namespace R2.IncrementalTicks
theorem pointDir (p q:ℚ) (i j:Nat):
 rangeStep (point p i).1 (point q j).1 = if p<q then some .up else if q<p then some .down else none := by
 simp [point,rangeStep,Bar.strictUp,Bar.strictDown]
theorem equalPrice (t:Tail) {p q:ℚ} {i j:Nat} (hp:t.prev=point p i) (same:p=q):
 emit (some t) (point q j) = (⟨point q j,mergeO t.cur (point q j),t.dir⟩,none) := by
 rw [emit,hp,pointDir,same];simp
theorem firstMove (t:Tail) (a:Obs) (d:Dir) (hd:t.dir=none) (he:rangeStep t.prev.1 a.1=some d) :
 emit (some t) a=(⟨a,mergeO t.cur a,some d⟩,none) := by simp [emit,he,hd]
theorem continuation (t:Tail) (a:Obs) (d:Dir) (hd:t.dir=some d) (he:rangeStep t.prev.1 a.1=some d) :
 emit (some t) a=(⟨a,mergeO t.cur a,some d⟩,none) := by simp [emit,he,hd]
theorem reversal (t:Tail) (a:Obs) (old d:Dir) (hd:t.dir=some old) (he:rangeStep t.prev.1 a.1=some d)
 (ne:old≠d) : emit (some t) a=(⟨a,mergeO t.prev a,some d⟩,some (makeSeg old t.cur)) := by
 simp [emit,he,hd,ne]
def fromPrices (h:List ℚ) := run (obsFrom 0 h)
def brief (s:Seg ℚ) : Nat×Nat×ℚ×ℚ := (s.source.first,s.source.last,s.entry,s.exit)
theorem plateau :
 (closedList (fromPrices [12,12,13,13,12,12,14])).map brief=
 [(0,3,12,13),(3,5,13,12)] ∧
 (allList (fromPrices [12,12,13,13,12,12,14])).map brief=
 [(0,3,12,13),(3,5,13,12),(5,6,12,14)] := by decide +kernel
theorem early_publish_rewrites :
 ¬(allList (fromPrices [1,2]) <+: allList (fromPrices [1,2,3])) ∧
 ¬(allList (fromPrices [1,2]) <+: allList (fromPrices [1,2,2])) ∧
 closedList (fromPrices [1,2,3])=[] := by decide +kernel
theorem same_last_price_not_enough :
 (emit (fromPrices [1,2]).tail (point 3 2)).2=none ∧
 ((emit (fromPrices [3,2]).tail (point 3 2)).2.map brief)=some (0,1,3,2) := by decide +kernel
theorem flats : allList (fromPrices [5,5,5])=[] := by decide +kernel
/-- 同一时刻、同一末价、同一新成交 0 可发出任意自然数起价的段。 -/
theorem manyEntries (j:Nat) :
 ((emit (fromPrices [(j:ℚ),-1]).tail (point 0 2)).2.map Seg.entry)=some (j:ℚ) := by
 have h:(-1:ℚ)<(j:ℚ):=by have:=Nat.cast_nonneg (α:=ℚ) j;linarith
 have hn:¬ (j:ℚ)< -1:=not_lt.mpr h.le
 norm_num [fromPrices,run,empty,obsFrom,put,emit,rangeStep,Bar.strictUp,Bar.strictDown,
    mergeO,makeSeg,point,hullInterval,Span.join,h,hn,max_eq_left h.le,min_eq_right h.le]
/-- 精确输出当前新封段的实现，若共用一个下一笔探针，其状态须分开这些历史。 -/
theorem noMerge {σ:Type} (encode:Nat→σ) (probe:σ→Option ℚ)
 (hs:∀j, probe (encode j)=((emit (fromPrices [(j:ℚ),-1]).tail (point 0 2)).2.map Seg.entry)) :
 Function.Injective encode := by
 intro a b he
 have hx:=congrArg probe he
 rw [hs a,hs b,manyEntries,manyEntries,Option.some.injEq] at hx
 exact_mod_cast hx
#print axioms noMerge
#print axioms plateau
#print axioms early_publish_rewrites
#print axioms same_last_price_not_enough
end R2.IncrementalTicks
