import GridDepth
import Stream
open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level
open R2.CanonDeep R2.StreamDepth
namespace R2.GridDepth
variable {G:Nat} (p:Fin G→ℚ)
private def GBar (r:Bar ℚ) : Prop := (∃ i,p i=r.lo) ∧ (∃ j,p j=r.hi)
private def GoodS (s:State) : Prop :=
 GBar p s.prev.1 ∧ GBar p s.cur.1 ∧ s.cur.1.contains s.prev.1 ∧
 (s.dir.isSome=true → s.cur.1.lo<s.cur.1.hi) ∧
 ∀ b∈s.rev,GBar p b.1 ∧ b.1.lo<b.1.hi
private theorem gm {a b:Obs} (ha:GBar p a.1) (hb:GBar p b.1) :
 GBar p (mergeO a b).1 := by
 obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩:=ha;obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩:=hb
 change (∃ i,p i=min a.1.lo b.1.lo) ∧ (∃ j,p j=max a.1.hi b.1.hi)
 constructor
 · cases le_total a.1.lo b.1.lo with
   | inl h=>exact ⟨i,by rwa [min_eq_left h]⟩
   | inr h=>exact ⟨k,by rwa [min_eq_right h]⟩
 · cases le_total a.1.hi b.1.hi with
   | inl h=>exact ⟨l,by rwa [max_eq_right h]⟩
   | inr h=>exact ⟨j,by rwa [max_eq_left h]⟩
private theorem merge_r (a b:Obs) : (mergeO a b).1.contains b.1 := ⟨min_le_right _ _, le_max_right _ _⟩
private theorem merge_l (a b:Obs) : (mergeO a b).1.contains a.1 := ⟨min_le_left _ _, le_max_left _ _⟩
private theorem stepStrict {a b c:Obs} {d:Dir} (h:rangeStep a.1 b.1=some d) (hc:c.1.contains a.1) :
 (mergeO c b).1.lo<(mergeO c b).1.hi := by
 have xl := (merge_l c b);have xr := (merge_r c b)
 unfold rangeStep at h
 split at h <;> rename_i h1
 · exact (xl.1.trans hc.1).trans_lt (h1.1.trans_le (b.1.ordered.trans xr.2))
 · split at h <;> rename_i h2
   · exact xr.1.trans_lt (h2.1.trans_le (a.1.ordered.trans (hc.2.trans xl.2)))
   · contradiction
private theorem stepGood {s:State} {b:Obs} (hs:GoodS p s) (hb:GBar p b.1) : GoodS p (advance s b) := by
 obtain ⟨pv,cu,cv,st,rev⟩:=hs
 cases h:rangeStep s.prev.1 b.1 with
 | none=>
   simp only [advance,h,GoodS]
   refine ⟨hb,gm p cu hb,merge_r _ _,fun e=>?_,rev⟩
   exact (merge_l _ _).1.trans_lt ((st e).trans_le (merge_l _ _).2)
 | some d=>
   simp only [advance,h]
   split <;> rename_i he
   · refine ⟨hb,gm p pv hb,merge_r _ _,fun _=>stepStrict h ⟨le_rfl,le_rfl⟩,?_⟩
     intro a ha;rcases List.mem_cons.mp ha with rfl|hm
     · exact ⟨cu,st (by cases dd:s.dir <;> simp_all)⟩
     · exact rev _ hm
   · exact ⟨hb,gm p cu hb,merge_r _ _,fun _=>stepStrict h cv,rev⟩
private theorem foldGood (l:List Obs) (s:State) (hs:GoodS p s) (hl:∀ b∈l,GBar p b.1) :
 GoodS p (l.foldl advance s) := by
 induction l generalizing s with
 | nil=>exact hs
 | cons a l ih=>exact ih _ (stepGood p hs (hl a List.mem_cons_self)) (fun b hb=>hl b (List.mem_cons_of_mem _ hb))
private theorem altGood (d:Dir) (l:List Obs) (h:∀ b∈l,GBar p b.1 ∧ b.1.lo<b.1.hi) :
 ∀ a∈(alternateRanges d l).val.items,GBar p a.range ∧ a.range.lo<a.range.hi := by
 induction l generalizing d with
 | nil=>simp [alternateRanges]
 | cons b l ih=>
   obtain ⟨r,u⟩:=b;simp only [alternateRanges]
   intro a ha;rcases List.mem_cons.mp ha with rfl|ht
   · exact h (r,u) List.mem_cons_self
   · exact ih _ (fun b hb=>h b (List.mem_cons_of_mem _ hb)) _ ht
private theorem obsGood (l:List Obs) (h:∀ b∈l,GBar p b.1) :
 ∀ a∈(closedObs l).items,GBar p a.range ∧ a.range.lo<a.range.hi := by
 cases l with
 | nil=>simp [closedObs]
 | cons a l=>
   have ha:=h a List.mem_cons_self
   have hi : GoodS p (initial a) := ⟨ha,ha,⟨le_rfl,le_rfl⟩,by simp [initial],by simp [initial]⟩
   have hf:=foldGood p l _ hi (fun b hb=>h b (List.mem_cons_of_mem _ hb))
   cases hdir:(l.foldl advance (initial a)).first <;> simp only [closedObs,hdir]
   · simp
   · apply altGood;intro b hb;exact hf.2.2.2.2 b (by simpa using hb)
private theorem pointsGood (h:List ℚ) (hh:∀ v∈h,∃ i,p i=v) (start:Nat) :
 ∀ b∈obsFrom start h,GBar p b.1 := by
 induction h generalizing start with
 | nil=>simp [obsFrom]
 | cons x xs ih=>
   intro b hb;rcases List.mem_cons.mp hb with rfl|hm
   · exact ⟨hh x List.mem_cons_self,hh x List.mem_cons_self⟩
   · exact ih (fun v hv=>hh v (List.mem_cons_of_mem _ hv)) _ b hm

/-- 从逐笔成交表验证叶子条件：相同的连续报价可被合并，活动尾不算已封口段；
每个实际封口段的低高端在原价表内且严格不相等。 -/
theorem tickLeaves (hp:StrictMono p) (h:List ℚ) (hg:∀ v∈h,∃ i,p i=v) :
 ∀ a∈(closedTicks h).items,∃ i j:Fin G,i<j ∧ a.range.lo≤p i ∧ p j≤a.range.hi := by
 intro a ha
 obtain ⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,lt⟩:=obsGood p _ (pointsGood p h hg 0) a ha
 exact ⟨i,j,hp.lt_iff_lt.mp (by rwa [hi,hj]),hi.ge,hj.le⟩

theorem tickDepth {k:Nat} (hp:StrictMono p) {history:List ℚ}
 (hg:∀ v∈history,∃ i,p i=v) {top:Stage ℚ}
 (tower:Through k (Stage.bottom (closedTicks history)) top) (ne:top.items≠[]) :
 2^(k+1)≤G ∧ k+1≤G.log2 :=
 positive_leaf_bound hp tower (tickLeaves p hp history hg) ne
#print axioms tickLeaves
#print axioms tickDepth
end R2.GridDepth
