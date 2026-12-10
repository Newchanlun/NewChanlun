import Ranks
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Path Chan.Defs.Limits Chan.Defs.Order
open Chan.Proofs.InterfaceLaws ChanLab.Tower
open Scratch.WF1M9RevLive R2.CanonDeep R2.StreamDepth
namespace R2.GridRealization
def repr (f:OrderEmb ℚ ℚ) (e:E) : E := (f.apply e.1,f.apply e.2)
theorem monoE (f:OrderEmb ℚ ℚ) : StrictMono f.apply := fun _ _ h=>(emb_lt_iff f _ _).2 h
@[simp] theorem orient_repr (f:OrderEmb ℚ ℚ) (e:E) : orient (repr f e)=orient e := by
 simp [repr,orient,emb_lt_iff]
theorem seg_repr (f:OrderEmb ℚ ℚ) (e:E) (i h:Nat) :
 seg (repr f e) i h=(seg e i h).mapEmb f := by
 cases e with
 | mk a b =>
   simp [seg,orient,repr,Seg.mapEmb,mapBarEmb,emb_lt_iff,
      (monoE f).monotone.map_min,(monoE f).monotone.map_max]
def path (f:OrderEmb ℚ ℚ) : InfPath ℚ := fun i=>f.apply (UniversalStream.x i)
theorem baseMap (f:OrderEmb ℚ ℚ) (n:Nat) :
 closedTicks (prefixOf (path f) n) = (UniversalStream.base n).mapEmb f := by
 apply (show ∀ a b:AltSeq ℚ,a.items=b.items→a=b from by intro a b;cases a;cases b;simp)
 match n with
 | 0=>rfl
 | 1=>rfl
 | m+2=>
   let w:=UniversalStream.edge 0
   have hw : ∀ n,Strict (fun i=>repr f (w i)) n:=fun n i hi eq=>
     (UniversalStream.strict 0 n i hi) ((monoE f).injective eq)
   have hs : ∀ n,Seam (fun i=>repr f (w i)) n:=by
     intro n i hi;obtain ⟨he,hd⟩:=UniversalStream.seam 0 n i hi
     exact ⟨congrArg f.apply he,by simpa using hd⟩
   change (closedTicks (prefixOf (prices (fun i=>repr f (w i))) (m+2))).items=_
   rw [ticks_path _ hw hs m]
   change items _ m 1=(UniversalStream.base (m+2)).items.map _
   rw [UniversalStream.units]
   apply List.ext_getElem (by simp [items])
   intro i hi hi';simp [items,seg_repr,w]

/-- 在任一指定 G 档等距有理价盘上，给出同一默认封口规则的 k＋1 次全覆盖真趋势升层。
读数器、底层段数、顶层原笔切点以及块的局部切点都来自同一条有时序的历史。 -/
theorem gridRealizes (k G:Nat) (a δ:ℚ) (hd:0<δ) (hg:9^(k+1)+2≤G) :
 ∃ h:History ℚ, h.length=9^(k+1)+2 ∧
   (∀ q∈h,∃ i:Fin G,q=a+δ*(i.val:ℚ)) ∧
   (closedTicks h).items.length=9^(k+1) ∧
   reader.val.confirmedOn k h=[(0,9^(k+1))] ∧
   ∃ s t:Stage ℚ,Through k (Stage.bottom (closedTicks h)) s ∧
     CertifiedAt s t (marks 1 (width k)) (marks 1 9) ∧
     ∃ b:Finished s.items,b.first=0 ∧ b.stop=9 ∧
       s.raw[b.first]?=some 0 ∧ s.raw[b.stop]?=some (9^(k+1)) ∧
       classifyTrend b=some .uptrend := by
 let n:=clock k 1
 let old:=prefixOf UniversalStream.x n
 have len:old.length=9^(k+1)+2:=by simp [old,prefixOf,n,clock,width]
 have card:old.toFinset.card≤G:=le_trans (List.toFinset_card_le old) (len ▸ hg)
 obtain ⟨f,grid⟩:=fit old G card a δ hd
 refine ⟨prefixOf (path f) n,by simp [prefixOf,n,clock,width],?_,?_,?_,?_⟩
 · intro q hq
   obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hq
   exact grid _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
 · rw [baseMap]
   simpa [AltSeq.mapEmb,n,clock,width] using UniversalStream.temporalCount n
 · change pairs (((confirmedCuts rule .firstSegment (closedTicks (prefixOf (path f) n)))[k]?).getD [])=_
   rw [baseMap,BoundedStream.cuts]
   change reader.val.confirmedOn k (prefixOf UniversalStream.x (clock k 1))=_
   rw [UniversalStream.readsAt k 1 (by decide)]
   simp [vlist,List.ofFn_succ,width]
 · obtain ⟨th,ce,lab⟩:=UniversalStream.labelsAt k 1 (by decide)
   refine ⟨_,_,?_,BoundedStream.cert f ce,?_⟩
   · rw [baseMap,BoundedStream.bottom];exact BoundedStream.through f th
   · obtain ⟨b,bf,bt,br,be,cl⟩:=lab 0 (by decide)
     exact ⟨BoundedStream.fm f b,by change b.first=0;simpa using bf,by change b.stop=9;simpa using bt,
       by change (st (UniversalStream.edge k) (9*1) (9^k)).raw[b.first]?=some 0;simpa [idAt] using br,
       by change (st (UniversalStream.edge k) (9*1) (9^k)).raw[b.stop]?=some _;simpa [idAt,width] using be,
       (BoundedStream.classify f b).trans (by simpa using cl)⟩

#print axioms gridRealizes
end R2.GridRealization
