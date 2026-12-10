import StageMap
import Chan.Proofs.SymmetryBasics
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Path Chan.Defs.Order Chan.Defs.Center
open Chan.Proofs.InterfaceLaws Chan.Proofs.TrendTypeBasics Chan.Proofs.SymmetryBasics R2.CanonDeep
namespace R2.BoundedStream
set_option backward.isDefEq.respectTransparency false
variable (f:OrderEmb ℚ ℚ)
/-- 使用主线 mapSeg_seedBounds；与 CleanSplitBase.canSeedCenter_mapEmb 同一现行命题。 -/
theorem seedMap (xs:List (Seg ℚ)) (k:Nat) :
 CanSeedCenter (xs.map (Seg.mapEmb f)) k=CanSeedCenter xs k := by
  unfold CanSeedCenter
  simp only [List.getElem?_map]
  cases xs[k]? with
  | none=>rfl
  | some a=>
    cases xs[k+1]? with
    | none=>rfl
    | some b=>
      cases xs[k+2]? with
      | none=>rfl
      | some c=>simp only [Option.map_some,mapSeg_seedBounds];exact decide_eq_decide.mpr (f.le_iff _ _)
def fm {xs:List (Seg ℚ)} (b:Finished xs) : Finished (xs.map (Seg.mapEmb f)) where
 first:=b.first
 stop:=b.stop
 bounded:=by simpa using b.bounded
 centers:=b.centers.map (centerMapEmb f)
 inside:=by
   intro z hz;obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hz
   obtain ⟨a,b0,eq⟩:=b.inside c hc
   simpa [centerMapEmb_start,centerMapEmb_stop,extract_map,eq,centerMapEmb_cover] using And.intro a b0
 ordered:=by simpa [List.pairwise_map,centerMapEmb_start,centerMapEmb_stop] using b.ordered
 accounted:=by
   intro i hi lo up hz;rw [seedMap] at hz
   simpa only [List.any_map,Function.comp_def,centerMapEmb_start,centerMapEmb_stop] using b.accounted i hi lo up hz
private theorem zipped (a b:List (Center ℚ)) :
 (a.map (centerMapEmb f)).zip (b.map (centerMapEmb f)) =
   (a.zip b).map (fun p=>(centerMapEmb f p.1,centerMapEmb f p.2)) := by
 induction a generalizing b with
 | nil=>simp
 | cons x xs ih=>cases b <;> simp [ih]
private def klist (l:List (Center ℚ)) : Option TrendKind :=
 match l with
 | []=>none | [_]=>some .consolidation
 | _::_::_=>
   let ps:=l.zip l.tail
   if ps.all (fun p=>decide (gapUp p.1.zZone.hull p.2.zZone.hull)) then some .uptrend
   else if ps.all (fun p=>decide (gapDown p.1.zZone.hull p.2.zZone.hull)) then some .downtrend else none
private theorem km (l : List (Center ℚ)) : klist (l.map (centerMapEmb f))=klist l := by
 cases l with
 | nil=>rfl
 | cons a l=>
   cases l with
   | nil=>rfl
   | cons b l=>
     have h := zipped f (a::b::l) (b::l)
     simp only [List.map_cons] at h
     simp only [List.map_cons,klist,List.tail_cons,h,List.all_map,Function.comp_def,
       zZone_mapEmb,coreHullMapEmb,mapBarEmb_gapUp]
private theorem klist_eq {xs : List (Seg ℚ)} (b:Finished xs) : classifyTrend b=klist b.centers := by
 cases b with
 | mk a t h cs h1 h2 h3 =>
   cases cs with
   | nil=>rfl
   | cons c cs=>cases cs <;> rfl
theorem classify {xs : List (Seg ℚ)} (b:Finished xs) :
 classifyTrend (fm f b)=classifyTrend b := (klist_eq _).trans ((km f b.centers).trans (klist_eq b).symm)
theorem trendSeg (s:Seg ℚ) : trendOf (s.mapEmb f)=trendOf s := by
 unfold trendOf;rw [Chan.Proofs.RealEndpoints.priceDir?_mapEmb]
theorem chain {xs : List (Seg ℚ)} {bs:List (Finished xs)} (h:IsClassifiedChain xs bs) :
 IsClassifiedChain (xs.map (Seg.mapEmb f)) (bs.map (fm f)) := by
 obtain ⟨ne,hd,last,ch,cl⟩:=h
 refine ⟨by simpa using ne,?_,?_,?_,?_⟩
 · simpa [List.head?_map,Option.map_map,Function.comp_def,fm] using hd
 · simpa [List.getLast?_map,Option.map_map,Function.comp_def,fm] using last
 · exact List.isChain_map_of_isChain (fm f) (fun a b h=>h) ch
 · intro v hv;obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hv
   simpa [classify] using cl b hb
theorem cert {s t:Stage ℚ} {r l:List Nat} (hc:CertifiedAt s t r l) :
 CertifiedAt (sm f s) (sm f t) r l := by
 obtain ⟨bs,ha,hc,hid,hcl,ht⟩:=hc
 refine ⟨bs.map (fm f),by rw [ascend,ha];rfl,chain f hc,?_,?_,?_⟩
 · change (bs.map (fm f)).map (fun b=>(b.first,b.stop))=_
   simpa only [List.map_map,Function.comp_def,fm] using hid
 · change (bs.map (fm f)).map classifyTrend=(t.items.map (Seg.mapEmb f)).map trendOf
   simpa only [List.map_map,Function.comp_def,classify,trendSeg] using hcl
 · intro v hv;obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hv;change classifyTrend (fm f b)=_ ∨ classifyTrend (fm f b)=_;rw [classify];exact ht b hb
theorem through {k:Nat} {s t:Stage ℚ} (h:Through k s t) :
 Through k (sm f s) (sm f t) := by
 induction h with
 | zero s=>exact Through.zero _
 | succ h _ ih=>obtain ⟨r,l,hh⟩:=h;exact Through.succ ⟨r,l,cert f hh⟩ ih
end R2.BoundedStream
