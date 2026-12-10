import ScoreMs
import Depth
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower
namespace R2.CanonDeep
def aff (e:E) (he:e.1<e.2) : OrderEmb ℚ ℚ := ⟨pt e, up_le he⟩
theorem mapseg (e v:E) (he:e.1<e.2) (i h:Nat) :
   Seg.mapEmb (aff e he) (seg v i h) = seg (pt e v.1,pt e v.2) i h := by
  simp only [Seg.mapEmb,mapBarEmb,seg,orient,aff,up_min he,up_max he,up_lt he]
theorem stampSeg (v:E) (k h r:Nat) :
   ms k h (seg v r 1) = seg v (k+r) h := by simp [ms,stamp,seg,Nat.add_assoc]
theorem revalue (e:E) (he:e.1<e.2) (ref:E) (k h:Nat) (v:E)
   (hp:∀ t:ℚ,pt e (pt ref t)=pt v t) :
   ((nine ref 0 1).map (Seg.mapEmb (aff e he))).map (ms k h) = nine v k h := by
  apply List.ext_getElem (by simp [nine])
  intro r h1 h2
  simp only [List.getElem_map,nine,vl_get,Nat.zero_add,mapseg,sub,hp,stampSeg]

theorem zeroRank (e:E) (hne:e.1≠e.2) (k h:Nat) (hh:0<h) (past:List Nat) :
   carryScore prm (nine e k h) past 0 9=some 2 := by
  change carryScore prm (nine e k h) [] 0 9=some 2
  rcases lt_or_gt_of_ne hne with he|he
  · have ht := revalue e he (0,10) k h e (fun t=>by simp [pt])
    rw [←ht,scoreMs _ _ hh,carryScore_mapEmb]
    decide +kernel
  · let u : E := (e.2,e.1)
    have ht := revalue u he (10,0) k h e (fun t=>by dsimp [pt,u];ring)
    rw [←ht,scoreMs _ _ hh,carryScore_mapEmb]
    decide +kernel
theorem wholeCell (pre post:List (Seg ℚ)) (e:E) (hne:e.1≠e.2) (src h k:Nat)
   (hh:0<h) (past:List Nat) :
   let upto:=pre++nine e src h
   let all:=upto++post
   let i:=pre.length
   let j:=i+9
   rule.rank k upto past i j=some 2 ∧ rule.confirmed k upto past i j=true ∧
   rule.rank k all past i j=some 2 ∧ rule.preferred k all past i j=true ∧
   rule.confirmed k all past i j=true ∧ winners rule k all past i=[j] := by
  dsimp only
  have hr : rule.rank k (pre++nine e src h) past pre.length (pre.length+9)=some 2 := by
    change carryScore prm (pre++nine e src h) past (pre.length+0) (pre.length+9)=some 2
    rw [scorePre,zeroRank _ hne _ _ hh]
  have hc : rule.confirmed k (pre++nine e src h) past pre.length (pre.length+9)=true := by
    change (carryScore prm (pre++nine e src h) past pre.length (pre.length+9) == some 2 || _) = true
    change carryScore prm (pre++nine e src h) past pre.length (pre.length+9)=some 2 at hr
    rw [hr]; rfl
  have hl := carryNine_stable prm k (pre++nine e src h) ((pre++nine e src h)++post) past _ _ hc ⟨post,rfl⟩
  have hr2 := hl.2.2.1.trans hr
  have pref:=hl.2.2.2.1
  refine ⟨hr,hc,hr2,pref,hl.2.2.2.2,?_⟩
  let xs:=(pre++nine e src h)++post
  let i:=pre.length
  let j:=pre.length+9
  have mem : (j,2)∈rule.ends k xs past i := ranked_mem rule (by dsimp [i,j];omega)
      (by dsimp [xs,j];simp [nine]) hr2
  have winner : j∈winners rule k xs past i := List.mem_map.mpr ⟨(j,2), List.mem_filter.mpr ⟨mem,pref⟩,rfl⟩
  have H:=carry_det k xs past i (List.ne_nil_of_mem mem)
  have HH : (winners rule k xs past i).length=1 := by simpa only [winners,List.length_map] using H
  rcases List.length_eq_one_iff.mp HH with ⟨a,ha⟩
  rw [ha] at winner
  exact ha.trans (congrArg (fun x=>[x]) (List.mem_singleton.mp winner).symm)
#print axioms wholeCell
end R2.CanonDeep
