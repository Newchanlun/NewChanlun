import Chart
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Path Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Center
open ChanLab.Tower Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower R2.CanonDeep
namespace R2.BoundedStream
variable (f:OrderEmb ℚ ℚ)
def sm (s:Stage ℚ) : Stage ℚ := ⟨s.items.map (Seg.mapEmb f),s.raw⟩
@[simp] theorem smraw (s:Stage ℚ) : (sm f s).raw=s.raw := rfl
theorem bottom (b:AltSeq ℚ) : Stage.bottom (b.mapEmb f)=sm f (Stage.bottom b) := by
 simp [sm, Stage.bottom, AltSeq.mapEmb]
theorem acrossList (xs:List (Seg ℚ)) (dir:CoarseDirPolicy) (l:List (Nat×Nat)) :
  (l.mapM (m:=Option) (fun p=>BlockRule.coarsen (xs.map (Seg.mapEmb f)) p.1 p.2 dir)) =
  (l.mapM (m:=Option) (fun p=>BlockRule.coarsen xs p.1 p.2 dir)).map (List.map (Seg.mapEmb f)) := by
 induction l with
 | nil=>rfl
 | cons a l ih=>
   simp only [List.mapM_cons,ih]; rw [coarsen_mapEmb]
   cases BlockRule.coarsen xs a.1 a.2 dir <;> cases l.mapM (m:=Option) (fun p=>BlockRule.coarsen xs p.1 p.2 dir) <;> rfl
theorem ascend (s:Stage ℚ) (dir:CoarseDirPolicy) (raw:List Nat) :
  (sm f s).ascend dir raw=(s.ascend dir raw).map (fun z=>(z.1,sm f z.2)) := by
 cases s with
 | mk xs r =>
   unfold sm
   unfold Stage.ascend
   dsimp (config := {instances := true}) only
   split
   · rfl
   · rw [acrossList];let lc:=raw.map (fun j=>r.idxOf j)
     cases hh:(lc.zip lc.tail).mapM (m:=Option) (fun p=>BlockRule.coarsen xs p.1 p.2 dir) <;> rfl
theorem endsMap (k:Nat) (xs:List (Seg ℚ)) (past:List Nat) (i:Nat) :
 rule.ends k (xs.map (Seg.mapEmb f)) past i=rule.ends k xs past i := by
 simp [BlockRule.ends,rule,carryNineRule,carryScore_mapEmb]
theorem prefMap (k:Nat) (xs:List (Seg ℚ)) (past:List Nat) (i j:Nat) :
 rule.preferred k (xs.map (Seg.mapEmb f)) past i j=rule.preferred k xs past i j := by
 unfold BlockRule.preferred
 rw [endsMap]; simp [rule,carryNineRule,carryScore_mapEmb]
theorem wins (k:Nat) (xs:List (Seg ℚ)) (past:List Nat) (i:Nat) :
 winners rule k (xs.map (Seg.mapEmb f)) past i=winners rule k xs past i := by
 simp [winners,endsMap,prefMap]
theorem confMap (k:Nat) (xs:List (Seg ℚ)) (past:List Nat) (i j:Nat) :
 rule.confirmed k (xs.map (Seg.mapEmb f)) past i j=rule.confirmed k xs past i j := by
 simp [rule,carryNineRule,carryScore_mapEmb,atCarryCap_mapEmb,carryClass_mapEmb]
theorem walk (k:Nat) (xs:List (Seg ℚ)) (past:List Nat) (i:Nat) :
 confirmedWalk rule k (xs.map (Seg.mapEmb f)) past i=confirmedWalk rule k xs past i := by
 rw [confirmedWalk, confirmedWalk, wins]
 generalize hw : winners rule k xs past i = w
 cases w with
 | nil=>rfl
 | cons j l=>
   cases l with
   | cons b l=>rfl
   | nil=>
     simp only [confMap]
     split
     · congr 1
       exact walk k xs (i::past) j
     · rfl
termination_by xs.length-i
decreasing_by
  obtain ⟨_,hm⟩:=winner_mem rule k xs hw
  obtain ⟨_,_,_⟩:=mem_ends rule k xs hm
  omega
theorem cutsGo (dir:CoarseDirPolicy) (k:Nat) (s:Stage ℚ) (fuel:Nat) :
 confirmedCutsGo rule dir k (sm f s) fuel=confirmedCutsGo rule dir k s fuel := by
 induction fuel generalizing k s with
 | zero=>rfl
 | succ n ih=>
   rw [confirmedCutsGo,confirmedCutsGo]
   change (match confirmedRow rule k (s.items.map _) with | []=>_ | _::_=>_) = _
   simp only [confirmedRow,walk]
   cases confirmedWalk rule k s.items [] 0 with
   | nil=>rfl
   | cons j js=>
     simp only [ascend,smraw]
     generalize s.ascend dir _=a
     cases a with
     | none=>rfl
     | some v=>simp [ih]
theorem cuts (b:AltSeq ℚ) :
 confirmedCuts rule .firstSegment (b.mapEmb f)=confirmedCuts rule .firstSegment b := by
 unfold confirmedCuts;rw [bottom,cutsGo];simp [AltSeq.mapEmb]
end R2.BoundedStream
