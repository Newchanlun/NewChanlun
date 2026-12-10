import Reclock
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Path Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Center
open ChanLab.Tower Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower
open R2.CanonDeep (rule prm seedEq)
namespace FinOF1.Tower
open FinOF1.Reclock
variable (f:ℕ ↪o ℕ)
theorem join (a b:Span) : stamp f (a.join b) = (stamp f a).join (stamp f b) := by
  simp [stamp,Span.join]
theorem foldJoin (t:List (Seg ℚ)) (a:Span) :
 (t.map (ms f)).foldl (fun s v=>s.join v.source) (stamp f a) =
 stamp f (t.foldl (fun s v=>s.join v.source) a) := by
 induction t generalizing a with
 | nil=>rfl
 | cons s t ih=>
   change (t.map (ms f)).foldl _ ((stamp f a).join (stamp f s.source)) = _
   rw [←join,ih];rfl
theorem coarsen (xs:List (Seg ℚ)) (i j:Nat) (d:CoarseDirPolicy) :
 BlockRule.coarsen (xs.map (ms f)) i j d = (BlockRule.coarsen xs i j d).map (ms f) := by
 unfold BlockRule.coarsen; simp only [List.length_map,extract_map]
 split <;> try rfl
 rcases hs:xs.extract i j with _|⟨a,t⟩ <;> try rfl
 simp only [List.map_cons,Option.map_some, List.map_map,Function.comp_def]
 have hl : ((ms f a :: t.map (ms f)).getLast (by simp)).exit =
    ((a :: t).getLast (by simp)).exit := by
   change (((a::t).map (ms f)).getLast _).exit = _
   rw [List.getLast_map];rfl
 have hf := foldJoin f t a.source
 have hv : (ms f a).source = stamp f a.source := rfl
 simp only [hl,hv,hf];rfl 
def alt (b : AltSeq ℚ) : AltSeq ℚ :=
 ⟨b.items.map (ms f),List.isChain_map_of_isChain (ms f) (fun _ _ h=>h) b.alternating⟩
def sm (s:Stage ℚ) : Stage ℚ := ⟨s.items.map (ms f),s.raw⟩
@[simp] theorem smraw (s:Stage ℚ) : (sm f s).raw=s.raw := rfl
theorem bottom (b:AltSeq ℚ) : Stage.bottom (alt f b)=sm f (Stage.bottom b) := by
 simp [sm, Stage.bottom, alt]
theorem acrossList (xs:List (Seg ℚ)) (dir:CoarseDirPolicy) (l:List (Nat×Nat)) :
  (l.mapM (m:=Option) (fun p=>BlockRule.coarsen (xs.map (ms f)) p.1 p.2 dir)) =
  (l.mapM (m:=Option) (fun p=>BlockRule.coarsen xs p.1 p.2 dir)).map (List.map (ms f)) := by
 induction l with
 | nil=>rfl
 | cons a l ih=>
   simp only [List.mapM_cons,ih]; rw [coarsen]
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
 rule.ends k (xs.map (ms f)) past i=rule.ends k xs past i := by
 simp [BlockRule.ends,rule,carryNineRule,scoreMs]
theorem prefMap (k:Nat) (xs:List (Seg ℚ)) (past:List Nat) (i j:Nat) :
 rule.preferred k (xs.map (ms f)) past i j=rule.preferred k xs past i j := by
 unfold BlockRule.preferred
 rw [endsMap]; simp [rule,carryNineRule,scoreMs]
theorem wins (k:Nat) (xs:List (Seg ℚ)) (past:List Nat) (i:Nat) :
 winners rule k (xs.map (ms f)) past i=winners rule k xs past i := by
 simp [winners,endsMap,prefMap]
theorem confMap (k:Nat) (xs:List (Seg ℚ)) (past:List Nat) (i j:Nat) :
 rule.confirmed k (xs.map (ms f)) past i j=rule.confirmed k xs past i j := by
 simp [rule,carryNineRule,scoreMs,atCarryCap,seedEq,seedMs,winMs,classMs]
theorem walk (k:Nat) (xs:List (Seg ℚ)) (past:List Nat) (i:Nat) :
 confirmedWalk rule k (xs.map (ms f)) past i=confirmedWalk rule k xs past i := by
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
 confirmedCuts rule .firstSegment (alt f b)=confirmedCuts rule .firstSegment b := by
 unfold confirmedCuts;rw [bottom,cutsGo];simp [alt]
end FinOF1.Tower
