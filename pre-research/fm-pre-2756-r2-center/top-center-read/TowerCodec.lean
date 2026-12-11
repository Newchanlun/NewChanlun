import CanonBridge
namespace Chan.Exec
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Base Chan.Proofs.CanonicalTower ChanLab.Tower
universe u
variable {P:Type u} [LinearOrder P]
def chain? (n:Nat) (marks:List Nat):Option (CutChain n):=
 if h:marks≠[] ∧ marks.IsChain (·<·) ∧ ∀i∈marks,i≤n then some ⟨marks,h.1,h.2.1,h.2.2⟩ else none
theorem chainRound {n:Nat} (r:CutChain n):chain? n r.marks=some r:=by
 unfold chain?;rw [dite_eq_left ⟨r.nonempty,r.increasing,r.bounded⟩]
theorem rowsRound {n:Nat} (rows:List (CutChain n)):(rows.map CutChain.marks).mapM (chain? n)=some rows:=by
 induction rows with
 | nil=>rfl
 | cons r l ih=>simp only [List.map_cons,List.mapM_cons,chainRound,ih];rfl
def tryTower (r:BlockRule.{u}) (dir:CoarseDirPolicy) (base:AltSeq P) (cuts:List (List Nat)):Option (LevelTower r dir base):=do
 let rows←cuts.mapM (chain? base.items.length)
 if n:∀p∈rows.zip rows.tail,∀j∈p.2.marks,j∈p.1.marks then
  if a:∀row∈rows,row.anchoredZero then
   if e:(realize dir (Stage.bottom base) (rows.map CutChain.marks)).isSome=true then
    some ⟨⟨rows,n⟩,a,e⟩ else none
  else none
 else none
theorem towerRound (r:BlockRule.{u}) (dir:CoarseDirPolicy) (base:AltSeq P) (t:LevelTower r dir base):
 tryTower r dir base t.cuts=some t:=by
 rcases t with ⟨⟨rows,n⟩,a,h⟩
 simp only [tryTower,LevelTower.cuts,rowsRound,bind,Option.bind];rw [dite_eq_left n,dite_eq_left a,dite_eq_left h]
def execLevelTower? (c:ExecConfig.{u}) (h:List (Order.Bar P)):Option (LevelTower c.rule c.dir ((execMachine c).eval h).base):=
 let B:=(execMachine c).eval h; tryTower c.rule c.dir B.base B.cuts
theorem snapshotCuts (c:ExecConfig.{u}) (h:List (Order.Bar P)):
 ((execMachine c).eval h).cuts=execTower c.rule c.dir ((execMachine c).eval h).base:=rfl
theorem execLevelTower_canonical (c:ExecConfig.{u}) (h:List (Order.Bar P)) (hd:DeterministicRule c.rule) (hm:MinThree c.rule):
 ∃t,execLevelTower? c h=some t ∧ IsLocalCanonical t=true ∧ t.cuts=((execMachine c).eval h).cuts:=by
 let b:=((execMachine c).eval h).base
 obtain ⟨t,ok,eq⟩:=canonicalCuts_exists_localCanonical (dir:=c.dir) hd hm b
 have cuts:t.cuts=((execMachine c).eval h).cuts:=eq.trans (towerCuts _ _ _ hd hm).symm
 exact ⟨t,by unfold execLevelTower?;dsimp only;rw [←cuts];exact towerRound ..,ok,cuts⟩
theorem execLevelTower_isSome (c:ExecConfig.{u}) (h:List (Order.Bar P)) (hd:DeterministicRule c.rule) (hm:MinThree c.rule):
 (execLevelTower? c h).isSome=true:=by obtain ⟨_,e,_,_⟩:=execLevelTower_canonical c h hd hm;rw [e];rfl
#print axioms execLevelTower_isSome
end Chan.Exec
