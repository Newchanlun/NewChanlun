import TowerCodec
import Chan.Defs.Signal.Phase
namespace Chan.Exec
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal Chan.Proofs.CanonicalTower ChanLab.Tower
universe u
variable {P:Type u} [LinearOrder P]
abbrev LevelView (P:Type u) [LinearOrder P]:=Stage P × List Nat
def pick (depth:Nat) (x:List (LevelView P)×Stage P):Option (LevelView P):=
 if depth==x.1.length then some (x.2,[0]) else x.1[depth]?
def selected {r:BlockRule.{u}} {dir:CoarseDirPolicy} {b:AltSeq P} (t:LevelTower r dir b) (d:Nat):=t.stages?.bind (pick d)
/-- 原诊断机只持有切点；按主线 realize / ofTowerStage? 回读真实层。外层 none=切点不可还原；
内层 none=层不存在。顶层有实际段表，局部切点是 [0]。 -/
def execStage (c:ExecConfig.{u}) (h:List (Bar P)) (depth:Nat):Option (Option (LevelView P)):=
 let s:=(execMachine c).eval h
 (realize c.dir (Stage.bottom s.base) s.cuts).map (pick depth)
theorem execStage_eq (c:ExecConfig.{u}) (h:List (Bar P)) (k:Nat) (hd:DeterministicRule c.rule) (hm:MinThree c.rule)
 (t:LevelTower c.rule c.dir (batchSnapshot c h).base) (can:IsLocalCanonical t=true):
 execStage c h k=some (selected t k):=by
 have ct:=localCanonical_cuts_eq_canonicalCuts hd hm t can
 have rows:(batchSnapshot c h).cuts=t.cuts:=(towerCuts _ _ _ hd hm).trans ct.symm
 simp only [execStage,execMachine_refines c h,rows,selected]
 change t.stages?.map (pick k)=some (t.stages?.bind (pick k))
 cases ht:t.stages? with
 | none=>have hf:=t.realized;change t.stages?.isSome=true at hf;rw [ht] at hf;contradiction
 | some p=>rfl
/-- 有账本时，把同一层直接喂给主线消费者；不据窗口伪造 Finished 或手填完整的中心表。 -/
def execDecomposition? (c:ExecConfig.{u}) (h:List (Bar P)) (k:Nat)
 (cert:(xs:List (Seg P))→(marks:List Nat)→Option (StageLedger c.rule k xs marks)):Option (Decomposition P):=
 (execLevelTower? c h).bind (fun t=>Decomposition.ofTowerStage? t k cert)
theorem certBridge (c:ExecConfig.{u}) (h:List (Bar P)) (k:Nat)
 (cert:(xs:List (Seg P))→(marks:List Nat)→Option (StageLedger c.rule k xs marks))
 (t:LevelTower c.rule c.dir ((execMachine c).eval h).base) (can:IsLocalCanonical t=true)
 (hd:DeterministicRule c.rule) (hm:MinThree c.rule):
 execDecomposition? c h k cert=Decomposition.ofTowerStage? t k cert:=by
 have ht:=localCanonical_cuts_eq_canonicalCuts hd hm t can
 have rows:((execMachine c).eval h).cuts=t.cuts:=(towerCuts _ _ _ hd hm).trans ht.symm
 unfold execDecomposition? execLevelTower?;dsimp only;rw [rows,towerRound];rfl
#print axioms execStage_eq
#print axioms certBridge
end Chan.Exec
