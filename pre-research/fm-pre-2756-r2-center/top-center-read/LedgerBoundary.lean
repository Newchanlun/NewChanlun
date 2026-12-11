import TopStage
namespace Chan.Exec
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Signal Chan.Defs.Level
universe u
variable {P:Type u} [LinearOrder P]
theorem beyond {r:BlockRule.{u}} {dir:CoarseDirPolicy} {base:AltSeq P} (t:LevelTower r dir base)
 (rows:List (LevelView P)) (top:Stage P) (ev:t.stages?=some (rows,top)) (k:Nat) (out:rows.length<k):
 selected t k=none:=by simp only [selected,ev,Option.bind_some,pick,beq_iff_eq,show k≠rows.length by omega,ite_false];exact List.getElem?_eq_none out.le
/-- 即便提供任意诚实的依类型认证器，也不能从缺层造出该层分解。 -/
theorem noLedgerOffStage {r:BlockRule.{u}} {dir:CoarseDirPolicy} {base:AltSeq P} (t:LevelTower r dir base)
 (k:Nat) (miss:selected t k=none)
 (cert:(xs:List (Seg P))→(marks:List Nat)→Option (StageLedger r k xs marks)):
 Decomposition.ofTowerStage? t k cert=none:=by
 unfold Decomposition.ofTowerStage?;split
 · rfl
 · rename_i rows top ev
   unfold selected at miss
   rw [ev] at miss
   change (if k==rows.length then some (top,[0]) else rows[k]?)=none at miss
   split
   · rfl
   · rename_i st marks got;rw [miss] at got;contradiction
#print axioms noLedgerOffStage
end Chan.Exec
