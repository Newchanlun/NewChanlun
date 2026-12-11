import LockedRead
namespace Chan.Exec
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path Chan.Proofs.CanonicalTower ChanLab.Tower
universe u
variable {P:Type u} [LinearOrder P]
theorem execTower_eq_localCanonical (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P)
    (hd : DeterministicRule r) (hm : MinThree r) :
    ∃ t : LocalCanonicalDecomp r dir base, t.val.cuts = execTower r dir base := by
 obtain ⟨t,_⟩:=localCanonical_exists_unique (base:=base) (dir:=dir) hd (hm (A:=P))
 exact ⟨t,(localCanonical_cuts_eq_canonicalCuts hd hm t.val t.property.2).trans (towerCuts r dir base hd hm).symm⟩
theorem execMachine_cuts_canonical (c : ExecConfig.{u}) (hd : DeterministicRule c.rule)
    (hm : Chan.Proofs.CanonicalTower.MinThree c.rule) (h : History (Bar P)) :
    ∃ t : LocalCanonicalDecomp c.rule c.dir (batchSnapshot c h).base,
      t.val.cuts = ((execMachine (P := P) c).eval h).cuts := by
 rw [execMachine_refines c h]
 exact execTower_eq_localCanonical c.rule c.dir _ hd hm
/-- 可执行认证的产物实际是合法且局部规范的主线塔，不止 isSome。 -/
theorem validDecoded (c:ExecConfig.{u}) (h:List (Bar P)) (hd:DeterministicRule c.rule) (hm:MinThree c.rule):
 ∃t:LocalCanonicalDecomp c.rule c.dir ((execMachine c).eval h).base, execLevelTower? c h=some t.val:=by
 obtain ⟨t,e⟩:=execTower_eq_localCanonical c.rule c.dir ((execMachine c).eval h).base hd hm
 refine ⟨t,?_⟩
 have ct:((execMachine c).eval h).cuts=t.val.cuts:=e.symm
 unfold execLevelTower?;dsimp only;rw [ct,towerRound]
#print axioms execMachine_cuts_canonical
#print axioms validDecoded
end Chan.Exec
