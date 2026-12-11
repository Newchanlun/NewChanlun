import TopCandidate
namespace Chan.Exec
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Base Chan.Defs.Path Chan.Proofs.CanonicalTower ChanLab.Tower
universe u
variable {P:Type u} [LinearOrder P]
theorem execMachine_refines (c : ExecConfig.{u}) :
    Refines (execMachine (P := P) c) (batchSnapshot c) := by
 intro h
 let p:=(penMachine c.policy c.pen).run h
 have hf:= (pRun c.policy c.pen h).1
 have hk:= (fRun c.policy h).1
 have h1:=klineMachine_refines (P:=P) c.policy h
 have h2:=fractalMachine_refines (P:=P) c.policy h
 have h3:=penMachine_refines (P:=P) c.policy c.pen h
 change Snapshot.mk p.fractal.kline.read p.fractal.read (p.read c.pen) _ _ _=_
 have merged:p.fractal.kline.read=klineNormalize c.policy h:=by rw [show p.fractal=(fractalMachine c.policy).run h from hf,hk];exact h1
 have frac:p.fractal.read=scanLocalFractals (klineNormalize c.policy h):=by rw [show p.fractal=(fractalMachine c.policy).run h from hf];exact h2
 have pens:p.read c.pen=parsePens c.pen.rule (klineNormalize c.policy h) c.pen.tie:=h3
 change Snapshot.mk p.fractal.kline.read p.fractal.read (p.read c.pen) (segmentTrace c.seg (p.read c.pen) c.start) (parseSegments c.seg (p.read c.pen) c.start) (execTower c.rule c.dir (parseSegments c.seg (p.read c.pen) c.start))=_
 simp only [batchSnapshot,merged,frac,pens]
theorem walkEq (r:BlockRule.{u}) (k:Nat) (xs:List (Seg P)) (fuel:Nat) (past:List Nat) (i:Nat)
 (enough:xs.length-i≤fuel):
 ruleWalk r k xs fuel past i=walkRow r k xs past i:=by
 induction fuel generalizing past i with
 | zero=>
   rw [ruleWalk,walkRow];split
   · rename_i j eq;obtain ⟨_,hm⟩:=winner_mem r k xs eq;have:=mem_ends r k xs hm;omega
   · rfl
 | succ fuel ih=>
   rw [ruleWalk,walkRow];change (match winners r k xs past i with|[j]=>j::ruleWalk r k xs fuel (i::past) j|_=>[]) = _
   split <;> rename_i eq
   · rw [eq];congr 1;obtain ⟨_,hm⟩:=winner_mem r k xs eq;have:=mem_ends r k xs hm;apply ih;omega
   · split
     · rename_i j hj;exact False.elim (eq j hj)
     · rfl
theorem towerGoEq (r:BlockRule.{u}) (dir:CoarseDirPolicy) (fuel k:Nat) (s:Stage P):
 execTowerFrom r dir fuel k s=canonicalCutsGo r dir k s fuel:=by
 induction fuel generalizing k s with
 | zero=>rfl
 | succ f ih=>
  rw [execTowerFrom,canonicalCutsGo];rw [ruleRow,walkEq r k s.items (s.items.length+1) [] 0 (by omega)]
  cases h:walkRow r k s.items [] 0 with
  | nil=>rfl
  | cons j js=>
   simp only [List.length_cons, Nat.not_lt.mpr (show 2≤js.length+1+1 by omega),ite_false]
   simp only [List.getD_eq_getElem?_getD]
   split <;> simp_all
theorem towerCuts (r:BlockRule.{u}) (dir:CoarseDirPolicy) (base:AltSeq P) (hd:DeterministicRule r) (hm:MinThree r):
 execTower r dir base=canonicalCuts r dir base:=by
 rw [execTower,towerGoEq,canonicalCuts]
 apply canonicalCutsGo_fuel_indep (n:=base.items.length) hd hm
 · constructor <;> simp [Stage.bottom,List.pairwise_lt_range];omega
 · simp [Stage.bottom]
 · rfl
#print axioms execMachine_refines
#print axioms towerCuts
end Chan.Exec
