import Online
import Mathlib.Tactic.FinCases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Audit.Separation.Fm82ThirdPoints ChanLab.Tower
namespace Q6
def h : List ℚ := Q1Canonical.common.take 24
def b : AltSeq ℚ := ⟨legs h,by decide +kernel⟩
def marks : List Nat := [0,8,17,21]
def cz (i j:Nat)(ok:(window? b.items i j).isSome) := (window? b.items i j).get ok
def relevant := cz 17 21 (by decide +kernel)
def zone := relevant.core
def t0 : LevelTower Q1Canonical.r .firstSegment b :=
 ⟨⟨[⟨marks,by decide,by decide,by decide⟩],by decide⟩,by decide,by decide +kernel⟩
def rows : List (Nat × Nat × List (Center ℚ)) :=
 [(0,8,[cz 0 5 (by decide +kernel),cz 5 8 (by decide +kernel)]),
  (8,17,[cz 8 17 (by decide +kernel)]),(17,21,[relevant])]
def entry (i:Fin 3):Finished b.items where
 first:=rows[i.val].1
 stop:=rows[i.val].2.1
 centers:=rows[i.val].2.2
 bounded:=by fin_cases i <;> decide +kernel
 inside:=by fin_cases i <;> decide +kernel
 ordered:=by fin_cases i <;> decide +kernel
 accounted:=by fin_cases i <;> decide +kernel
def book:StageLedger Q1Canonical.r 0 b.items marks where
 validMarks:=by decide +kernel
 price:=fun _=>DirectedEndpoints.fromSeg _
 legal:=by decide +kernel
 completed:=List.ofFn entry
 aligned:=by decide +kernel
 centers:=rows.flatMap (fun v=>v.2.2)
 chronological:=by decide +kernel
 actual:=by decide +kernel
 respectsCuts:=by decide +kernel
 accounts:=by decide +kernel
 origin:=0
 originBounded:=by decide +kernel
def cert (ss:List (Seg ℚ))(m:List Nat):Option (StageLedger Q1Canonical.r 0 ss m) :=
 if es:ss=b.items then if em:m=marks then some (es ▸ em ▸ book) else none else none
def d := (Decomposition.ofTowerStage? t0 0 cert).get (by decide +kernel)
def win := (ForceWindow.ofDecomp? d 8 22 (some 3)).get (by decide +kernel)
def q : ForceRecipe := Q1Canonical.online true .endpointDiff
def spec := q.atWindow win
theorem observed :
 ValidDecomp t0=true ∧ IsLocalCanonical t0=true ∧
 Decomposition.ofTowerStage? t0 0 cert=some d ∧
 d.recent 0 d.steps.length=some relevant ∧ relevant.stop=21 ∧
 zone.lo=5 ∧ zone.hi=6 ∧
 win.earlier=⟨8,9,by decide⟩ ∧ win.later=⟨22,23,by decide⟩ ∧
 win.anchor=some (⟨17,21,by decide⟩,zone) ∧
 (d.steps[8]?.map Seg.dir)=some .up ∧ (d.steps[22]?.map Seg.dir)=some .up ∧
 h[22]?=some 8 ∧ h[23]?=some 13 ∧
 evalForce spec h .up .earlier=some (2/5) ∧ evalForce spec h .up .later=some (1/3) ∧
 forceWeaker .strict spec h .up=true := by
 refine ⟨by decide +kernel,by decide +kernel,(Option.some_get _).symm,?_⟩
 decide +kernel
end Q6
