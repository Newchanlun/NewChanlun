import RawFund
import SourceLimit
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal
namespace RawCover.Controls
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4096

def irregular : List (Tick ℚ) := [⟨2,7⟩,⟨8,7⟩,⟨20,10⟩,⟨30,10⟩,⟨60,6⟩,⟨70,8⟩]
def times (ss : List (Seg ℚ)) := ss.map fun s => (s.source.first,s.source.last,s.range.lo,s.range.hi)
theorem plateauAndGap :
    times (tickBase.build ⟨irregular,by decide⟩).seq.items =
      [(2,30,7,10),(30,60,6,10),(60,70,6,8)] ∧
    times (closedBase irregular (by unfold Increasing; decide)).items = [(2,30,7,10),(30,60,6,10)] ∧
    irregular.map Tick.time = [2,8,20,30,60,70] ∧
    (tickBase.build ⟨([⟨2,7⟩,⟨8,7⟩] : List (Tick ℚ)),by decide⟩).seq.items = [] := by decide +kernel

def rawBars : List (Bar ℚ) := [⟨1,2,by decide⟩,⟨0,3,by decide⟩,⟨3,4,by decide⟩,⟨1,2,by decide⟩]
theorem barControl :
    rawBars[1]?.map Bar.lo = some 0 ∧
    times ((klineOverlapBase ⟨.up⟩).build rawBars).seq.items =
      [(0,2,1,4),(2,3,1,4)] := by decide +kernel

-- 精确复用原审的 tape、抽样读取器和同一笔触沿，不偷换成三条已审行情之一。
def fullTicks : List (Tick ℚ) := SourceLimit.tape.zipIdx.map fun (p,i) => ⟨i,p⟩
theorem clockOK : Increasing fullTicks := by unfold Increasing; decide +kernel
theorem sameBase : closedBase fullTicks clockOK = Fund7a.base SourceLimit.tape := by decide +kernel
def rawTower : LocalCanonicalDecomp Fund7a.rule .firstSegment (closedBase fullTicks clockOK) :=
  sameBase.symm ▸ Fund7a.tower SourceLimit.tape
def account := Decomposition.ofTowerStage? rawTower.val 1 (Fund7a.certify 1)
theorem accountOK : account.isSome := by decide +kernel
def fullD := account.get accountOK

def readout (d : Decomposition ℚ) :=
  (d.steps[7]?.map fun s => (s.source.first,s.source.last,s.entry,s.exit,s.range.lo,s.range.hi),
   (Fund7a.centerAt d 8).map Fund7a.zinfo,isThirdBuy d 8)
theorem sameTapeTwoReaders :
    fullTicks.length = 75 ∧ fullTicks[70]? = some ⟨70,11⟩ ∧
    readout SourceLimit.d = (some (63,73,25/2,58/5,58/5,25/2),some (0,7,10,11),true) ∧
    readout fullD = (some (63,73,25/2,58/5,11,25/2),some (0,8,10,11),false) := by
  decide +kernel

-- 实际使用全称定理而不让数值归约替它证明信号。
theorem rawExclusion : isThirdBuy fullD 8 = false := by
  let z := (fullD.recent fullD.origin 8).get (by decide +kernel)
  let b := fullD.steps[7]?.get (by decide +kernel)
  apply tickRulesOut clockOK rawTower (Option.some_get accountOK).symm
    (z:=z) (back:=b) (q:=⟨70,11⟩)
  · exact (Option.some_get _).symm
  · exact (Option.some_get _).symm
  · decide +kernel
  · unfold Inside; decide +kernel
  · decide +kernel

theorem actualSecondLayer :
    (Fund7a.read 2 (Fund7a.pre 83)).map (fun d => (d.depth,times d.steps)) =
      some (2,[(0,63,9,25/2)]) := by decide +kernel

#print axioms actualSecondLayer
#print axioms plateauAndGap
#print axioms barControl
#print axioms sameTapeTwoReaders
#print axioms rawExclusion
end RawCover.Controls
