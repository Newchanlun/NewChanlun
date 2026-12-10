module
public import TowerExit.Alignment
public import Chan.Audit.Separation.Fm80Decomp

/-! 真实正深度反例：离开段跌到 0 再回到 4；正式三卖并不要求实际出口是最低价。-/
@[expose] public section
namespace R2.TowerExit.Case
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.RealEndpoints

def prices : List Int := [10,20,10,20,10,20,10,20,10,20,0,20,4,8,3,7]
def base : AltSeq Int := ((klineOverlapBase (P:=Int) ⟨.up⟩).build (prices.map fun p => ⟨p,p,le_rfl⟩)).seq
def row : CutChain base.items.length := ⟨[0,3,6,9,12,15], by decide, by decide, by decide⟩
def tower : LevelTower Chan.Audit.Separation.Fm80Decomp.rule .firstSegment base := ⟨⟨[row], by decide⟩, by decide, by decide⟩
def readout := Decomposition.ofTowerStage? tower 1 Chan.Audit.Separation.Fm80Decomp.certifyTop
def d := readout.get (by decide +kernel)

theorem sell_strict_without_min :
    TrueJoined base.items ∧ ValidDecomp tower = true ∧ readout = some d ∧
    (d.recent d.origin 5).map (fun z => (z.start,z.stop,z.core.lo,z.core.hi)) = some (0,4,10,20) ∧
    d.steps[3]?.map (fun s => (s.entry,s.exit,s.range.lo,s.range.hi)) = some (20,4,0,20) ∧
    d.steps[4]?.map (fun s => (s.entry,s.exit,s.range.lo,s.range.hi)) = some (4,7,3,8) ∧
    isThirdSell d 5 = true ∧ (d.recent d.origin 5).any (fun z => firstExit z .down 4) = true := by
  change base.items.IsChain _ ∧ _
  refine ⟨by decide +kernel, by decide +kernel, (Option.some_get _).symm, ?_⟩
  decide +kernel
end R2.TowerExit.Case
#print axioms R2.TowerExit.Case.sell_strict_without_min
