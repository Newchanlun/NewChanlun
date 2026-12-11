import SectorIndex.Examples
import ChanLab.Proved.Fin.Expiry.KlineTowerWitness
namespace R2.SectorIndex
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Base
open Chan.Proofs.SymmetryBasics Chan.Proofs.InterfaceLaws ChanLab.Tower ChanLab.Signal Chan.Proofs.CanonicalTower
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
/-- 原始点 K 的另一份独立非空消费。返回真实总段数、全塔规范切点及实际升层的源跨度。 -/
def barReader (raw : List (Bar ℚ)) :=
  let base := ((segmentBase ⟨.up⟩ oldPenRule 0 .main).build raw).seq
  let rows := canonicalCuts RRule .firstSegment base
  (base.items.length,rows,(realize .firstSegment (Stage.bottom base) rows).map
        (fun st => st.2.items.map (fun a => (a.source.first,a.source.last))))
def priceTape := ChanLab.Fin.KlineSpan.Witness.tape.map (fun b => (b.lo:ℚ))
def refBars := priceTape.map pointBar
def idxBars := priceTape.map fun q => pointBar (sumAt q 10)
theorem rawPositive : priceTape.length=343 ∧ ∀ q∈priceTape, 0<q := by decide +kernel
theorem rawResults : barReader refBars = (10,[[0,9]],some [(4,292)]) ∧
    barReader idxBars = (10,[[0,9]],some [(4,292)]) := by decide +kernel

end R2.SectorIndex
