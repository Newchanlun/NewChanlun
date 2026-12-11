import Readout
import Tagged
import ChanLab.Proved.Signal.OrderInvariance

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path Chan.Defs.Center
open Chan.Proofs.InterfaceLaws Chan.Proofs.SymmetryBasics ChanLab.Signal
namespace WeightCells

theorem keyMap {α β : Type} [LinearOrder α] [LinearOrder β] (f : OrderEmb α β) (z : Center α) :
    centerKey (centerMapEmb f z) = centerKey z := by
  simp only [centerKey, centerMapEmb_start, centerMapEmb_stop, centerMapEmb_cover, List.map_map]
  rfl

theorem obsMap {α β : Type} [LinearOrder α] [LinearOrder β] (f : OrderEmb α β) (ss : List (Seg α)) :
    observedPair (ss.map (Seg.mapEmb f)) = observedPair ss := by
  simp only [observedPair,List.length_map,greedyCenters_mapEmb]
  generalize greedyCenters .maxExt ss 0 ss.length = zs
  rcases zs with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩ <;> simp [keyMap,relPos_mapEmb]

def inputBars {α} [LinearOrder α] (vs : List α) : List (Bar α) := vs.map (fun x => ⟨x,x,le_rfl⟩)

/-- A finite raw-bar weak order is sufficient for the exact selected observation, including segment IDs. -/
theorem outputOfOrder {α β : Type} [LinearOrder α] [LinearOrder β] {xs : List α} {ys : List β}
    (h : SameOrderType (inputBars xs) (inputBars ys)) :
    observedPair (parseGeneric xs) = observedPair (parseGeneric ys) := by
  obtain ⟨m,cs,f,g,hx,hy⟩ := ChanLab.Base.segmentBase_sameOrderType ⟨.up⟩ oldPenRule 0 .main h
  have ex := congrArg AltSeq.items hx
  have ey := congrArg AltSeq.items hy
  change parseGeneric xs = cs.items.map (Seg.mapEmb f) at ex
  change parseGeneric ys = cs.items.map (Seg.mapEmb g) at ey
  rw [ex,ey,obsMap,obsMap]

def erase : OrderEmb Tagged ℚ := ⟨price,fun _ _ => Iff.rfl⟩

/-- Logging uses the very same formal parser at a price quotient. Erasing the
    tags preserves the observed pair for any length and any list of rational quotes. -/
theorem eraseTags (xs : List ℚ) :
    observedPair (parseGeneric (xs.zipIdx.map (fun (v,i) => tag v i))) =
      observedPair (ChanLab.Fin.Xidx.parse xs) := by
  let ts := xs.zipIdx.map (fun (v,i) => tag v i)
  have hb : (inputBars ts).map (mapBarEmb erase) = inputBars xs := by
    simp only [ts, inputBars, List.map_map]
    change xs.zipIdx.map ((fun (p : ℚ) => (⟨p,p,le_rfl⟩ : Bar ℚ)) ∘ Prod.fst) = _
    rw [← List.map_map,List.zipIdx_map_fst]
  have e := congrArg AltSeq.items (ChanLab.Base.segmentBase_mapEmb erase ⟨.up⟩ oldPenRule 0 .main (inputBars ts))
  rw [hb] at e
  change ChanLab.Fin.Xidx.parse xs = (parseGeneric ts).map (Seg.mapEmb erase) at e
  rw [e,obsMap]
#print axioms outputOfOrder
#print axioms eraseTags
end WeightCells
