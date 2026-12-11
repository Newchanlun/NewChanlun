import FeedbackCoordinates
import DirectionalCases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Signal ChanLab.Tower
open R2.Directional R2.Atomize.Cases
namespace R2.Feedback.Cases
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
def motif := [12,10,12,10,12,10,12,10,12,10,17,11,15,12,20,18,22,17,20,17,20,17,20,17,20,17]
def history := ((List.range 3).flatMap fun j => motif.map (fun v=>v+8*j)) ++ [36]
def stage (n : Nat) : Stage Nat := ⟨(prices history).take n,List.range (n+1)⟩
def plain (k : Nat) (s : Stage Nat) := (s.ascend .firstSegment
    (project s (0 :: confirmedRow (carryNineRule CarryNineParams.default) k s.items))).map Prod.snd
def stamp (s : Stage Nat) := ((feed .maxExt 0 s).map Stage.raw,(plain 0 s).map Stage.raw,
    (travel .maxExt 0 s 2).map Stage.raw,((plain 0 s).bind (plain 1)).map Stage.raw)

theorem sharedEnds :
    (stage 61).items.IsChain (fun s t => s.dir ≠ t.dir ∧ s.exit=t.entry) ∧
    (stage 61).items.all (fun s=>s.priceDir?.isSome)=true ∧ (stage 61).items.length=61 := by decide +kernel

theorem sample17 :
    stamp (stage 26) = (some [0,9,14,17,26],some [0,9,17,26],none,none) := by decide +kernel

/-- 可追加的相同 61 段前缀，补切已实际进入上层，反馈路径取得默认路径尚没有的完成块。 -/
theorem visibleAt61 :
    stamp (stage 60) = (some [0,9,14,17,26,35,40,43,52],some [0,9,17,26,35,43,52],none,none) ∧
    stamp (stage 61) = (some [0,9,14,17,26,35,40,43,52,61],some [0,9,17,26,35,43,52,61],
      some [0,61],none) := by decide +kernel

def second (n : Nat) := (feed .maxExt 0 (stage n)).map (absolute .maxExt 1)
theorem trueUp :
    second 61 = some [some ⟨0,61,.directed,[⟨0,61,[(9,26),(40,61)],some .uptrend⟩]⟩] := by decide +kernel

def base61 : AltSeq Nat := ⟨(stage 61).items,by decide +kernel⟩
theorem actual_default :
    (Stage.bottom base61) = stage 61 ∧
    confirmedCuts (carryNineRule CarryNineParams.default) .firstSegment base61 =
      [[0,9,17,26,35,43,52,61]] := by
  constructor
  · rfl
  · decide +kernel

theorem truePriceStep :
    (travel .maxExt 0 (Stage.bottom base61) 2).map
      (fun s => s.items.map (fun (q : Seg Nat) => (q.entry,q.exit,q.source.first,q.source.last))) =
      some [(12,26,0,61)] := by decide +kernel

#print axioms actual_default
#print axioms truePriceStep
#print axioms visibleAt61
#print axioms trueUp
end R2.Feedback.Cases
