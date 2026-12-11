import GuardFacts
import WordFacts
open QSC QSC.Markets SectorTree.Native QCert
namespace SectorTree.Worlds

/-- One price-independent binding of the publicly compiled plan to the exported rows. -/
def boundPlan := boundary?.any fun c => c.2.guards == observedGuards

private theorem preparedKeys {c : Plan} (hc : boundary? = some c) : keys? = some c.1 := by
  unfold boundary? at hc
  obtain ⟨ks,hks,h⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨zs,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p,_,h⟩ := Option.bind_eq_some_iff.mp h
  change some (⟨ks,p⟩ : Plan) = some c at h
  rw [← Option.some.inj h]; exact hks

theorem enrolledTwins (compiled : boundPlan = true) (w : World) (hw : w ∈ [World.mixed,.swap]) (n : Stock) :
    signed (feed w n) := by
  have hn : n ∈ [Stock.a,.b,.c,.d] := by cases n <;> decide
  have word := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp allTwinWords w hw) n hn)
  have guards := List.all_eq_true.mp (List.all_eq_true.mp twinGuardValues w hw) n hn
  unfold boundPlan at compiled
  cases hc : boundary? with
  | none => simp [hc] at compiled
  | some c =>
    have e : c.2.guards = observedGuards := by simpa [hc] using compiled
    apply (signedIff c hc _).mpr
    constructor
    · rw [preparedKeys hc] at word
      exact word
    · change c.2.guards.all _ = true
      rw [e]; exact guards

#eval boundPlan
end SectorTree.Worlds
