import Fm15BStmts
import Chan.Defs.Center.Center
import Chan.Proofs.RealEndpoints
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt
open Chan.Proofs.AltBasics (Seg.withSource)
namespace FM15BReview
variable {P : Type _} [LinearOrder P]

theorem zigzag_canSeed_iff (z : Zigzag P) (i : Nat) :
    Center.CanSeedCenter z.toAltSeq.items i = true ↔
      ∃ a c : Seg P, z.val.items[i]? = some a ∧ z.val.items[i+2]? = some c ∧
        (if a.dir = .up then a.zigStart ≤ c.zigEnd else c.zigEnd ≤ a.zigStart) := by sorry

theorem zigzag_thirdEvent_iff (z : Zigzag P) (w : Center P) {i : Nat} {a b : Seg P}
    (ha : z.toAltSeq.items[i]? = some a) (hb : z.toAltSeq.items[i+1]? = some b) :
    (w.thirdBuyEvent a b ↔ b.dir = .down ∧ w.core.hi < b.zigEnd) ∧
    (w.thirdSellEvent a b ↔ b.dir = .up ∧ b.zigEnd < w.core.lo) := by sorry

theorem reindex_source_chronology_and_shape (xs : List (Seg P)) (ρ : Nat ↪o Nat) :
    let ys := xs.map (fun s => Chan.Proofs.AltBasics.Seg.withSource s
      ⟨ρ s.source.first, ρ s.source.last, ρ.monotone s.source.ordered⟩)
    (ys.Pairwise (fun a b => a.source.last ≤ b.source.first) ↔
     xs.Pairwise (fun a b => a.source.last ≤ b.source.first)) ∧
    Chan.Proofs.RealEndpoints.SameDirRange ys xs := by sorry
end FM15BReview

