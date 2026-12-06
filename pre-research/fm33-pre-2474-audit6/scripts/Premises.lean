import ChanExplore.ComboStable
import ChanTest.Table2474Input
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33 FM33.Table2474
namespace Audit6
universe u
variable {P : Type u} [LinearOrder P]
example (r : PenRule) (bs : List (MergedBar P)) (t : PenTiePolicy) :
    (parsePens r bs t).IsChain links := by
  unfold parsePens
  split
  · exact .nil
  · apply FM33.Combo.Stable.connectPivots_chain
example : q79_upper.IsChain links ∧ (∀ d, geometry d q79_upper) ∧ 0 ≤ q79_upper.length := by
  refine ⟨?_, ?_, Nat.zero_le _⟩
  · exact List.IsChain.imp (fun {a b} (h : a.stop.pivot = b.start.pivot) => h)
      (show q79_upper.IsChain (fun p q => p.stop.pivot = q.start.pivot) from by decide +kernel)
  · intro d p hp hd
    apply forward_fits d p hd
    have h : q79_upper.all (fun x => advances x.dir x.start.pivot.extreme x.stop.pivot.extreme) = true := by decide +kernel
    exact List.all_eq_true.mp h p hp
end Audit6
