import Chan.Proofs.InterfaceLaws
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center
namespace Chan.Proofs.CenterBasics
theorem destroyed_imp_back_leaves {P : Type _} [LinearOrder P]
    {z : Center P} {xs : List (Seg P)} (h : z.destroyed xs = true) :
    ∃ (d : Dir) (k : Nat) (back : Seg P),
      z.thirdAt d xs k = true ∧
      (k + 1 = z.stop ∨ k = z.stop) ∧
      xs[k + 1]? = some back ∧
      (match d with
       | .up => z.leavesUp back
       | .down => z.leavesDown back) := by sorry
end Chan.Proofs.CenterBasics
