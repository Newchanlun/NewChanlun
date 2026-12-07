import Fm15BStmts
open Chan.Defs.Alt Chan.Defs.Order
open Chan.Proofs.AltBasics (Seg.withSource)

private def atom (d : Dir) (n : Nat) : Seg Nat :=
  ⟨d, ⟨0,0,by decide⟩, ⟨n,n,le_rfl⟩, 0,0,by decide,by decide⟩
private def rev (s : Seg Nat) : Span :=
  match s.dir with
  | .up => ⟨1,1,by decide⟩
  | .down => ⟨0,0,by decide⟩

example :
    let xs := [atom .up 0, atom .down 1]
    let ys := xs.map (fun s => Chan.Proofs.AltBasics.Seg.withSource s (rev s))
    xs.Pairwise (fun a b => a.source.last ≤ b.source.first) ∧
    ¬ ys.Pairwise (fun a b => a.source.last ≤ b.source.first) ∧
    ys.IsChain (fun a b => a.dir ≠ b.dir) := by decide

