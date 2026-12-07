module
import all Chan.Audit.Math.MainlinePenRefutations
import all Chan.Proofs.CanonicalTowerExistence
import all ChanTest.SegLandWitnesses
import all ChanTest.DynamicsCrossingWitnesses
import all ChanTest.CleanSplitWitnesses
import all ChanTest.SameLevelSearchLeadWitnesses
open Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Base Chan.Hypotheses
namespace Seal
def one : Seg Nat := Seg.ofBounds .up ⟨0, 5, by decide⟩ ⟨0, 1, by decide⟩ 2 1 (by decide) (by decide)
def two : Seg Nat := Seg.ofBounds .down ⟨0, 5, by decide⟩ ⟨1, 2, by decide⟩ 4 4 (by decide) (by decide)
example : one.priceDir? = some .down ∧ two.priceDir? = none := by decide
example : one.zigEnd = two.zigStart ∧ one.exit ≠ two.entry := by decide
example : ∃ z : Zigzag Nat, z.val.items = [one,two] ∧ one.exit ≠ two.entry :=
  ⟨⟨⟨[one,two], by decide⟩, by decide⟩, rfl, by decide⟩
example {P : Type} [LinearOrder P] (s : Seg P) (a b : DirectedEndpoints s) : a = b := by
  cases a with
  | mk a1 a2 _ _ ha _ =>
    cases b with
    | mk b1 b2 _ _ hb _ =>
      obtain ⟨rfl,rfl⟩ := ha
      obtain ⟨rfl,rfl⟩ := hb
      rfl
example (s : DynamicsInputs) : DivReturnsToCenterHyp s (fun _ _ _ => False) :=
  fun h => False.elim h
def later (s : DynamicsInputs) : Prop :=
  ∃ t, s.onset < t ∧ match s.side with | .up => s.price t ≤ s.anchor.hi | .down => s.anchor.lo ≤ s.price t
example (s : DynamicsInputs) : DivReturnsToCenterHyp s (fun _ _ _ => later s) :=
  fun predicts _ => predicts
example (xs : List (Seg Nat)) (i j : Nat) : stepCleanSplitState xs .invalid i j = .invalid := by
  simp [stepCleanSplitState]
example : cleanNineAt ([] : List (Seg Nat)) 0 = false := by decide
example : cleanSplitClass ([] : List (Seg Nat)) [] 0 0 = none := rfl
example : (sameLevelSearchLeadRule 0 noCapRule).rank 0 ([] : List (Seg Nat)) [] 0 3 = none := by decide
example : ¬ Chan.Audit.Literal.b7_penDecompUniqueLiteral := Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral
example : ¬ Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral := Chan.Audit.Math.MainlinePenRefutations.refute_b7_penOnlineStateAlwaysSomeLiteral
set_option pp.match false in
#print Chan.Defs.Base.parseSegments
#check @Chan.Defs.Base.alternateRanges._proof_8
#check @Chan.Defs.Base.parseSegments.go.match_1
end Seal
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for n in [`Chan.Defs.Base.parseSegments, `Chan.Defs.Base.parseSegments.go, `Chan.Defs.Base.alternateRanges._proof_7, `Chan.Defs.Base.parseSegments.match_1, `Chan.Hypotheses.DivReturnsToCenterStmt] do
    if let some ci := env.find? n then
      if let .defnInfo v := ci then
        IO.println s!"直接引用 {n} {v.value.foldConsts (#[] : Array Name) (fun k a => a.push k)}"
      else IO.println s!"现存 {n}"
    else IO.println s!"本环境无 {n}"
