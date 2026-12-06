import ChanExplore.SmallToLargeRel
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
open ChanExplore.BlockExtreme ChanExplore.SmallToLarge
namespace Audit2479
def InFrame (analyse : DivAnalysis anySeededRule) (h : List ℚ) (c : BlockClass) : Prop :=
  ∃ (g : DivFrame anySeededRule 1 h) (i : Fin g.stage.steps.length)
    (b : List (Seg ℚ)) (v : ValidBaseBlock b),
    analyse 1 h = some g ∧
    classifyBlock b (by intro e; have := v.len_ge; simp [e] at this) = c ∧
    StepFromCoarsenedBlock g i b (by intro e; have := v.len_ge; simp [e] at this) .firstSegment
theorem sameFrameFalse (c : BlockClass) (hp : IsPossibleClass c = true) (hn : c.netRel ≠ .reversed) :
    ∃ (a : DivAnalysis anySeededRule) (full : List ℚ),
      InFrame a full c ∧
      SmallDivTriggersBigTurn anySeededRule a 0 1 0 12 full [] .up specW1 .strict = false := by
  obtain ⟨⟨a,h,tail,g,i,b,v,_,ha,hc,hs⟩,_⟩ := all_18_nonreversed_intersect_smallDiv c hp hn
  exact ⟨a,h++tail,⟨g,i,b,v,ha,hc,hs⟩,(smallDiv_and_reverseThird_false_of_empty_tail _ _ _ _ _ _ _ _ _ _).1⟩
#print axioms sameFrameFalse
end Audit2479
