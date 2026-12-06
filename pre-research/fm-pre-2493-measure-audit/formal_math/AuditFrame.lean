import ChanExplore.Measure2493.PartAConsumers
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Signal Chan.Defs.Level Chan.Defs.Dynamics
open ChanExplore.Measure2493 ChanExplore.Measure2493.PartA
open DivGeometry
/-- 段表可以绑定帧的精确条件。只固定段表，不强制一份指定的已完成块账本。 -/
theorem frame_iff (r : BlockRule.{0}) (d : Nat) (h : List ℚ) (xs : List (Seg ℚ)) :
    (∃ f : DivFrame r d h, f.stage.steps = xs) ↔
    xs.Pairwise (fun a b => a.source.last ≤ b.source.first) ∧
    (∀ i : Fin xs.length, let s := xs[i.val]
        ∃ p : DirectedEndpoints s, s.source.last < h.length ∧
        bounds? h s.source = some (s.range.lo,s.range.hi) ∧
        h[s.source.first]? = some p.entry ∧ h[s.source.last]? = some p.exit) := by
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨f.chronological, fun i => ⟨f.stage.ledger.price i, f.observed i⟩⟩
  · rintro ⟨ht,hp⟩
    classical
    let l : StageLedger r d xs [0] := {
      price := fun i => Classical.choose (hp i)
      validMarks := by simp
      legal := by simp
      completed := []
      aligned := by simp
      centers := []
      chronological := by simp
      actual := by simp
      respectsCuts := by simp
      accounts := by simp
      origin := 0
      originBounded := by omega
    }
    let de : Decomposition ℚ := ⟨d,r,xs,[0],l,fun i => xs[i]?.map Seg.dir,by simp⟩
    exact ⟨⟨de,rfl,rfl,fun i => Classical.choose_spec (hp i),ht,none,by simp⟩,rfl⟩
theorem net_example_default : ∃ f : DivFrame rCarryNine 1 (hA6Pre ++ hA6Tail), f.stage.steps = ysA6NetFullQ :=
  (frame_iff ..).mpr ((frame_iff anyBlockRule 1 (hA6Pre ++ hA6Tail) ysA6NetFullQ).mp ⟨frameA6FullNet,rfl⟩)
#print axioms frame_iff
