import SealTwo
import ChanTest.RhythmTimelineWitnesses
open Chan.Defs.Signal Chan.Proofs.RhythmTimelineBasics
open ChanTest.RhythmWitnesses ChanTest.RhythmTimelineWitnesses
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-- 每个分解都能归零。选择函数无值或建议下一个切点，分别满足空真和过晚两种前提。 -/
example {P : Type _} [LinearOrder P] (d : Decomposition P) (c : Nat) :
    ∃ e, d.reorigin? 0 = some e ∧
      (∀ o, (none : Option Nat) = some o → c < o ∨ False) ∧
      (∀ o, some (c + 1) = some o → c < o ∨ False) := by
  refine ⟨T.zero d, ?_, ?_, ?_⟩
  · simp [Decomposition.reorigin?, T.zero, Collide.reset]
  · intro o h; cases h
  · intro o h; exact Or.inl (Option.some.inj h ▸ Nat.lt_succ_self c)

/-- 24 并非新点，19 已结而 8 仍活动。选择函数实际建议 19，返回 8。 -/
example : extended.reorigin? 0 = some extended ∧
    firstPointAt extended j .up 24 = false ∧ firstPointAt extended j .down 24 = false ∧
    originActive extended j 19 24 = false ∧ originActive extended j 8 24 = true ∧
    rhythmAnchor? (.active fun _ _ _ => some 19) extended j 24 = some 8 ∧
    rhythmAnchor? .latestActive extended j 24 = some 8 := by
  refine ⟨rfl, ?_⟩
  decide +kernel

/-- 选最近活动的整列读数，逐项满足表示定理的右侧。 -/
example {P : Type _} [LinearOrder P] (d : Decomposition P) (j : StrengthJudge P) :
    let r := rhythmTimeline? .latestActive d j
    (∀ c, FaithfulAt d j c (r c)) ∧
      (∀ k, firstPointAt d j .up k = true → r k = some .bottom) ∧
      (∀ k, firstPointAt d j .down k = true → r k = some .top) ∧
      (∀ c, constructionActive d j .up c = true →
        constructionActive d j .down c = true → r c = some .bottom ∨ r c = some .top) := by
  exact (active_representation_iff d j _).mp ⟨fun _ _ _ => none, fun _ => rfl⟩
