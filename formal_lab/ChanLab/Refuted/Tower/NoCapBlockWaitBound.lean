module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Center.Center
public import Chan.Defs.Level.NoCap
public import ChanLab.Proved.Tower.Evaluator
import Chan.Proofs.SameLevelNoCapBasics
import Chan.Proofs.CenterBasics

/-!
# 已否证：`noCapRule` 在 `Zigzag` 上存在有限的成块等待上界（#2634 猜想第二批丁 (c)）

区分两个不同的延迟概念：
1. **已切出切点的防改写延迟**：`noCapRule` 一旦切出块尾即已确认，任意延长下永不改写，
   最小延迟为 `N = 0`（已证于 `walkRow_nocap_prefix_stable`）；
2. **从成核点等到切出块尾的成块等待延迟**：因为中枢可以围绕同一核无限延伸而不脱核，
   不存在任何有限常数 `N` 能保证在首三段成核后继续走 `N` 段就必然在 `noCapRule` 下切出块尾。

本模块用主线 `[0, 1]` 震荡折线族 `oscZigzag (N + 3)` 给出反例族并完成内核否定证明：
对任意 `N`，`oscZigzag (N + 3)` 长度为 `N + 3`、在下标 `0` 处已三段成核，
但 `walkRow noCapRule 0 (oscZigzag (N + 3)).toAltSeq.items [] 0 = []`。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Proofs.SameLevelNoCapBasics

@[expose] public section

/-- 被否证陈述：存在有限常数 `N`，使对任意共端交替折线 `xs : Zigzag Nat`，
只要首三段已成核且长度不小于 `N + 3`，`noCapRule` 的第 0 层规范行就非空（必已切出首块）。 -/
def NoCapBlockWaitBound : Prop :=
  ∃ N : Nat, ∀ (xs : Zigzag Nat),
    (Center.window? xs.toAltSeq.items 0 3).isSome = true →
    N + 3 ≤ xs.toAltSeq.items.length →
    walkRow noCapRule 0 xs.toAltSeq.items [] 0 ≠ []

end

public section

/-- 内核否定证明：以共端交替震荡折线族 `oscZigzag (N + 3)` 否证 `NoCapBlockWaitBound`。 -/
theorem NoCapBlockWaitBound_refuted : ¬ NoCapBlockWaitBound := by
  intro ⟨N, hN⟩
  let zz := oscZigzag (N + 3)
  have hlen_from : ∀ start m, (oscSegsFrom start m).length = m := by
    intro start m
    induction m generalizing start with
    | zero => rfl
    | succ k ih => simp [oscSegsFrom, ih]
  have hlen : zz.toAltSeq.items.length = N + 3 := hlen_from 0 (N + 3)
  have hex : zz.toAltSeq.items.extract 0 3 = [oscSeg 0, oscSeg 1, oscSeg 2] := by
    show (oscSegsFrom 0 (N + 3)).extract 0 3 = _
    simp [oscSegsFrom, List.extract]
  have hseed : (Center.window? zz.toAltSeq.items 0 3).isSome = true := by
    unfold Center.window?
    simp only [show ¬ (3 > zz.toAltSeq.items.length) by omega, ↓reduceIte, hex]
    decide +kernel
  have hcore : AllExtendInitialCore zz.toAltSeq.items := by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hseed
    refine ⟨z, hz, ?_⟩
    have hcore01 : z.core = ⟨0, 1, by decide⟩ := by
      have hcov : z.cover = [oscSeg 0, oscSeg 1, oscSeg 2] := by
        have := (Chan.Proofs.CenterBasics.window?_cover hz).2
        rw [hex] at this
        exact this
      cases z with
      | mk start a b c more seed ext =>
        simp only [Center.cover, List.cons.injEq] at hcov
        rcases hcov with ⟨rfl, rfl, rfl, rfl⟩
        rfl
    have hmem_range : ∀ start m s, s ∈ oscSegsFrom start m → s.range = ⟨0, 1, by decide⟩ := by
      intro start m
      induction m generalizing start with
      | zero => intro _ hs; simp [oscSegsFrom] at hs
      | succ k ih =>
        intro s hs
        simp only [oscSegsFrom, List.mem_cons] at hs
        rcases hs with rfl | htl
        · unfold oscSeg Seg.ofBounds; rfl
        · exact ih (start + 1) s htl
    intro s hs
    have hr := hmem_range 0 (N + 3) s hs
    show Chan.Defs.Order.overlaps z.core s.range
    rw [hcore01, hr]
    decide
  have hends := nocap_allExtendInitialCore_ends_nil hcore 0 []
  have hnil : walkRow noCapRule 0 zz.toAltSeq.items [] 0 = [] := by
    rw [walkRow]
    have hw : Chan.Proofs.CanonicalTower.winners noCapRule 0 zz.toAltSeq.items [] 0 = [] := by
      simp [Chan.Proofs.CanonicalTower.winners, hends]
    split
    · rename_i j h; rw [hw] at h; cases h
    · rfl
  exact hN zz hseed (by omega) hnil

end

end ChanLab.Tower
