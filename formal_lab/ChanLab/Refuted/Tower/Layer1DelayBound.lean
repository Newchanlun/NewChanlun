module

public import ChanLab.Proved.Tower.Layer1DelayCounterexample

/-!
# 已否证：第 1 层不存在对全段列一致的有限确认延迟上界（#2634 猜想 8）

默认九段规则 `R := carryNineRule CarryNineParams.default` 下，固定在第 1 层（`canonicalCuts`
的第 1 行），也不存在有限常数 `M`，使得只要底层坐标表示的第 1 层切点 `p` 满足 `p + M ≤ xs.length`
就不再被后续延长改写。参数化阶梯反例族构造与证明见 `ChanLab.Proved.Tower.Layer1DelayCounterexample`。
-/

namespace ChanLab.Tower

open Chan.Defs.Alt Chan.Defs.Level

@[expose] public section

/-- 被否证陈述：存在有限常数 `M`，使第 1 层规范切点 `p` 在 `p + M ≤ xs.length` 时总不被延长改写。 -/
def Layer1DelayBound : Prop :=
  ∃ M : Nat, ∀ (xs ys : Zigzag Nat) (r1x r1y : List Nat) (p : Nat),
    xs.toAltSeq.items <+: ys.toAltSeq.items →
    (canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment xs.toAltSeq)[1]? =
      some (0 :: r1x) →
    p ∈ r1x →
    p + M ≤ xs.toAltSeq.items.length →
    (canonicalCuts (carryNineRule CarryNineParams.default) .firstSegment ys.toAltSeq)[1]? =
      some (0 :: r1y) ∧ p ∈ r1y

end

public section

/-- 否定证明：对任意预设常数 `M`，取 `K = M + 3`，由 `l1Staircase_delay_unbounded` 得
第 1 层切点 `12` 在延迟 `4K + 1 > M` 后仍被改写为 `15 + 4K`。 -/
theorem Layer1DelayBound_refuted : ¬ Layer1DelayBound := by
  rintro ⟨M, hM⟩
  let K := M + 3
  obtain ⟨hpre, hlen, h1x, h1y⟩ := l1Staircase_delay_unbounded K (by omega)
  have hres := hM (l1XsZigzag K) (l1YsZigzag K) [12] [15 + 4 * K] 12 hpre h1x
    (List.mem_singleton_self 12) (by omega)
  rw [h1y] at hres
  have hmem : 12 ∈ [15 + 4 * K] := hres.2
  simp only [List.mem_singleton] at hmem
  omega

end

end ChanLab.Tower
