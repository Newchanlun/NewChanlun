module

public import ChanLab.Proved.Maximality.Defs
public import Chan.Defs.Alt.Zigzag
import ChanLab.Proved.Signal.FirstPointReachability

/-!
# #2755 推断 C：C 账本在共端折线上没有一类点

W5 主控推断：C 账本（每个完成块的中枢列取块内贪心最大延伸列）在共端折线上任何深度都没有一类点。

本模块在「段表是共端折线」的读法下证明它，层深任意：只要段表是共端折线、规则是默认九段规则 `R`、
每个完成块在 `R` 下合法（切点行任意，不限规范行），C 账本上主线 `firstPoint` 对任意力度判据、两侧、
任意切点恒假。观察起点、尾部中枢与收笔方向读取函数都不受限制。它把已合入的
`ChanLab.Signal.carry_maxExt_depth0_firstPoint_false`（深度 0、规范切点行、`.maxExt` 认证器）推广到任意切点行与任意层深。

依赖：块内结构引理 `ChanLab.Signal.greedyCenters_maxExt_block_last_stop`（已合入，只要求
`R.rank 0 xs [] a b` 有值，不读切点行）。九段规则的 `rank` 不读层深与历史切点，所以合法性可以
从任一块的历史切点换到空历史。TT0（#2752，未合入）的 `.maxExt` 无趋势结论在深度 0 推出同一结论，
本模块不依赖它。

规范塔第 1 层的段表一般不是共端折线（上层段的区间取块凸包，不共端），那一读法另列为
`ChanLab.Open.Maximality.LedgerCTowerDepth1NoFirstPoint`。
-/

namespace ChanLab.Maximality

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal

universe u

@[expose] public section

/-- 推断 C（共端折线段表，任意层深与切点行）：默认九段规则、C 账本上一类点恒假。 -/
def LedgerCZigzagNoFirstPoint : Prop :=
  ∀ {P : Type} [LinearOrder P] (zz : Zigzag P) (d : Decomposition P),
    d.rule = carryR → d.steps = zz.toAltSeq.items → isLedgerC d = true →
    ∀ (judge : StrengthJudge P) (side : Dir) (cut : Nat), firstPoint d judge side cut = false

end

public section

variable {P : Type u} [LinearOrder P]

/-- 九段规则的 `rank` 不读层深与历史切点。 -/
theorem carryR_rank_eq (k : Nat) (xs : List (Seg P)) (past : List Nat) (a b : Nat) :
    (carryR : BlockRule.{u}).rank k xs past a b = (carryR : BlockRule.{u}).rank 0 xs [] a b := rfl

/-- 分解的每个完成块都满足其规则的合法性（换回该块的历史切点）。 -/
theorem completed_rank_isSome (d : Decomposition P) {b : Finished d.steps}
    (hb : b ∈ d.ledger.completed) :
    ∃ past, (d.rule.rank d.depth d.steps past b.first b.stop).isSome = true := by
  have hpair : (b.first, b.stop) ∈ d.marks.zip d.marks.tail := by
    rw [← d.ledger.aligned]; exact List.mem_map_of_mem hb
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hpair
  have hleg := d.ledger.legal (((d.marks.zip d.marks.tail).zipIdx)[k]'(by
    rw [List.length_zipIdx]; exact hk)) (List.getElem_mem _)
  simp only [List.getElem_zipIdx] at hleg
  rw [hget] at hleg
  exact ⟨_, hleg⟩

theorem LedgerCZigzagNoFirstPoint_proved : LedgerCZigzagNoFirstPoint := by
  intro P _ zz d hrule hs hC judge side cut
  unfold firstPoint
  rw [Bool.and_eq_false_iff]; right
  rw [List.any_eq_false]
  intro b hb
  have hcs : b.centers = ChanLab.Signal.greedyCenters .maxExt d.steps b.first b.stop := by
    have := List.all_eq_true.mp hC b hb
    simpa using this
  obtain ⟨past, hrank⟩ := completed_rank_isSome d hb
  rw [hrule, carryR_rank_eq] at hrank
  have hrank' : (carryR.rank 0 zz.toAltSeq.items [] b.first b.stop).isSome = true := by
    rw [← hs]; exact hrank
  have hcs' : b.centers = ChanLab.Signal.greedyCenters .maxExt zz.toAltSeq.items b.first b.stop := by
    rw [← hs]; exact hcs
  have hbnd : b.stop ≤ zz.toAltSeq.items.length := by rw [← hs]; exact b.bounded.2
  have hstruct := ChanLab.Signal.greedyCenters_maxExt_block_last_stop zz hbnd hrank'
  rw [← hcs'] at hstruct
  rcases hstruct with hlen1 | ⟨z1, z2, hcs2, hz2stop⟩
  · cases hc : b.centers with
    | nil => simp [classifyTrend, hc]
    | cons c1 rest =>
      cases rest with
      | nil => cases side <;> simp [classifyTrend, hc]
      | cons c2 rest2 => simp [hc] at hlen1
  · by_cases hbc : b.stop = cut
    · rw [hcs2]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      have hnotlt : ¬ (z2.stop < cut) := by omega
      intro hboth
      rw [Bool.and_eq_true] at hboth
      have h2 := hboth.2
      split at h2
      · rename_i z prev _ _ _ _ _ _ heq _ _
        cases heq
        simp [hnotlt] at h2
      · cases h2
    · simp [hbc]

end

end ChanLab.Maximality
