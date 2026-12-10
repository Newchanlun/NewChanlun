module

public import ChanLab.Proved.Tower.TenorCases

/-!
# 已否证：不会出现「第 1 层切点被改写、第 0 层最后已定切点不变且第 0 层价格从未触及 `GG₀`」（#2634 猜想第三批辛，T3）

23 段反例 `tenorT3BadMech1_23` 及其 20 段前缀 `tenorT3BadMech1_20`（机制一：价位倒挂 `GG₀ = 12 < 20 = GG₁`）：
- 在 20 段前缀上，第 0 层规范行为 `[3, 6, 9, 12, 16, 19]`，最后已定块（`row0.dropLast` 末块）为
  `[12, 16)`，向上离开且 `GG₀ = 12`；第 1 层首切点为 `4`（底层坐标 `q₁ = 12`），`z1[0..4]` 向上离开且 `GG₁ = 20`；
- 延长至 23 段后，第 0 层规范行变为 `[3, 6, 9, 12, 16, 19, 22]`，最后已定切点 `16` 完全不变；
  从 `16` 起全部底层段低点均严格高于 `GG₀ = 12`（从未触及 `GG₀`）；
- 然而因后续价格位于 `(12, 20)` 夹层，第 1 层后枢触及 `GG₁ = 20` 触发途径二扩张，第 1 层首切点由 `4` 改写为 `7`。

（另见 `tenorT3BadMech2_23`：即使满足 `GG₁ = 12 ≤ 14 = GG₀`，因时间错位 `q₁ = 12 < 16 = j₀`，
`[12, 16)` 内部曾回踩 `8 ≤ 12 = GG₁`，第 1 层仍由 `4` 改写为 `7`。
两条件 `GG₁ ≤ GG₀ ∧ j₀ ≤ q₁` 同时满足时的正面安全定理见 `zigzag_tenor_no_l1_rewrite_of_l0_hold_and_nested`。）
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

@[expose] public section

/-- 被否证陈述（T3）：
在第 0 层最后已定块与第 1 层首块均有向上离开时，不会出现「延长后第 0 层最后已定切点不变、
第 0 层离开之后底层价格从未触及 `GG₀`，而第 1 层首切点却被改写」的组合。 -/
def Layer1RewriteRequiresL0TouchGG : Prop :=
  ∀ (xs ys : Zigzag Nat) (upX upY : Stage Nat) (seed1 j1 k bStart bEnd seed0 : Nat)
    (z1 z0 : Center Nat) (lv1 lv0 : Seg Nat),
    let row0X := walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0
    let row0Y := walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0
    xs.toAltSeq.items <+: ys.toAltSeq.items →
    layer1StageOf xs.toAltSeq = some upX →
    layer1StageOf ys.toAltSeq = some upY →
    (walkRow (carryNineRule CarryNineParams.default) 1 upX.items [] 0).head? = some j1 →
    firstSeedFrom upX.items 0 = some seed1 →
    Center.window? upX.items seed1 j1 = some z1 →
    upX.items[j1]? = some lv1 →
    z1.leavesUp lv1 →
    row0X.length ≥ 2 →
    k = row0X.length - 2 →
    upX.raw[k]? = some bStart →
    upX.raw[k + 1]? = some bEnd →
    firstSeedFrom xs.toAltSeq.items bStart = some seed0 →
    Center.window? xs.toAltSeq.items seed0 bEnd = some z0 →
    xs.toAltSeq.items[bEnd]? = some lv0 →
    z0.leavesUp lv0 →
    row0Y[k]? = some bEnd →
    (∀ t, bEnd ≤ t → ∀ s, ys.toAltSeq.items[t]? = some s → z0.zZone.hull.hi < s.range.lo) →
    (walkRow (carryNineRule CarryNineParams.default) 1 upY.items [] 0).head? = some j1

end

public section

/-- 内核否定证明：以 23 段反例 `tenorT3BadMech1_23` 否证 `Layer1RewriteRequiresL0TouchGG`。 -/
theorem Layer1RewriteRequiresL0TouchGG_refuted : ¬ Layer1RewriteRequiresL0TouchGG := by
  intro h
  have hwit := tenorT3BadMech1_23_kernel
  cases hupX : layer1StageOf tenorT3BadMech1_20.toAltSeq with
  | none =>
    have h1 := hwit.2.2.2.2.1; rw [hupX] at h1; cases h1
  | some upX =>
    cases hupY : layer1StageOf tenorT3BadMech1_23.toAltSeq with
    | none =>
      have h2 := hwit.2.2.2.2.2.1; rw [hupY] at h2; cases h2
    | some upY =>
      have h1 := hwit.2.2.2.2.1; rw [hupX] at h1; simp only [Option.bind_some] at h1
      have h2 := hwit.2.2.2.2.2.1; rw [hupY] at h2; simp only [Option.map_some, Option.some.injEq] at h2
      cases hz1 : Center.window? upX.items 0 4 with
      | none => rw [hz1] at h1; cases h1
      | some z1 =>
        cases hlv1 : upX.items[4]? with
        | none => rw [hz1, hlv1] at h1; cases h1
        | some lv1 =>
          rw [hz1, hlv1] at h1
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          have hheadX : (walkRow (carryNineRule CarryNineParams.default) 1 upX.items [] 0).head? = some 4 := by
            rw [h1.1]; rfl
          have hseed1 : firstSeedFrom upX.items 0 = some 0 := by
            have hwf1 := window?_info hz1
            have hwin3 : (Center.window? upX.items 0 3).isSome = true := by
              have hex3 : upX.items.extract 0 3 = [z1.a, z1.b, z1.c] := by
                have htake3 : upX.items.extract 0 3 = (upX.items.extract 0 4).take 3 := by
                  simp [List.extract, List.take_take]
                rw [htake3, hwf1.2.2.2.2]
                rfl
              unfold Center.window?
              have hle3 : ¬ (3 > upX.items.length) := by omega
              simp [hle3, hex3, z1.seed]
            unfold firstSeedFrom
            cases hlen : upX.items.length with
            | zero => omega
            | succ n =>
              have hhead : ((List.range (n + 1 - 0)).map (0 + ·)) =
                  0 :: ((List.range n).map (fun x => x + 1)) := by
                simp [List.range_succ_eq_map]
              rw [hhead, List.find?_cons_of_pos (by simpa using hwin3)]
          have hup1 : z1.leavesUp lv1 := of_decide_eq_true h1.2.2.2
          have hrawX : upX.raw = [0, 3, 6, 9, 12, 16, 19] := by
            unfold layer1StageOf at hupX
            dsimp only at hupX
            rw [hwit.2.2.1] at hupX
            cases hasc : (Stage.bottom tenorT3BadMech1_20.toAltSeq).ascend .firstSegment
                [0, 3, 6, 9, 12, 16, 19] with
            | none => rw [hasc] at hupX; cases hupX
            | some pair =>
              rw [hasc] at hupX
              simp only [Option.map_some, Option.some.injEq] at hupX
              subst hupX
              unfold Stage.ascend at hasc
              split at hasc
              · cases hasc
              · simp only [Option.bind_eq_bind] at hasc
                cases hmap : (([0, 3, 6, 9, 12, 16, 19].map
                    (fun j => (Stage.bottom tenorT3BadMech1_20.toAltSeq).raw.idxOf j)).zip
                    ([0, 3, 6, 9, 12, 16, 19].map
                    (fun j => (Stage.bottom tenorT3BadMech1_20.toAltSeq).raw.idxOf j)).tail).mapM
                    (fun p => BlockRule.coarsen (Stage.bottom tenorT3BadMech1_20.toAltSeq).items p.1 p.2 .firstSegment) with
                | none => rw [hmap] at hasc; cases hasc
                | some bs =>
                  rw [hmap] at hasc
                  simp only [Option.bind_some, Option.some.injEq] at hasc
                  rw [← hasc]
          have hbS : upX.raw[4]? = some 12 := by rw [hrawX]; rfl
          have hbE : upX.raw[5]? = some 16 := by rw [hrawX]; rfl
          cases hz0 : Center.window? tenorT3BadMech1_20.toAltSeq.items 12 16 with
          | none =>
            have h3 := hwit.2.2.2.2.2.2.2.1; rw [hz0] at h3; cases h3
          | some z0 =>
            have h3 := hwit.2.2.2.2.2.2.2.1; rw [hz0] at h3
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h3
            cases hlv0 : tenorT3BadMech1_20.toAltSeq.items[16]? with
            | none => rw [hlv0] at h3; cases h3.2
            | some lv0 =>
              rw [hlv0] at h3
              have hup0 : z0.leavesUp lv0 := of_decide_eq_true h3.2
              have hrowY4 : (walkRow (carryNineRule CarryNineParams.default) 0
                  tenorT3BadMech1_23.toAltSeq.items [] 0)[4]? = some 16 := by
                rw [hwit.2.2.2.1]; rfl
              have hl0Hold : ∀ t, 16 ≤ t → ∀ s, tenorT3BadMech1_23.toAltSeq.items[t]? = some s →
                  z0.zZone.hull.hi < s.range.lo := by
                intro t ht s hget
                rw [h3.1]
                have hall := List.all_eq_true.mp hwit.2.2.2.2.2.2.2.2
                have hdrop : (tenorT3BadMech1_23.toAltSeq.items.drop 16)[t - 16]? = some s := by
                  rw [List.getElem?_drop, show 16 + (t - 16) = t by omega]
                  exact hget
                exact of_decide_eq_true (hall s (List.mem_of_getElem? hdrop))
              have hheadY := h tenorT3BadMech1_20 tenorT3BadMech1_23 upX upY 0 4 4 12 16 12
                z1 z0 lv1 lv0 hwit.1 hupX hupY hheadX hseed1 hz1 hlv1 hup1
                (by rw [hwit.2.2.1]; decide) (by rw [hwit.2.2.1]; rfl) hbS hbE
                hwit.2.2.2.2.2.2.1 hz0 hlv0 hup0 hrowY4 hl0Hold
              rw [h2] at hheadY
              simp at hheadY

end

end ChanLab.Tower
