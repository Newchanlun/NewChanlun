module

public import ChanLab.Proved.Tower.TenorCases

/-!
# 已否证：第 1 层向上离开时保护价位 `GG₁` 恒不低于第 0 层最后已定块前枢 `GG₀`（#2634 猜想第三批辛，T2）

15 段反例 `tenorGG1LtGG0_15`（`[16, 17, 12, 14, 8, 10, 9, 16, 15, 23, 19, 26, 24, 25, 17, 18]`）：
第 0 层规范行 `[4, 7, 11, 14]`，第 1 层首切点 `[3]` 且向上离开（`z1[0..3]`，`GG₁ = 17`）；
第 0 层最后已定块（`row0.dropLast` 末块，同时也是 `z1` 覆盖的第 `j₁ - 1 = 2` 块 `[7, 11)`）
同样向上离开，其前枢 `z0[8..11]` 满足 `GG₀ = 26 > 17 = GG₁`。
成因：块 2 起笔方向 `.down` 与 `z1.a` 方向 `.up` 相反，被 `z1.zSegs` 排除。
（另见 `tenorGG1GtGG0_15`：`GG₁ = 18 > 11 = GG₀`，说明 `GG₁` 与 `GG₀` 一般无固定偏序。）

正面修正条件见 `ChanLab.Proved.Tower.TenorNesting.layer1_GG_ge_lower_GG_of_sameDir_block`：
当该第 0 层块位于 `z1` 覆盖的某条同向粗段内时，恒有 `GG₀ ≤ GG₁`。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

@[expose] public section

/-- 被否证陈述（T2 第一半猜想：向上离开时 `GG₁ ≥ GG₀`）：
当第 1 层首块向上离开且第 0 层最后已定块（`row0.dropLast` 末块，下标 `k` 对应边界 `[bStart, bEnd)`）
的前枢 `z0` 也向上离开时，恒有 `z0.zZone.hull.hi ≤ z1.zZone.hull.hi`（`GG₀ ≤ GG₁`）。 -/
def Layer1GGGeSettledL0GG : Prop :=
  ∀ (zz : Zigzag Nat) (up : Stage Nat) (seed1 j1 k bStart bEnd seed0 : Nat)
    (z1 z0 : Center Nat) (lv1 lv0 : Seg Nat),
    let row0 := walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0
    layer1StageOf zz.toAltSeq = some up →
    (walkRow (carryNineRule CarryNineParams.default) 1 up.items [] 0).head? = some j1 →
    firstSeedFrom up.items 0 = some seed1 →
    Center.window? up.items seed1 j1 = some z1 →
    up.items[j1]? = some lv1 →
    z1.leavesUp lv1 →
    row0.length ≥ 2 →
    k = row0.length - 2 →
    up.raw[k]? = some bStart →
    up.raw[k + 1]? = some bEnd →
    firstSeedFrom zz.toAltSeq.items bStart = some seed0 →
    Center.window? zz.toAltSeq.items seed0 bEnd = some z0 →
    zz.toAltSeq.items[bEnd]? = some lv0 →
    z0.leavesUp lv0 →
    z0.zZone.hull.hi ≤ z1.zZone.hull.hi

end

public section

/-- 内核否定证明：以 15 段反例 `tenorGG1LtGG0_15` 否证 `Layer1GGGeSettledL0GG`。 -/
theorem Layer1GGGeSettledL0GG_refuted : ¬ Layer1GGGeSettledL0GG := by
  intro h
  have hwit := tenorGG1LtGG0_15_kernel
  cases hup : layer1StageOf tenorGG1LtGG0_15.toAltSeq with
  | none =>
    have h1 := hwit.2.2.1; rw [hup] at h1; cases h1
  | some up =>
    have h1 := hwit.2.2.1; rw [hup] at h1; simp only [Option.bind_some] at h1
    cases hz1 : Center.window? up.items 0 3 with
    | none => rw [hz1] at h1; cases h1
    | some z1 =>
      cases hlv1 : up.items[3]? with
      | none => rw [hz1, hlv1] at h1; cases h1
      | some lv1 =>
        rw [hz1, hlv1] at h1
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        have hhead1 : (walkRow (carryNineRule CarryNineParams.default) 1 up.items [] 0).head? = some 3 := by
          rw [h1.1]; rfl
        have hup1 : z1.leavesUp lv1 := of_decide_eq_true h1.2.2
        have hseed1 : firstSeedFrom up.items 0 = some 0 := by
          have hwf1 := window?_info hz1
          have hwin3 : (Center.window? up.items 0 3).isSome = true := by rw [hz1]; rfl
          unfold firstSeedFrom
          have hlen_pos : 0 < up.items.length := by omega
          have hhead : ((List.range (up.items.length - 0)).map (0 + ·)) =
              0 :: ((List.range (up.items.length - 1)).map (fun x => x + 1)) := by
            cases hlen : up.items.length with
            | zero => omega
            | succ n =>
              simp [List.range_succ_eq_map]
          rw [hhead, List.find?_cons_of_pos (by simpa using hwin3)]
        have hraw_eq : up.raw = [0, 4, 7, 11, 14] := by
          unfold layer1StageOf at hup
          dsimp only at hup
          rw [hwit.2.1] at hup
          cases hasc : (Stage.bottom tenorGG1LtGG0_15.toAltSeq).ascend .firstSegment [0, 4, 7, 11, 14] with
          | none => rw [hasc] at hup; cases hup
          | some pair =>
            rw [hasc] at hup
            simp only [Option.map_some, Option.some.injEq] at hup
            subst hup
            unfold Stage.ascend at hasc
            split at hasc
            · cases hasc
            · simp only [Option.bind_eq_bind] at hasc
              cases hmap : (([0, 4, 7, 11, 14].map (fun j => (Stage.bottom tenorGG1LtGG0_15.toAltSeq).raw.idxOf j)).zip
                  ([0, 4, 7, 11, 14].map (fun j => (Stage.bottom tenorGG1LtGG0_15.toAltSeq).raw.idxOf j)).tail).mapM
                  (fun p => BlockRule.coarsen (Stage.bottom tenorGG1LtGG0_15.toAltSeq).items p.1 p.2 .firstSegment) with
              | none => rw [hmap] at hasc; cases hasc
              | some bs =>
                rw [hmap] at hasc
                simp only [Option.bind_some, Option.some.injEq] at hasc
                rw [← hasc]
        have hbS : up.raw[2]? = some 7 := by rw [hraw_eq]; rfl
        have hbE : up.raw[3]? = some 11 := by rw [hraw_eq]; rfl
        cases hz0 : Center.window? tenorGG1LtGG0_15.toAltSeq.items 8 11 with
        | none =>
          have h2 := hwit.2.2.2.2; rw [hz0] at h2; cases h2
        | some z0 =>
          have h2 := hwit.2.2.2.2; rw [hz0] at h2
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
          cases hlv0 : tenorGG1LtGG0_15.toAltSeq.items[11]? with
          | none => rw [hlv0] at h2; cases h2.2
          | some lv0 =>
            rw [hlv0] at h2
            have hup0 : z0.leavesUp lv0 := of_decide_eq_true h2.2
            have hle := h tenorGG1LtGG0_15 up 0 3 2 7 11 8 z1 z0 lv1 lv0 hup hhead1 hseed1 hz1 hlv1 hup1
              (by rw [hwit.2.1]; decide) (by rw [hwit.2.1]; rfl) hbS hbE hwit.2.2.2.1 hz0 hlv0 hup0
            rw [h2.1, h1.2.1] at hle
            omega

end

end ChanLab.Tower
