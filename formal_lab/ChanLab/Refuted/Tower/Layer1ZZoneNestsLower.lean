module

public import ChanLab.Proved.Tower.TenorCases

/-!
# 已否证：第 1 层中枢教义波动区间 `[DD₁, GG₁]` 包含落入其时间范围的每个第 0 层中枢（#2634 猜想第三批辛，T1）

10 段绝对最短反例 `tenorNestingMin10`（`[0, 1, 0, 3, 2, 4, 0, 1, 0, 3, 2]`）：
由 `walkRow_length_le_two_of_le_nine` 知 9 段及以内第 1 层至多 2 段，无法构成第 1 层中枢，
故 10 段为绝对最短长度。该折线第 0 层规范行 `[3, 6, 9]` 粗化出 3 条第 1 层段：
`S₀ = (up, [0, 3])`、`S₁ = (down, [0, 4])`、`S₂ = (up, [0, 3])`。
第 1 层中枢 `z1`（`0..3`，覆盖底层 `[0, 9)`）因 `S₁` 与 `S₀` 反向而将 `S₁` 排除出 `z1.zSegs`，
其教义波动区间 `z1.zZone.hull = [0, 3]`；而落在 `[0, 9)` 内的块 1 中枢 `z0`（`3..6`）的
教义波动区间 `z0.zZone.hull = [0, 4]`，`GG₀ = 4 > 3 = GG₁`，不被 `[DD₁, GG₁]` 包含。

成立的正面条件见 `ChanLab.Proved.Tower.TenorNesting`（换全覆盖凸包 `z1.zone.hull`、
限定同向块、或限定 `z1` 全覆盖段同向）。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order

@[expose] public section

/-- 被否证陈述（T1 原陈述，教义波动区间 `zZone` 口径）：
任意 `Zigzag Nat` 上，经默认九段规则第 0 层规范行粗化得到的第 1 层 `up` 中，
任意第 1 层中枢 `z1 = Center.window? up.items p q` 的教义波动区间 `z1.zZone.hull`（`[DD₁, GG₁]`），
都包含落在其底层时间范围 `[tStart, tEnd)` 内的每个第 0 层中枢 `z0` 的教义波动区间 `z0.zZone.hull`。 -/
def Layer1ZZoneNestsLower : Prop :=
  ∀ (zz : Zigzag Nat) (up : Stage Nat) (p q tStart tEnd a b : Nat) (z1 z0 : Center Nat),
    layer1StageOf zz.toAltSeq = some up →
    Center.window? up.items p q = some z1 →
    up.raw[p]? = some tStart →
    up.raw[q]? = some tEnd →
    Center.window? zz.toAltSeq.items a b = some z0 →
    tStart ≤ a → b ≤ tEnd →
    z1.zZone.hull.contains z0.zZone.hull

end

public section

/-- 内核否定证明：以 10 段绝对最短反例 `tenorNestingMin10` 否证 `Layer1ZZoneNestsLower`。 -/
theorem Layer1ZZoneNestsLower_refuted : ¬ Layer1ZZoneNestsLower := by
  intro h
  have hwit := tenorNestingMin10_kernel
  cases hup : layer1StageOf tenorNestingMin10.toAltSeq with
  | none =>
    have h1 := hwit.2.2.1
    rw [hup] at h1
    cases h1
  | some up =>
    have h1 := hwit.2.2.1
    rw [hup] at h1
    simp only [Option.bind_some] at h1
    cases hz1 : Center.window? up.items 0 3 with
    | none => rw [hz1] at h1; cases h1
    | some z1 =>
      rw [hz1] at h1
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
      cases hz0 : Center.window? tenorNestingMin10.toAltSeq.items 3 6 with
      | none =>
        have h2 := hwit.2.2.2
        rw [hz0] at h2
        cases h2
      | some z0 =>
        have h2 := hwit.2.2.2
        rw [hz0] at h2
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2
        have hcont := h tenorNestingMin10 up 0 3 0 9 3 6 z1 z0 hup hz1 h1.1 h1.2.1 hz0 (by omega) (by omega)
        have hhi : z0.zZone.hull.hi ≤ z1.zZone.hull.hi := hcont.2
        rw [h2.2, h1.2.2.2] at hhi
        omega

end

end ChanLab.Tower
