module

public import ChanLab.Proved.Tower.TenorStopLoss

/-!
# 多级别价位嵌套与大一级结构保护价位内核判例（#2634 猜想第三批辛）

本模块以 `decide +kernel` 核验猜想第三批辛全部最短反例与锐度见证：
1. `tenorNestingMin10`（10 段 `[0, 1, 0, 3, 2, 4, 0, 1, 0, 3, 2]`）：
   T1 绝对最短反例（9 段及以内由 `walkRow_length_le_two_of_le_nine` 保证无第 1 层中枢），
   第 0 层规范行 `[3, 6, 9]`，第 1 层中枢 `0..3` 的 `zZone = [0, 3]`，
   而块 1（`3..6`，与 `z1.a` 反向）内第 0 层中枢的 `zZone = [0, 4]`，`4 > 3`；
2. `tenorNestingCanon13`（13 段 `[0, 2, 0, 6, 4, 12, 0, 2, 0, 10, 9, 10, 7, 8]`）：
   T1 规范行首块加强反例，第 1 层首切点 `row1 = [3]`（向上离开），`z1[0..3]` 的 `zZone = [0, 10]`，
   而块 1（`3..6`）内第 0 层中枢的 `zZone = [0, 12]`，`12 > 10`；
3. `tenorGG1LtGG0_15`（15 段 `[16, 17, 12, 14, 8, 10, 9, 16, 15, 23, 19, 26, 24, 25, 17, 18]`）：
   T2 反例，第 1 层向上离开（`row1 = [3]`，`GG₁ = 17`），第 0 层最后已定块（块 2 `[7, 11)`，
   同为 `z1` 覆盖末块且向上离开）前枢 `GG₀ = 26`，满足 `GG₁ = 17 < 26 = GG₀`；
4. `tenorGG1GtGG0_15`（15 段 `[18, 11, 12, 5, 6, 3, 11, 7, 11, 8, 14, 13, 19, 18, 25, 23]`）：
   T2 对照见证，第 1 层向上离开（`row1 = [3]`，`GG₁ = 18`），第 0 层最后已定块（块 2 `[6, 10)`，
   向上离开）前枢 `GG₀ = 11 < 18 = GG₁`，而未定末块（块 3 `[10, 14)`，向上离开）前枢 `GG₀ = 25 > 18 = GG₁`；
5. `tenorStopGeGG1_22`（22 段）及其 16 段前缀 `tenorStopGeGG1_16`：
   T2 价位锐度反例，从 `q₁ = 12` 起所有底层段均满足 `≥ 24 = GG₁`（允许触及 `GG₁`），第 1 层首切点由 `4` 改写为 `7`；
6. `tenorStopSkipQ1_23`（23 段）及其 17 段前缀 `tenorStopSkipQ1_17`：
   T2 起点锐度反例，仅 `p_{q₁+1} = 24 = GG₁`，从 `p_{q₁+2}` 起所有底层端点均严格高于 `24 = GG₁`，
   第 1 层首切点仍由 `4` 改写为 `7`（证明 `zigzag_layer1_structural_stop_up_endpoints` 的起点 `p_{q₁+1}` 为精确最紧边界）；
7. `tenorT3BadMech1_23`（23 段）及其 20 段前缀 `tenorT3BadMech1_20`：
   T3 机制一反例（价位倒挂 `GG₀ = 12 < 20 = GG₁`），两层均向上离开，第 0 层最后已定块 `[12, 16)` 切点不变，
   从 `16` 起所有底层段均严格高于 `GG₀ = 12`（从未触及 `GG₀`），第 1 层首切点仍由 `4` 改写为 `7`；
8. `tenorT3BadMech2_23`（23 段）及其 20 段前缀 `tenorT3BadMech2_20`：
   T3 机制二反例（时间错位 `q₁ = 12 < 16 = j₀`，即便 `GG₁ = 12 ≤ 14 = GG₀`），
   两层均向上离开，第 0 层最后已定块 `[12, 16)` 切点不变且从 `16` 起所有底层段均严格高于 `GG₀ = 14 ≥ GG₁ = 12`，
   因 `[12, 16)` 内部触及 `8 ≤ 12 = GG₁`，第 1 层首切点仍由 `4` 改写为 `7`。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower

universe u

@[expose] public section

/-- T1 绝对最短反例（10 段）。 -/
def tenorNestingMin10 : Zigzag Nat :=
  ⟨⟨prices [0, 1, 0, 3, 2, 4, 0, 1, 0, 3, 2], by decide +kernel⟩, by decide +kernel⟩

/-- T1 规范行首块反例（13 段）。 -/
def tenorNestingCanon13 : Zigzag Nat :=
  ⟨⟨prices [0, 2, 0, 6, 4, 12, 0, 2, 0, 10, 9, 10, 7, 8], by decide +kernel⟩, by decide +kernel⟩

/-- T2 反例（15 段，`GG₁ = 17 < 26 = GG₀`，最后已定块与 `z1` 覆盖末块同为块 2 `[7, 11)`）。 -/
def tenorGG1LtGG0_15 : Zigzag Nat :=
  ⟨⟨prices [16, 17, 12, 14, 8, 10, 9, 16, 15, 23, 19, 26, 24, 25, 17, 18], by decide +kernel⟩, by decide +kernel⟩

/-- T2 对照见证（15 段，最后已定块 `GG₀ = 11 < 18 = GG₁`，未定末块 `GG₀ = 25 > 18 = GG₁`）。 -/
def tenorGG1GtGG0_15 : Zigzag Nat :=
  ⟨⟨prices [18, 11, 12, 5, 6, 3, 11, 7, 11, 8, 14, 13, 19, 18, 25, 23], by decide +kernel⟩, by decide +kernel⟩

/-- T2 价位锐度反例（22 段，`≥ GG₁ = 24` 仍改写 `4 → 7`）。 -/
def tenorStopGeGG1_22 : Zigzag Nat :=
  ⟨⟨prices [24, 8, 12, 0, 4, 0, 12, 8, 12, 0, 4, 0, 28, 26, 27, 24, 25, 24, 28, 27, 28, 25, 26],
    by decide +kernel⟩, by decide +kernel⟩

/-- `tenorStopGeGG1_22` 的 16 段前缀（第 1 层首切点 `4`，`q₁ = 12`，`GG₁ = 24`）。 -/
def tenorStopGeGG1_16 : Zigzag Nat :=
  ⟨⟨prices [24, 8, 12, 0, 4, 0, 12, 8, 12, 0, 4, 0, 28, 26, 27, 24, 25],
    by decide +kernel⟩, by decide +kernel⟩

/-- T2 起点锐度反例（23 段，跳过 `p_{q₁+1} = 24 = GG₁`，其后端点全严格高于 `24`，仍改写 `4 → 7`）。 -/
def tenorStopSkipQ1_23 : Zigzag Nat :=
  ⟨⟨prices [24, 8, 12, 0, 4, 0, 12, 8, 12, 0, 4, 0, 28, 24, 27, 26, 33, 31, 32, 29, 30, 29, 33, 32],
    by decide +kernel⟩, by decide +kernel⟩

/-- `tenorStopSkipQ1_23` 的 17 段前缀（第 1 层首切点 `4`，`q₁ = 12`，`GG₁ = 24`）。 -/
def tenorStopSkipQ1_17 : Zigzag Nat :=
  ⟨⟨prices [24, 8, 12, 0, 4, 0, 12, 8, 12, 0, 4, 0, 28, 24, 27, 26, 33, 31],
    by decide +kernel⟩, by decide +kernel⟩

/-- T3 机制一反例（23 段，`GG₀ = 12 < 20 = GG₁`，第 0 层最后已定块切点不变且从未触及 `GG₀`，第 1 层改写 `4 → 7`）。 -/
def tenorT3BadMech1_23 : Zigzag Nat :=
  ⟨⟨prices [20, 4, 6, 0, 2, 0, 6, 4, 6, 0, 2, 0, 12, 8, 10, 8, 16, 15, 16, 13, 14, 13, 18, 16],
    by decide +kernel⟩, by decide +kernel⟩

/-- `tenorT3BadMech1_23` 的 20 段前缀。 -/
def tenorT3BadMech1_20 : Zigzag Nat :=
  ⟨⟨prices [20, 4, 6, 0, 2, 0, 6, 4, 6, 0, 2, 0, 12, 8, 10, 8, 16, 15, 16, 13, 14],
    by decide +kernel⟩, by decide +kernel⟩

/-- T3 机制二反例（23 段，`GG₁ = 12 ≤ 14 = GG₀` 但 `q₁ = 12 < 16 = j₀`，从 `16` 起全严格高于 `GG₀`，第 1 层仍改写 `4 → 7`）。 -/
def tenorT3BadMech2_23 : Zigzag Nat :=
  ⟨⟨prices [12, 4, 6, 0, 2, 0, 6, 4, 6, 0, 2, 0, 12, 8, 14, 12, 18, 17, 18, 15, 16, 15, 18, 17],
    by decide +kernel⟩, by decide +kernel⟩

/-- `tenorT3BadMech2_23` 的 20 段前缀。 -/
def tenorT3BadMech2_20 : Zigzag Nat :=
  ⟨⟨prices [12, 4, 6, 0, 2, 0, 6, 4, 6, 0, 2, 0, 12, 8, 14, 12, 18, 17, 18, 15, 16],
    by decide +kernel⟩, by decide +kernel⟩

/-- 辅助读数：由底层 `AltSeq P` 经默认九段规则第 0 层规范行粗化出第 1 层 `Stage P`。 -/
def layer1StageOf {P : Type u} [LinearOrder P] (base : AltSeq P) : Option (Stage P) :=
  let row0 := walkRow (carryNineRule CarryNineParams.default) 0 base.items [] 0
  ((Stage.bottom base).ascend .firstSegment (0 :: row0)).map Prod.snd

end

public section

/-- 内核见证 1：10 段绝对最短反例 `tenorNestingMin10` 否证 T1（`z1.zZone` 区间嵌套）。 -/
theorem tenorNestingMin10_kernel :
    tenorNestingMin10.toAltSeq.items.length = 10 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 tenorNestingMin10.toAltSeq.items [] 0 = [3, 6, 9] ∧
    ((layer1StageOf tenorNestingMin10.toAltSeq).bind fun up =>
      (Center.window? up.items 0 3).map fun z1 =>
        (up.raw[0]?, up.raw[3]?, z1.zZone.hull.lo, z1.zZone.hull.hi)) =
      some (some 0, some 9, 0, 3) ∧
    ((Center.window? tenorNestingMin10.toAltSeq.items 3 6).map fun z0 =>
      (z0.zZone.hull.lo, z0.zZone.hull.hi)) = some (0, 4) := by
  decide +kernel

/-- 内核见证 2：13 段反例 `tenorNestingCanon13` 说明即使限定为第 1 层规范行首块前枢，T1 仍不成立。 -/
theorem tenorNestingCanon13_kernel :
    tenorNestingCanon13.toAltSeq.items.length = 13 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 tenorNestingCanon13.toAltSeq.items [] 0 = [3, 6, 9, 12] ∧
    ((layer1StageOf tenorNestingCanon13.toAltSeq).bind fun up =>
      (Center.window? up.items 0 3).map fun z1 =>
        (walkRow (carryNineRule CarryNineParams.default) 1 up.items [] 0,
         z1.zZone.hull.lo, z1.zZone.hull.hi)) =
      some ([3], 0, 10) ∧
    ((Center.window? tenorNestingCanon13.toAltSeq.items 3 6).map fun z0 =>
      (z0.zZone.hull.lo, z0.zZone.hull.hi)) = some (0, 12) := by
  decide +kernel

/-- 内核见证 3：15 段反例 `tenorGG1LtGG0_15` 否证 T2 第一半（向上离开时 `GG₁ ≥ GG₀`）。 -/
theorem tenorGG1LtGG0_15_kernel :
    tenorGG1LtGG0_15.toAltSeq.items.length = 15 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 tenorGG1LtGG0_15.toAltSeq.items [] 0 = [4, 7, 11, 14] ∧
    ((layer1StageOf tenorGG1LtGG0_15.toAltSeq).bind fun up =>
      match Center.window? up.items 0 3, up.items[3]? with
      | some z1, some lv1 =>
        some (walkRow (carryNineRule CarryNineParams.default) 1 up.items [] 0,
              z1.zZone.hull.hi, decide (z1.leavesUp lv1))
      | _, _ => none) = some ([3], 17, true) ∧
    firstSeedFrom tenorGG1LtGG0_15.toAltSeq.items 7 = some 8 ∧
    ((Center.window? tenorGG1LtGG0_15.toAltSeq.items 8 11).map fun z0 =>
      (z0.zZone.hull.hi,
       match tenorGG1LtGG0_15.toAltSeq.items[11]? with
       | some lv0 => decide (z0.leavesUp lv0)
       | none => false)) = some (26, true) := by
  decide +kernel

/-- 内核见证 4：15 段对照见证 `tenorGG1GtGG0_15` 展示最后已定块 `GG₁ = 18 > 11 = GG₀`
与未定末块 `GG₁ = 18 < 25 = GG₀` 并存（说明 `GG₁` 与 `GG₀` 无固定偏序）。 -/
theorem tenorGG1GtGG0_15_kernel :
    tenorGG1GtGG0_15.toAltSeq.items.length = 15 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 tenorGG1GtGG0_15.toAltSeq.items [] 0 = [3, 6, 10, 14] ∧
    ((layer1StageOf tenorGG1GtGG0_15.toAltSeq).bind fun up =>
      match Center.window? up.items 0 3, up.items[3]? with
      | some z1, some lv1 =>
        some (walkRow (carryNineRule CarryNineParams.default) 1 up.items [] 0,
              z1.zZone.hull.hi, decide (z1.leavesUp lv1))
      | _, _ => none) = some ([3], 18, true) ∧
    ((Center.window? tenorGG1GtGG0_15.toAltSeq.items 6 10).map (·.zZone.hull.hi)) = some 11 ∧
    ((Center.window? tenorGG1GtGG0_15.toAltSeq.items 11 14).map (·.zZone.hull.hi)) = some 25 := by
  decide +kernel

/-- 内核见证 5：22 段反例 `tenorStopGeGG1_22` 证明 T2 底层保护价位不能放宽为 `≥ GG₁`。 -/
theorem tenorStopGeGG1_22_kernel :
    tenorStopGeGG1_16.toAltSeq.items <+: tenorStopGeGG1_22.toAltSeq.items ∧
    tenorStopGeGG1_22.toAltSeq.items.length = 22 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 tenorStopGeGG1_16.toAltSeq.items [] 0 = [3, 6, 9, 12, 15] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 tenorStopGeGG1_22.toAltSeq.items [] 0 = [3, 6, 9, 12, 15, 18, 21] ∧
    ((layer1StageOf tenorStopGeGG1_16.toAltSeq).bind fun up =>
      match Center.window? up.items 0 4, up.items[4]? with
      | some z1, some lv1 =>
        some (walkRow (carryNineRule CarryNineParams.default) 1 up.items [] 0,
              up.raw[4]?, z1.zZone.hull.hi, decide (z1.leavesUp lv1))
      | _, _ => none) = some ([4], some 12, 24, true) ∧
    ((layer1StageOf tenorStopGeGG1_22.toAltSeq).map fun up =>
      walkRow (carryNineRule CarryNineParams.default) 1 up.items [] 0) = some [7] ∧
    (tenorStopGeGG1_22.toAltSeq.items.drop 12).all (fun s => decide (24 ≤ s.range.lo)) = true := by
  decide +kernel

/-- 内核见证 6：23 段反例 `tenorStopSkipQ1_23` 证明 T2 端点保护不能跳过 `ys[q₁].zigEnd`（即 `p_{q₁+1}`）。 -/
theorem tenorStopSkipQ1_23_kernel :
    tenorStopSkipQ1_17.toAltSeq.items <+: tenorStopSkipQ1_23.toAltSeq.items ∧
    tenorStopSkipQ1_23.toAltSeq.items.length = 23 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 tenorStopSkipQ1_17.toAltSeq.items [] 0 = [3, 6, 9, 12, 16] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 tenorStopSkipQ1_23.toAltSeq.items [] 0 = [3, 6, 9, 12, 16, 19, 22] ∧
    ((layer1StageOf tenorStopSkipQ1_17.toAltSeq).bind fun up =>
      match Center.window? up.items 0 4, up.items[4]? with
      | some z1, some lv1 =>
        some (walkRow (carryNineRule CarryNineParams.default) 1 up.items [] 0,
              up.raw[4]?, z1.zZone.hull.hi, decide (z1.leavesUp lv1))
      | _, _ => none) = some ([4], some 12, 24, true) ∧
    ((layer1StageOf tenorStopSkipQ1_23.toAltSeq).map fun up =>
      walkRow (carryNineRule CarryNineParams.default) 1 up.items [] 0) = some [7] ∧
    (tenorStopSkipQ1_23.toAltSeq.items.drop 13).all (fun s => decide (24 < s.zigEnd)) = true := by
  decide +kernel

/-- 内核见证 7：23 段反例 `tenorT3BadMech1_23` 否证 T3（机制一：价位倒挂 `GG₀ = 12 < 20 = GG₁`）。 -/
theorem tenorT3BadMech1_23_kernel :
    tenorT3BadMech1_20.toAltSeq.items <+: tenorT3BadMech1_23.toAltSeq.items ∧
    tenorT3BadMech1_23.toAltSeq.items.length = 23 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 tenorT3BadMech1_20.toAltSeq.items [] 0 =
      [3, 6, 9, 12, 16, 19] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 tenorT3BadMech1_23.toAltSeq.items [] 0 =
      [3, 6, 9, 12, 16, 19, 22] ∧
    ((layer1StageOf tenorT3BadMech1_20.toAltSeq).bind fun up =>
      match Center.window? up.items 0 4, up.items[4]? with
      | some z1, some lv1 =>
        some (walkRow (carryNineRule CarryNineParams.default) 1 up.items [] 0,
              up.raw[4]?, z1.zZone.hull.hi, decide (z1.leavesUp lv1))
      | _, _ => none) = some ([4], some 12, 20, true) ∧
    ((layer1StageOf tenorT3BadMech1_23.toAltSeq).map fun up =>
      walkRow (carryNineRule CarryNineParams.default) 1 up.items [] 0) = some [7] ∧
    firstSeedFrom tenorT3BadMech1_20.toAltSeq.items 12 = some 12 ∧
    ((Center.window? tenorT3BadMech1_20.toAltSeq.items 12 16).map fun z0 =>
      (z0.zZone.hull.hi,
       match tenorT3BadMech1_20.toAltSeq.items[16]? with
       | some lv0 => decide (z0.leavesUp lv0)
       | none => false)) = some (12, true) ∧
    (tenorT3BadMech1_23.toAltSeq.items.drop 16).all (fun s => decide (12 < s.range.lo)) = true := by
  decide +kernel

/-- 内核见证 8：23 段反例 `tenorT3BadMech2_23` 展示机制二（时间错位 `q₁ = 12 < 16 = j₀`，
即便 `GG₁ = 12 ≤ 14 = GG₀` 且从 `16` 起从未触及 `GG₀`，第 1 层仍改写 `4 → 7`）。 -/
theorem tenorT3BadMech2_23_kernel :
    tenorT3BadMech2_20.toAltSeq.items <+: tenorT3BadMech2_23.toAltSeq.items ∧
    tenorT3BadMech2_23.toAltSeq.items.length = 23 ∧
    walkRow (carryNineRule CarryNineParams.default) 0 tenorT3BadMech2_20.toAltSeq.items [] 0 =
      [3, 6, 9, 12, 16, 19] ∧
    walkRow (carryNineRule CarryNineParams.default) 0 tenorT3BadMech2_23.toAltSeq.items [] 0 =
      [3, 6, 9, 12, 16, 19, 22] ∧
    ((layer1StageOf tenorT3BadMech2_20.toAltSeq).bind fun up =>
      match Center.window? up.items 0 4, up.items[4]? with
      | some z1, some lv1 =>
        some (walkRow (carryNineRule CarryNineParams.default) 1 up.items [] 0,
              up.raw[4]?, z1.zZone.hull.hi, decide (z1.leavesUp lv1))
      | _, _ => none) = some ([4], some 12, 12, true) ∧
    ((layer1StageOf tenorT3BadMech2_23.toAltSeq).map fun up =>
      walkRow (carryNineRule CarryNineParams.default) 1 up.items [] 0) = some [7] ∧
    firstSeedFrom tenorT3BadMech2_20.toAltSeq.items 12 = some 12 ∧
    ((Center.window? tenorT3BadMech2_20.toAltSeq.items 12 16).map fun z0 =>
      (z0.zZone.hull.hi,
       match tenorT3BadMech2_20.toAltSeq.items[16]? with
       | some lv0 => decide (z0.leavesUp lv0)
       | none => false)) = some (14, true) ∧
    (tenorT3BadMech2_23.toAltSeq.items.drop 16).all (fun s => decide (14 < s.range.lo)) = true := by
  decide +kernel

end

end ChanLab.Tower
