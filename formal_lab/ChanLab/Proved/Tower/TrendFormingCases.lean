module

public import ChanLab.Proved.Tower.TrendFormingReliability

/-!
# 第 107 课趋势形成判据的内核判例（#2634 猜想第二批戊）

本模块给出 `decide +kernel` 核验的最短反例与分离见证：
1. **原陈述 (b) 最短 7 段反例**（`atCutAboveGGWitness7` 与前缀 `atCutAboveGGPrefix6`）：
   价位 `[3, 0, 1, 0, 4, 2, 5, 4]`（7 段，理论最短；3 至 6 段不存在满足前件与后枢同时成立的折线）。
   在 6 段前缀上 `TrendFormingProspect` 为真（首枢 `z = [0..4)`，`core = [0, 1]`，教义外缘 `GG = 3`），
   `atCut = 6` 之后的末段 `ys[6] = [4, 5]` 两端严格高于 `GG = 3`；但因第三类回试段 `ys[4] = [2, 4]` 的低点
   `2 ≤ 3 = GG` 已落在 `GG` 之下，延长至 7 段后首个后枢最大窗口 `next = [4..7)` 与 `z` 的 `relPos` 为 `.expansionUp`
   （非 `.separatedUp`）。并附下跌对偶最短 7 段反例。
2. **保护价位锐度最短 7 段反例**（`guardGeGGWitness7` 与前缀 `guardGeGGPrefix6`）：
   价位 `[1, 0, 1, 0, 3, 2, 4, 1]`（7 段）。从离开后回试段 `k + 1 = 4` 起全部段（含回试段 `ys[4] = [2, 3]`、
   `ys[5] = [2, 4]`、`ys[6] = [1, 4]`）皆满足 `GG = 1 ≤ s.range.lo`，仅末段恰触 `GG = 1`，
   即已使首个后枢最大窗口 `next = [4..7)` 落入 `.expansionUp`。证明严格不等式 `GG <` 不可放宽为 `GG ≤`。
3. **非 Z 段跌破 `GG` 仍保持 `.separatedUp` 最短 9 段见证**（`nonZDipStillSepWitness9`）：
   价位 `[3, 0, 1, 0, 5, 4, 7, 6, 7, 2]`（9 段；3 至 8 段全量无此现象）。
   `n = k + 2 = 5` 起偶数长后枢 `next = [5..9)` 的末段 `ys[8] = [2, 7]` 为非 Z 段，虽已跌破 `GG = 3`，
   因教义外缘 `zZone` 只读 Z 段 `[ys[5], ys[7]]`，`relPos z.zZone next.zZone` 仍为 `.separatedUp`。
4. **(c) 问无新高仍趋势确立最短 7 段分离见证**（`noNewHighSepWitness7`）：
   价位 `[1, 0, 1, 0, 3, 2, 3, 2]`（7 段）。`TrendFormingNoNewHigh` 为真、原版 `TrendFormingProspect` 为假
   （回试后上涨段未创出离开段新高），但首个后枢仍为 `.separatedUp`，表明新高子句既非结局二分前提也非趋势确立必要条件。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower

@[expose] public section

/-- 原陈述 (b) 最短 7 段反例（上涨，`[3, 0, 1, 0, 4, 2, 5, 4]`）。 -/
def atCutAboveGGWitness7 : Zigzag Nat :=
  ⟨⟨prices [3, 0, 1, 0, 4, 2, 5, 4], by decide +kernel⟩, by decide +kernel⟩

/-- `atCutAboveGGWitness7` 的 6 段前缀（`atCut = 6` 处 `TrendFormingProspect` 为真）。 -/
def atCutAboveGGPrefix6 : Zigzag Nat :=
  ⟨⟨prices [3, 0, 1, 0, 4, 2, 5], by decide +kernel⟩, by decide +kernel⟩

/-- 原陈述 (b) 最短 7 段反例的前枢 `z = Center.window? xs 0 4`（`core = [0, 1]`，`GG = 3`）。 -/
def atCutAboveGGCenter : Center Nat :=
  match _h : Center.window? atCutAboveGGPrefix6.toAltSeq.items 0 4 with
  | some z => z
  | none => by exfalso; exact absurd _h (by decide +kernel)

/-- 原陈述 (b) 最短 7 段反例的后枢最大窗口 `next = Center.window? ys 4 7`。 -/
def atCutAboveGGNext : Center Nat :=
  match _h : Center.window? atCutAboveGGWitness7.toAltSeq.items 4 7 with
  | some z => z
  | none => by exfalso; exact absurd _h (by decide +kernel)

/-- 保护价位锐度（`≥ GG` 允许相触）最短 7 段反例（上涨，`[1, 0, 1, 0, 3, 2, 4, 1]`）。 -/
def guardGeGGWitness7 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 3, 2, 4, 1], by decide +kernel⟩, by decide +kernel⟩

/-- `guardGeGGWitness7` 的 6 段前缀（`atCut = 6` 处 `TrendFormingProspect` 为真）。 -/
def guardGeGGPrefix6 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 3, 2, 4], by decide +kernel⟩, by decide +kernel⟩

/-- `guardGeGGWitness7` 的前枢 `z = Center.window? xs 0 4`（`core = [0, 1]`，`GG = 1`）。 -/
def guardGeGGCenter : Center Nat :=
  match _h : Center.window? guardGeGGPrefix6.toAltSeq.items 0 4 with
  | some z => z
  | none => by exfalso; exact absurd _h (by decide +kernel)

/-- `guardGeGGWitness7` 的后枢最大窗口 `next = Center.window? ys 4 7`。 -/
def guardGeGGNext : Center Nat :=
  match _h : Center.window? guardGeGGWitness7.toAltSeq.items 4 7 with
  | some z => z
  | none => by exfalso; exact absurd _h (by decide +kernel)

/-- 非 Z 段跌破 `GG` 仍保持 `.separatedUp` 的最短 9 段见证（`[3, 0, 1, 0, 5, 4, 7, 6, 7, 2]`）。 -/
def nonZDipStillSepWitness9 : Zigzag Nat :=
  ⟨⟨prices [3, 0, 1, 0, 5, 4, 7, 6, 7, 2], by decide +kernel⟩, by decide +kernel⟩

/-- `nonZDipStillSepWitness9` 的前枢 `z = Center.window? ys 0 4`（`GG = 3`）。 -/
def nonZDipStillSepCenter : Center Nat :=
  match _h : Center.window? nonZDipStillSepWitness9.toAltSeq.items 0 4 with
  | some z => z
  | none => by exfalso; exact absurd _h (by decide +kernel)

/-- `nonZDipStillSepWitness9` 的后枢最大窗口 `next = Center.window? ys 5 9`。 -/
def nonZDipStillSepNext : Center Nat :=
  match _h : Center.window? nonZDipStillSepWitness9.toAltSeq.items 5 9 with
  | some z => z
  | none => by exfalso; exact absurd _h (by decide +kernel)

/-- (c) 问分离见证（7 段，`[1, 0, 1, 0, 3, 2, 3, 2]`）：去掉新高为真、原版为假，仍走出 `.separatedUp`。 -/
def noNewHighSepWitness7 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 3, 2, 3, 2], by decide +kernel⟩, by decide +kernel⟩

/-- `noNewHighSepWitness7` 的前枢 `z = Center.window? ys 0 4`（`GG = 1`）。 -/
def noNewHighSepCenter : Center Nat :=
  match _h : Center.window? noNewHighSepWitness7.toAltSeq.items 0 4 with
  | some z => z
  | none => by exfalso; exact absurd _h (by decide +kernel)

/-- `noNewHighSepWitness7` 的后枢最大窗口 `next = Center.window? ys 4 7`。 -/
def noNewHighSepNext : Center Nat :=
  match _h : Center.window? noNewHighSepWitness7.toAltSeq.items 4 7 with
  | some z => z
  | none => by exfalso; exact absurd _h (by decide +kernel)

end

public section

/-- 内核判例（原陈述 (b) 最短 7 段反例）：
6 段前缀上 `TrendFormingProspect` 为真、首枢最大窗口为 `[0..4)` 且 `GG = 3`；
延长至 7 段后 `atCut = 6` 之后唯一段 `[4, 5]` 严格高于 `GG = 3`，但首个后枢最大窗口 `[4..7)` 的 `relPos` 为 `.expansionUp`。 -/
theorem atCutAboveGGWitness7_kernel :
    atCutAboveGGPrefix6.toAltSeq.items <+: atCutAboveGGWitness7.toAltSeq.items ∧
    atCutAboveGGPrefix6.toAltSeq.items.length = 6 ∧
    atCutAboveGGWitness7.toAltSeq.items.length = 7 ∧
    firstSeedFrom atCutAboveGGPrefix6.toAltSeq.items 0 = some 0 ∧
    extRun atCutAboveGGPrefix6.toAltSeq.items 0 = 4 ∧
    Center.window? atCutAboveGGPrefix6.toAltSeq.items 0 4 = some atCutAboveGGCenter ∧
    atCutAboveGGCenter.zZone.hull.hi = 3 ∧
    TrendFormingProspect atCutAboveGGPrefix6.toAltSeq.items [atCutAboveGGCenter] .up 6 = true ∧
    atCutAboveGGCenter.departureIndex? .up (atCutAboveGGPrefix6.toAltSeq.items.take 6) = some 3 ∧
    firstSeedFrom atCutAboveGGWitness7.toAltSeq.items 4 = some 4 ∧
    extRun atCutAboveGGWitness7.toAltSeq.items 4 = 3 ∧
    Center.window? atCutAboveGGWitness7.toAltSeq.items 4 7 = some atCutAboveGGNext ∧
    (atCutAboveGGWitness7.toAltSeq.items.drop 6).all
      (fun s => decide (atCutAboveGGCenter.zZone.hull.hi < s.range.lo)) = true ∧
    relPos atCutAboveGGCenter.zZone atCutAboveGGNext.zZone = .expansionUp := by
  decide +kernel

/-- 内核判例（保护价位锐度 `≥ GG` 最短 7 段反例）：
从离开后回试段 `k + 1 = 4` 起全部段均满足 `GG = 1 ≤ s.range.lo`（仅末段触及 `GG = 1`），
首个后枢最大窗口 `[4..7)` 仍落入 `.expansionUp`。 -/
theorem guardGeGGWitness7_kernel :
    guardGeGGPrefix6.toAltSeq.items <+: guardGeGGWitness7.toAltSeq.items ∧
    guardGeGGPrefix6.toAltSeq.items.length = 6 ∧
    guardGeGGWitness7.toAltSeq.items.length = 7 ∧
    firstSeedFrom guardGeGGPrefix6.toAltSeq.items 0 = some 0 ∧
    extRun guardGeGGPrefix6.toAltSeq.items 0 = 4 ∧
    Center.window? guardGeGGPrefix6.toAltSeq.items 0 4 = some guardGeGGCenter ∧
    guardGeGGCenter.zZone.hull.hi = 1 ∧
    TrendFormingProspect guardGeGGPrefix6.toAltSeq.items [guardGeGGCenter] .up 6 = true ∧
    guardGeGGCenter.departureIndex? .up (guardGeGGPrefix6.toAltSeq.items.take 6) = some 3 ∧
    firstSeedFrom guardGeGGWitness7.toAltSeq.items 4 = some 4 ∧
    extRun guardGeGGWitness7.toAltSeq.items 4 = 3 ∧
    Center.window? guardGeGGWitness7.toAltSeq.items 4 7 = some guardGeGGNext ∧
    (guardGeGGWitness7.toAltSeq.items.drop 4).all
      (fun s => decide (guardGeGGCenter.zZone.hull.hi ≤ s.range.lo)) = true ∧
    relPos guardGeGGCenter.zZone guardGeGGNext.zZone = .expansionUp := by
  decide +kernel

/-- 内核判例（非 Z 段跌破 `GG` 仍 `.separatedUp` 最短 9 段见证）：
后枢最大窗口 `[5..9)` 的末段 `ys[8]` 下沿 `2 ≤ 3 = GG`，但因其为非 Z 段，`zZone` 仍为 `.separatedUp`。 -/
theorem nonZDipStillSepWitness9_kernel :
    nonZDipStillSepWitness9.toAltSeq.items.length = 9 ∧
    Center.window? nonZDipStillSepWitness9.toAltSeq.items 0 4 = some nonZDipStillSepCenter ∧
    nonZDipStillSepCenter.zZone.hull.hi = 3 ∧
    TrendFormingProspect nonZDipStillSepWitness9.toAltSeq.items [nonZDipStillSepCenter] .up 6 = true ∧
    nonZDipStillSepCenter.departureIndex? .up (nonZDipStillSepWitness9.toAltSeq.items.take 6) = some 3 ∧
    firstSeedFrom nonZDipStillSepWitness9.toAltSeq.items 4 = some 5 ∧
    extRun nonZDipStillSepWitness9.toAltSeq.items 5 = 4 ∧
    Center.window? nonZDipStillSepWitness9.toAltSeq.items 5 9 = some nonZDipStillSepNext ∧
    (nonZDipStillSepWitness9.toAltSeq.items.extract 5 9).any
      (fun s => decide (s.range.lo ≤ nonZDipStillSepCenter.zZone.hull.hi)) = true ∧
    relPos nonZDipStillSepCenter.zZone nonZDipStillSepNext.zZone = .separatedUp := by
  decide +kernel

/-- 内核判例（(c) 问无新高分离见证，7 段）：
`TrendFormingNoNewHigh` 为真而 `TrendFormingProspect` 为假，首个后枢仍为 `.separatedUp`。 -/
theorem noNewHighSepWitness7_kernel :
    noNewHighSepWitness7.toAltSeq.items.length = 7 ∧
    Center.window? noNewHighSepWitness7.toAltSeq.items 0 4 = some noNewHighSepCenter ∧
    TrendFormingNoNewHigh noNewHighSepWitness7.toAltSeq.items [noNewHighSepCenter] .up 6 = true ∧
    TrendFormingProspect noNewHighSepWitness7.toAltSeq.items [noNewHighSepCenter] .up 6 = false ∧
    noNewHighSepCenter.departureIndex? .up (noNewHighSepWitness7.toAltSeq.items.take 6) = some 3 ∧
    firstSeedFrom noNewHighSepWitness7.toAltSeq.items 4 = some 4 ∧
    extRun noNewHighSepWitness7.toAltSeq.items 4 = 3 ∧
    Center.window? noNewHighSepWitness7.toAltSeq.items 4 7 = some noNewHighSepNext ∧
    relPos noNewHighSepCenter.zZone noNewHighSepNext.zZone = .separatedUp := by
  decide +kernel

end

end ChanLab.Tower
