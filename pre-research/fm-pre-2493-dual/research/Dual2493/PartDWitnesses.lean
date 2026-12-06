module

public import Dual2493.PartB3ShapeAndNucleation
public import Chan.Defs.Level.TrendType

/-!
# D 项最短规范塔见证（内核固定）与落法乙局部包装割裂反例

本模块对 D 项四个下游差异维度分别给出最短（或理论下界长度）的默认九段规范塔见证
（`ValidDecomp = true ∧ IsLocalCanonical = true`），并逐一对照现行 `.firstSegment`
与双轨 `.dualTrack` 的求值差异，同时以 30 段见证形式化证伪「仅在消费者端重标的落法乙-a」：

1. `wit_D4_divFrame`（5 段，理论最短）：块 `#0 [0, 4)` 逆向，现行不存在绑定真实历史的
   `DirectedEndpoints` / `DivFrame`，双轨下直接构造 `DivFrame rC9 1 hD4`。
2. `wit_D1_zZone`（11 段，理论最短）：块 `#2 [6, 10)` 逆向，L1 中枢 `[0, 3)` 的教义外缘
   `zZone.hull` 从 `[1, 6]`（现行）变为 `[2, 6]`（双轨）。
3. `wit_D3_thirdAndOnline`（17 段，理论最短）：块 `#4 [12, 16)` 逆向，L1 中枢的第三类破坏
   （`thirdAt` / `departureIndex?` / `destroyed`）与在线块尾（`firstOnlineBreakOrExpand?`）均改变。
4. `wit_D2_classifyTrend`（20 段，理论最短）：块 `#2 [6, 10)` 逆向，L1 双中枢的走势分类
   `classifyTrend` 从 `none`（现行中枢扩展）变为 `some .downtrend`（双轨下跌趋势）。
5. `wit_Bonus_cutsDiff_and_wrapper_splitBrain`（30 段）：双轨与现行在第 1 层切点上本身分叉
   （现行 L1 局部切点 `[0, 4]` 对应原始 `[0, 13]`，双轨 L1 局部切点 `[0, 7]` 对应原始 `[0, 29]`）；
   将现行塔切点 `[0, 4]` 强配双轨段表 `ysCutDiffDual` 会直接违反 `StageLedger.legal`
   （`rC9.rank 1 ysCutDiffDual [] 0 4 = none`），证伪消费端局部重标方案（落法乙-a）。
-/

@[expose] public section

namespace Dual2493.PartD

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Proofs.CanonicalTower
open Dual2493.PartA Dual2493.PartB1 Dual2493.PartB2.CanonicalTower Dual2493.PartB3B4

/-- 将双轨第 1 层段表按现行 `.firstSegment` 策略重标方向（保留相同的 `range` 与 `source`，
端价暂取凸包两端以构造合法 `Seg` 供不读 `entry`/`exit` 的下游消费函数对拍）。 -/
def relabelAsFirstSeg (base : List (Seg Nat)) (cuts : List Nat) (ysDual : List (Seg Nat)) : List (Seg Nat) :=
  (cuts.zip ysDual).map fun (i, s) =>
    let d := (base[i]?.map Seg.dir).getD s.dir
    match d with
    | .up => ⟨.up, s.range, s.source, s.range.lo, s.range.hi,
        ⟨le_rfl, s.range.ordered⟩, ⟨s.range.ordered, le_rfl⟩, s.range.ordered⟩
    | .down => ⟨.down, s.range, s.source, s.range.hi, s.range.lo,
        ⟨s.range.ordered, le_rfl⟩, ⟨le_rfl, s.range.ordered⟩, s.range.ordered⟩

/-- 取出塔第 1 层段表（若有第 1 层则取 `levels[1]`，若塔深恰为 1 则取 `top`）。 -/
def level1Of {r : BlockRule.{0}} {base : AltSeq Nat} (t : LevelTower r .dualTrack base) : List (Seg Nat) :=
  match t.stages? with
  | none => []
  | some (levels, top) =>
    match levels[1]? with
    | some (st, _) => st.items
    | none => if levels.length == 1 then top.items else []

/-! ### 见证 D4（5 段，理论最短）：`DivFrame` 可构造性 -/

def psD4 : List Nat := [1, 3, 2, 3, 0, 1]
def hD4 : List ℚ := psD4.map (fun n : Nat => (n : ℚ))
def altD4 : AltSeq Nat := ⟨prices psD4, by decide +kernel⟩
def altD4Q : AltSeq ℚ := altD4.mapEmb natToRatEmb
def c0D4 : CutChain altD4.items.length :=
  ⟨[0, 4], by decide +kernel, by decide +kernel, by decide +kernel⟩
def towerD4 : LevelTower rC9 .dualTrack altD4 :=
  mkOneRowTowerDual rC9 altD4 c0D4 (by decide +kernel) (by decide +kernel)
def c0D4Q : CutChain altD4Q.items.length :=
  ⟨[0, 4], by decide +kernel, by decide +kernel, by decide +kernel⟩
def towerD4Q : LevelTower rC9 .dualTrack altD4Q :=
  ⟨⟨[c0D4Q], by simp⟩, by intro row hr; simp at hr; subst hr; decide +kernel, by decide +kernel⟩

/-- **D4 最短见证（5 段）**：块 `#0 [0, 4)` 首段向上 `1→3` 而净向由 `1` 降至 `0`。
在现行 `.firstSegment` 方向 `.up` 下，任何 `DirectedEndpoints` 都不可能绑定真实首尾价 `(1, 0)`，
从而不存在绑定 `hD4` 的 `DivFrame`；在双轨规范塔下（`ValidDecomp = true ∧ IsLocalCanonical = true`），
块 `#0` 方向为 `.down`，且存在真实的 `DivFrame rC9 1 hD4`。 -/
theorem wit_D4_divFrame :
    ValidDecomp towerD4 = true ∧
    IsLocalCanonical towerD4 = true ∧
    (level1Of towerD4).map Seg.dir = [.down] ∧
    (relabelAsFirstSeg altD4.items c0D4.marks (level1Of towerD4)).map Seg.dir = [.up] ∧
    (∀ s : Seg ℚ, s.dir = .up → ∀ p : DirectedEndpoints s, ¬ (p.entry = (1 : ℚ) ∧ p.exit = (0 : ℚ))) ∧
    ∃ levels top, towerD4Q.stages? = some (levels, top) ∧
      levels.length = 1 ∧
      ∃ f : DivFrame rC9 1 hD4, f.stage.steps = top.items := by
  have hv : ValidDecomp towerD4 = true := by decide +kernel
  have hc : IsLocalCanonical towerD4 = true := by decide +kernel
  have hdd : (level1Of towerD4).map Seg.dir = [.down] := by decide +kernel
  have hdc : (relabelAsFirstSeg altD4.items c0D4.marks (level1Of towerD4)).map Seg.dir = [.up] := by
    decide +kernel
  have hno : ∀ s : Seg ℚ, s.dir = .up → ∀ p : DirectedEndpoints s,
      ¬ (p.entry = (1 : ℚ) ∧ p.exit = (0 : ℚ)) := by
    intro s hs p ⟨h1, h0⟩
    have hd := p.directed
    rw [hs, h1, h0] at hd
    exact (by decide : ¬ (1 : ℚ) ≤ 0) hd
  obtain ⟨⟨levels, top⟩, hst⟩ := Option.isSome_iff_exists.mp towerD4Q.realized
  have hlen : levels.length = 1 := by
    have hcheck : (towerD4Q.stages?.map fun q => q.1.length) = some 1 := by decide +kernel
    unfold LevelTower.stages? LevelTower.cuts at hcheck
    rw [hst] at hcheck
    exact Option.some.inj hcheck
  have hbase : HistoryBoundContig hD4 altD4Q.items := pricesQ_historyBoundContig psD4
  obtain ⟨_, htop⟩ := tower_allStages_divFrame_exists hbase towerD4Q hst
  rw [hlen] at htop
  exact ⟨hv, hc, hdd, hdc, hno, levels, top, hst, hlen, htop⟩

/-! ### 见证 D1（11 段，理论最短）：`zZone` 教义外缘不同 -/

def psD1 : List Nat := [2, 4, 3, 6, 5, 6, 2, 4, 3, 5, 1, 2]
def altD1 : AltSeq Nat := ⟨prices psD1, by decide +kernel⟩
def c0D1 : CutChain altD1.items.length :=
  ⟨[0, 3, 6, 10], by decide +kernel, by decide +kernel, by decide +kernel⟩
def towerD1 : LevelTower rC9 .dualTrack altD1 :=
  mkOneRowTowerDual rC9 altD1 c0D1 (by decide +kernel) (by decide +kernel)
def ysD1Dual : List (Seg Nat) := level1Of towerD1
def ysD1Curr : List (Seg Nat) := relabelAsFirstSeg altD1.items c0D1.marks ysD1Dual
def zD1Dual : Center Nat := (Center.window? ysD1Dual 0 3).get (by decide +kernel)
def zD1Curr : Center Nat := (Center.window? ysD1Curr 0 3).get (by decide +kernel)

/-- **D1 最短见证（11 段）**：块 `#2 [6, 10)` 首段向上 `2→4` 而净向由 `2` 降至 `1`（逆向）。
中枢 `[0, 3)` 在现行方向下 `zSegs` 含 `#0` 与 `#2`（`zZone.hull = [1, 6]`），
在双轨下 `#2` 为 `.down` 不入 `zSegs`（`zZone.hull = [2, 6]`）。 -/
theorem wit_D1_zZone :
    ValidDecomp towerD1 = true ∧
    IsLocalCanonical towerD1 = true ∧
    ysD1Curr.map Seg.dir = [.up, .down, .up] ∧
    ysD1Dual.map Seg.dir = [.up, .down, .down] ∧
    zD1Curr.zZone.hull.lo = 1 ∧ zD1Curr.zZone.hull.hi = 6 ∧
    zD1Dual.zZone.hull.lo = 2 ∧ zD1Dual.zZone.hull.hi = 6 ∧
    zD1Curr.zZone.hull ≠ zD1Dual.zZone.hull := by
  decide +kernel

/-! ### 见证 D3（17 段，理论最短）：第三类破坏与在线块尾均不同 -/

def psD3 : List Nat := [6, 4, 6, 1, 2, 1, 13, 11, 15, 1, 2, 0, 12, 9, 12, 11, 15, 14]
def altD3 : AltSeq Nat := ⟨prices psD3, by decide +kernel⟩
def c0D3 : CutChain altD3.items.length :=
  ⟨[0, 3, 6, 9, 12, 16], by decide +kernel, by decide +kernel, by decide +kernel⟩
def c1D3 : CutChain altD3.items.length :=
  ⟨[0, 12], by decide +kernel, by decide +kernel, by decide +kernel⟩
def towerD3 : LevelTower rC9 .dualTrack altD3 :=
  mkTwoRowTower rC9 altD3 c0D3 c1D3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ysD3Dual : List (Seg Nat) := level1Of towerD3
def ysD3Curr : List (Seg Nat) := relabelAsFirstSeg altD3.items c0D3.marks ysD3Dual
def zD3Dual : Center Nat := (Center.window? ysD3Dual 0 4).get (by decide +kernel)
def zD3Curr : Center Nat := (Center.window? ysD3Curr 0 4).get (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- **D3 最短见证（17 段）**：仅块 `#4 [12, 16)` 逆向（首段 `12→9` 向下而净向 `12→15` 向上）。
现行下块 `#4` 被标为 `.down`，误触发对中枢 `z = [0, 4)`（核心 `[1, 6]`）的向上第三类买点破坏与在线块尾；
双轨下块 `#4` 标为 `.up`，不再构成回试段，第三类破坏与在线块尾全部消失。 -/
theorem wit_D3_thirdAndOnline :
    ValidDecomp towerD3 = true ∧
    IsLocalCanonical towerD3 = true ∧
    ysD3Curr.map Seg.dir = [.down, .up, .down, .up, .down] ∧
    ysD3Dual.map Seg.dir = [.down, .up, .down, .up, .up] ∧
    zD3Curr.thirdAt .up ysD3Curr 3 = true ∧
    zD3Dual.thirdAt .up ysD3Dual 3 = false ∧
    zD3Curr.departureIndex? .up ysD3Curr = some 3 ∧
    zD3Dual.departureIndex? .up ysD3Dual = none ∧
    zD3Curr.destroyed ysD3Curr = true ∧
    zD3Dual.destroyed ysD3Dual = false ∧
    firstBreakOrExpand? ysD3Curr 0 false = some (4, false) ∧
    firstBreakOrExpand? ysD3Dual 0 false = none ∧
    firstOnlineBreakOrExpand? ysD3Curr 0 false = some (4, false) ∧
    firstOnlineBreakOrExpand? ysD3Dual 0 false = none := by
  decide +kernel

/-! ### 见证 D2（20 段，理论最短）：`classifyTrend` 走势分类不同 -/

def psD2 : List Nat :=
  [20, 26, 21, 29, 27, 28, 25, 26, 24, 26, 0, 5, 1, 8, 6, 7, 3, 4, 2, 7, 6]
def altD2 : AltSeq Nat := ⟨prices psD2, by decide +kernel⟩
def c0D2 : CutChain altD2.items.length :=
  ⟨[0, 3, 6, 10, 13, 16, 19], by decide +kernel, by decide +kernel, by decide +kernel⟩
def c1D2 : CutChain altD2.items.length :=
  ⟨[0, 10], by decide +kernel, by decide +kernel, by decide +kernel⟩
def towerD2 : LevelTower rC9 .dualTrack altD2 :=
  mkTwoRowTower rC9 altD2 c0D2 c1D2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ysD2Dual : List (Seg Nat) := level1Of towerD2
def ysD2Curr : List (Seg Nat) := relabelAsFirstSeg altD2.items c0D2.marks ysD2Dual
def z1D2Curr : Center Nat := (Center.window? ysD2Curr 0 3).get (by decide +kernel)
def z2D2Curr : Center Nat := (Center.window? ysD2Curr 3 6).get (by decide +kernel)
def z1D2Dual : Center Nat := (Center.window? ysD2Dual 0 3).get (by decide +kernel)
def z2D2Dual : Center Nat := (Center.window? ysD2Dual 3 6).get (by decide +kernel)
def finD2Curr : Finished ysD2Curr :=
  ⟨0, 6, by decide +kernel, [z1D2Curr, z2D2Curr], by decide +kernel, by decide +kernel, by decide +kernel⟩
def finD2Dual : Finished ysD2Dual :=
  ⟨0, 6, by decide +kernel, [z1D2Dual, z2D2Dual], by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
/-- **D2 最短见证（20 段）**：仅块 `#2 [6, 10)` 逆向（首段 `25→26` 向上而净向 `25→0` 向下）。
现行下 `#2` 被纳入 `z1 = [0, 3)` 的 `zSegs`，使 `z1.zZone = [0, 29]` 与 `z2 = [3, 6)`（`[0, 8]`）重叠，
`classifyTrend finD2Curr = none`；双轨下 `#2` 标 `.down`，`z1.zZone = [20, 29]` 与 `z2 = [0, 8]` 严格分离，
`classifyTrend finD2Dual = some .downtrend`。 -/
theorem wit_D2_classifyTrend :
    ValidDecomp towerD2 = true ∧
    IsLocalCanonical towerD2 = true ∧
    ysD2Curr.map Seg.dir = [.up, .down, .up, .up, .down, .up] ∧
    ysD2Dual.map Seg.dir = [.up, .down, .down, .up, .down, .up] ∧
    z1D2Curr.zZone.hull.lo = 0 ∧ z1D2Curr.zZone.hull.hi = 29 ∧
    z1D2Dual.zZone.hull.lo = 20 ∧ z1D2Dual.zZone.hull.hi = 29 ∧
    expandsWith z1D2Curr z2D2Curr = true ∧
    expandsWith z1D2Dual z2D2Dual = false ∧
    classifyTrend finD2Curr = none ∧
    classifyTrend finD2Dual = some .downtrend := by
  decide +kernel

/-! ### 附加见证（30 段）：第 1 层规范切点分叉与落法乙-a 割裂证伪 -/

def psCutDiff : List Nat :=
  [9, 7, 8, 5, 6, 4, 13, 10, 13, 6, 7, 5, 12, 1, 2, 1, 4, 3, 14, 10, 13, 5, 9, 7, 15, 11, 14, 2, 12, 2, 9]
def altCutDiff : AltSeq Nat := ⟨prices psCutDiff, by decide +kernel⟩
def c0CutDiff : CutChain altCutDiff.items.length :=
  ⟨[0, 3, 6, 9, 13, 16, 24, 29], by decide +kernel, by decide +kernel, by decide +kernel⟩
def c1CutDiffDual : CutChain altCutDiff.items.length :=
  ⟨[0, 29], by decide +kernel, by decide +kernel, by decide +kernel⟩
def towerCutDiffDual : LevelTower rC9 .dualTrack altCutDiff :=
  mkTwoRowTower rC9 altCutDiff c0CutDiff c1CutDiffDual
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def ysCutDiffDual : List (Seg Nat) := level1Of towerCutDiffDual
def ysCutDiffCurr : List (Seg Nat) := relabelAsFirstSeg altCutDiff.items c0CutDiff.marks ysCutDiffDual

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
/-- **A 项与 D 项联合见证（30 段，L1 切点分叉与落法乙-a 割裂证伪）**：
- 双轨规范塔的 L1 切点为 `[0, 7]`（原始 `[0, 29]`，`ValidDecomp = true ∧ IsLocalCanonical = true`）；
- 现行 `.firstSegment` 在同一 L1 段表上的唯一规范切点为 `[0, 4]`（原始 `[0, 13]`），且 `rC9.rank 1 ysCutDiffCurr [] 0 7 = none`；
- 若按落法乙-a 保留现行塔切点 `[0, 4]` 而在消费端将 L1 段表改标为净方向 `ysCutDiffDual`，
  则 `rC9.preferred 1 ysCutDiffDual [] 0 4 = false` 且 `DeterministicBlocks rC9 1 ysCutDiffDual [0, 4] = false`
  （塔切点与段表规范性彻底割裂），反之将双轨切点 `[0, 7]` 配现行段表则 `StageLedger` 根本不存在！ -/
theorem wit_Bonus_cutsDiff_and_wrapper_splitBrain :
    ValidDecomp towerCutDiffDual = true ∧
    IsLocalCanonical towerCutDiffDual = true ∧
    DeterministicBlocks rC9 1 ysCutDiffCurr [0, 4] = true ∧
    DeterministicBlocks rC9 1 ysCutDiffDual [0, 4] = false ∧
    DeterministicBlocks rC9 1 ysCutDiffDual [0, 7] = true ∧
    rC9.preferred 1 ysCutDiffCurr [] 0 4 = true ∧
    rC9.preferred 1 ysCutDiffDual [] 0 4 = false ∧
    rC9.rank 1 ysCutDiffCurr [] 0 7 = none ∧
    rC9.rank 1 ysCutDiffDual [] 0 7 = some 2 ∧
    ¬ Nonempty (StageLedger rC9 1 ysCutDiffCurr [0, 7]) := by
  have h1 : ValidDecomp towerCutDiffDual = true := by decide +kernel
  have h2 : IsLocalCanonical towerCutDiffDual = true := by decide +kernel
  have h3 : DeterministicBlocks rC9 1 ysCutDiffCurr [0, 4] = true := by decide +kernel
  have h4 : DeterministicBlocks rC9 1 ysCutDiffDual [0, 4] = false := by decide +kernel
  have h5 : DeterministicBlocks rC9 1 ysCutDiffDual [0, 7] = true := by decide +kernel
  have h6 : rC9.preferred 1 ysCutDiffCurr [] 0 4 = true := by decide +kernel
  have h7 : rC9.preferred 1 ysCutDiffDual [] 0 4 = false := by decide +kernel
  have h8 : rC9.rank 1 ysCutDiffCurr [] 0 7 = none := by decide +kernel
  have h9 : rC9.rank 1 ysCutDiffDual [] 0 7 = some 2 := by decide +kernel
  have h10 : ¬ Nonempty (StageLedger rC9 1 ysCutDiffCurr [0, 7]) := by
    rintro ⟨l⟩
    have hleg := l.legal ((0, 7), 0) (by decide)
    simp only [List.take_zero, List.reverse_nil, h8, Option.isSome_none, Bool.false_eq_true] at hleg
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end Dual2493.PartD
