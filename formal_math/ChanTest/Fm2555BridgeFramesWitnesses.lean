module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.Canonical
public import Chan.Defs.Alt.Zigzag
public import ChanTest.Fm2555TrendReachabilityWitnesses
public import ChanTest.Fm2555CouplingWitnesses

/-!
# 33 段与 49 段规范塔同一历史绑定 `DivFrame` 与主干真实 `divJudge` 核验（#2555，Refs #2570）

本模块收纳票 #2555 独审补证 `BridgeFrames.lean` 中的两组同一历史绑定帧见证：
将 33 段与 49 段两条原折线原样提升至有理数，每条底层段以区间 `[i, i + 1]` 绑定价格历史，
经 `Chan.Defs.Signal.Decomposition.ofTowerStage?` 取出深度 1 规范合法分解并构造
`Chan.Defs.Dynamics.DivFrame`，再接入主干真实 `Chan.Defs.Dynamics.divJudge`
（价格势 `fun _ x => x`、端点差 `.endpointDiff`、`.interiorOnly` 与 `.strict`）：

1. `ChanTest.Fm2555BridgeFramesWitnesses.P33`（33 段塔，`cut = 9` 买侧）：
   主干 `firstPoint`（连接段起笔）为 `false`，连接段读收笔、读净价、C8 与 C9 均为 `true`。
2. `ChanTest.Fm2555BridgeFramesWitnesses.P49`（49 段塔，`cut = 10` 买侧）：
   主干 `firstPoint`（连接段起笔）、读净价、C8 与 C9 均为 `true`，连接段读收笔为 `false`。

在这两组见证上，单段方向门会在整窗真实力度已通过时挡住一类买点；
至于被挡那一次算不算挡错并无原文标签可判，连接段读法原文未定，并列登记。
-/

@[expose] public section

namespace ChanTest.Fm2555BridgeFramesWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Dynamics Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.DirectionReadersDefs
open ChanTest.Fm2555StructureWitnesses ChanTest.Fm2555OscReachabilityWitnesses
open ChanTest.Fm2555TrendReachabilityWitnesses ChanTest.Fm2555CouplingWitnesses

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- 测试夹具：恒等价格势（供 33 段与 49 段同一历史绑定帧的 `divJudge` 使用）。 -/
def pot : CausalPotential := ⟨fun _ x => x⟩
def recipe : ForceRecipe := ⟨pot, .endpointDiff, .interiorOnly⟩

namespace P33

def prices : List ℚ := pathFP33.map Int.cast

def seg (i : Nat) (a b : ℚ) : Seg ℚ :=
  ⟨if a < b then .up else .down, ⟨min a b, max a b, le_trans (min_le_left ..) (le_max_left ..)⟩,
   ⟨i, i + 1, by omega⟩, a, b, ⟨min_le_left .., le_max_left ..⟩, ⟨min_le_right .., le_max_right ..⟩⟩

def base : AltSeq ℚ := ⟨(prices.zip prices.tail).zipIdx.map (fun ((a, b), i) => seg i a b), by decide⟩
def zig : Zigzag ℚ := ⟨base, by decide⟩

/-- 来源独审补证 `BridgeFrames.lean`（`Audit2555.BridgeFrames.P33.history`）。
核验 33 段有理价折线共端、连续来源下标与严格非退化。 -/
theorem history : base.items.length = 33 ∧
    (base.items.zip base.items.tail).all
      (fun p => decide (p.1.exit = p.2.entry ∧ p.1.source.last = p.2.source.first)) = true ∧
    base.items.all
      (fun s => decide (s.range.lo < s.range.hi ∧ s.entry = s.zigStart ∧ s.exit = s.zigEnd)) = true := by
  decide +kernel

def row0 : CutChain base.items.length :=
  ⟨[0, 4, 7, 10, 14, 18, 22, 25, 28, 32], by decide, by decide, by decide⟩
def row1 : CutChain base.items.length := ⟨[0, 32], by decide, by decide, by decide⟩

/-- 测试夹具：由输入 33 段有理价塔构造深度 1 分解；
仅构造分解，本身不保证 `ValidDecomp` 或 `IsCanonical`（具体输入在对应见证定理中另行核验）。 -/
def mkFPDecomp (r : BlockRule.{0}) (t : LevelTower r .firstSegment base)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (r.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 9).isSome = true) :
    Option (Decomposition ℚ) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  if ha : (Center.window? xs 0 3).isSome ∧ (Center.window? xs 5 8).isSome then
    let cA := (Center.window? xs 0 3).get ha.1
    let cB := (Center.window? xs 5 8).get ha.2
    if hfin : (0 < 9 ∧ 9 ≤ xs.length) ∧
        (∀ z ∈ [cA, cB], 0 ≤ z.start ∧ z.stop ≤ 9 ∧ xs.extract z.start z.stop = z.cover) ∧
        ([cA, cB] : List (Center ℚ)).Pairwise (fun a b => a.stop ≤ b.start) ∧
        (∀ i ∈ List.range 9, 0 ≤ i → i + 3 ≤ 9 → CanSeedCenter xs i = true →
          ([cA, cB] : List (Center ℚ)).any (fun z => decide (i < z.stop ∧ z.start < i + 3)) = true) then
      let f : Finished xs := ⟨0, 9, hfin.1, [cA, cB], hfin.2.1, hfin.2.2.1, hfin.2.2.2⟩
      let led : StageLedger r 1 xs [0, 9] := {
        validMarks := ⟨by simp, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
        price := fun i => DirectedEndpoints.fromSeg xs[i.val]
        legal := by
          intro p hp
          have heq : p = ((0, 9), 0) := by simpa using hp
          subst heq; simpa using hleg
        completed := [f]
        aligned := by simp [f]
        centers := [cA, cB]
        chronological := hfin.2.2.1
        actual := by
          intro z hz
          have h := hfin.2.1 z hz
          exact ⟨le_trans h.2.1 hfin.1.2, h.2.2⟩
        respectsCuts := by
          intro z hz j hj
          have h := hfin.2.1 z hz
          simp at hj
          rcases hj with rfl | rfl
          · exact Or.inl h.1
          · exact Or.inr h.2.1
        accounts := by
          intro b hb
          simp at hb; subst hb
          have h1 := hfin.2.1 cA (by simp)
          have h2 := hfin.2.1 cB (by simp)
          simp [f, h1.2.1, h2.2.1]
        origin := 9
        originBounded := hfin.1.2
      }
      Decomposition.ofTowerStage? t 1 fun ys ms =>
        if h1 : ys = xs then if h2 : ms = [0, 9] then some (h1 ▸ h2 ▸ led) else none else none
    else none
  else none

def judge := divJudge recipe .strict prices

def towert : LevelTower rCN_cb_may_t .firstSegment base := ⟨⟨[row0, row1], by decide⟩, by decide, by decide⟩
def dec_t := (mkFPDecomp rCN_cb_may_t towert (by decide) (by decide) (by decide)).get (by decide)

/-- 来源独审补证 `BridgeFrames.lean`（`Audit2555.BridgeFrames.P33.frame_t`）。
33 段有理价规范塔与 `ChanTest.Fm2555BridgeFramesWitnesses.P33.prices` 同一历史绑定的 `Chan.Defs.Dynamics.DivFrame`。 -/
def frame_t : DivFrame rCN_cb_may_t 1 prices where
  stage := dec_t
  atRule := rfl
  atDepth := rfl
  observed := by decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by simp

/-- 来源独审补证 `BridgeFrames.lean`（`Audit2555.BridgeFrames.P33.verified_t`）。
在 33 段同一历史绑定帧与主干真实 `divJudge` 下，买侧 `cut = 9` 处主干 `firstPoint` 为 `false`，
收笔、净价、C8 与 C9 均为 `true`。 -/
theorem verified_t : ValidDecomp towert = true ∧ IsCanonical towert = true ∧
    firstPoint dec_t judge .up 9 = false ∧ firstPoint_close dec_t judge .up 9 = true ∧
    firstPoint_price dec_t judge .up 9 = true ∧ firstPoint_noConnDir dec_t judge .up 9 = true ∧
    c9 dec_t judge .up 9 = true := by decide +kernel

end P33

namespace P49

def prices : List ℚ := pathConnOpenOnly.map Int.cast

def seg (i : Nat) (a b : ℚ) : Seg ℚ :=
  ⟨if a < b then .up else .down, ⟨min a b, max a b, le_trans (min_le_left ..) (le_max_left ..)⟩,
   ⟨i, i + 1, by omega⟩, a, b, ⟨min_le_left .., le_max_left ..⟩, ⟨min_le_right .., le_max_right ..⟩⟩

def base : AltSeq ℚ := ⟨(prices.zip prices.tail).zipIdx.map (fun ((a, b), i) => seg i a b), by decide⟩
def zig : Zigzag ℚ := ⟨base, by decide⟩

/-- 来源独审补证 `BridgeFrames.lean`（`Audit2555.BridgeFrames.P49.history`）。
核验 49 段有理价折线共端、连续来源下标与严格非退化。 -/
theorem history : base.items.length = 49 ∧
    (base.items.zip base.items.tail).all
      (fun p => decide (p.1.exit = p.2.entry ∧ p.1.source.last = p.2.source.first)) = true ∧
    base.items.all
      (fun s => decide (s.range.lo < s.range.hi ∧ s.entry = s.zigStart ∧ s.exit = s.zigEnd)) = true := by
  decide +kernel

def row0 : CutChain base.items.length :=
  ⟨[0, 4, 7, 10, 14, 23, 31, 34, 42, 45, 48], by decide, by decide, by decide⟩
def row1 : CutChain base.items.length := ⟨[0, 48], by decide, by decide, by decide⟩

/-- 测试夹具：由输入 49 段有理价塔构造深度 1 分解；
仅构造分解，本身不保证 `ValidDecomp` 或 `IsCanonical`（具体输入在对应见证定理中另行核验）。 -/
def mkFPDecomp (r : BlockRule.{0}) (t : LevelTower r .firstSegment base)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (r.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 10).isSome = true) :
    Option (Decomposition ℚ) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  if ha : (Center.window? xs 0 4).isSome ∧ (Center.window? xs 6 9).isSome then
    let cA := (Center.window? xs 0 4).get ha.1
    let cB := (Center.window? xs 6 9).get ha.2
    if hfin : (0 < 10 ∧ 10 ≤ xs.length) ∧
        (∀ z ∈ [cA, cB], 0 ≤ z.start ∧ z.stop ≤ 10 ∧ xs.extract z.start z.stop = z.cover) ∧
        ([cA, cB] : List (Center ℚ)).Pairwise (fun a b => a.stop ≤ b.start) ∧
        (∀ i ∈ List.range 10, 0 ≤ i → i + 3 ≤ 10 → CanSeedCenter xs i = true →
          ([cA, cB] : List (Center ℚ)).any (fun z => decide (i < z.stop ∧ z.start < i + 3)) = true) then
      let f : Finished xs := ⟨0, 10, hfin.1, [cA, cB], hfin.2.1, hfin.2.2.1, hfin.2.2.2⟩
      let led : StageLedger r 1 xs [0, 10] := {
        validMarks := ⟨by simp, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
        price := fun i => DirectedEndpoints.fromSeg xs[i.val]
        legal := by
          intro p hp
          have heq : p = ((0, 10), 0) := by simpa using hp
          subst heq; simpa using hleg
        completed := [f]
        aligned := by simp [f]
        centers := [cA, cB]
        chronological := hfin.2.2.1
        actual := by
          intro z hz
          have h := hfin.2.1 z hz
          exact ⟨le_trans h.2.1 hfin.1.2, h.2.2⟩
        respectsCuts := by
          intro z hz j hj
          have h := hfin.2.1 z hz
          simp at hj
          rcases hj with rfl | rfl
          · exact Or.inl h.1
          · exact Or.inr h.2.1
        accounts := by
          intro b hb
          simp at hb; subst hb
          have h1 := hfin.2.1 cA (by simp)
          have h2 := hfin.2.1 cB (by simp)
          simp [f, h1.2.1, h2.2.1]
        origin := 10
        originBounded := hfin.1.2
      }
      Decomposition.ofTowerStage? t 1 fun ys ms =>
        if h1 : ys = xs then if h2 : ms = [0, 10] then some (h1 ▸ h2 ▸ led) else none else none
    else none
  else none

def judge := divJudge recipe .strict prices

def towert : LevelTower rCN_cb_may_t .firstSegment base := ⟨⟨[row0, row1], by decide⟩, by decide, by decide⟩
def dec_t := (mkFPDecomp rCN_cb_may_t towert (by decide) (by decide) (by decide)).get (by decide)

/-- 来源独审补证 `BridgeFrames.lean`（`Audit2555.BridgeFrames.P49.frame_t`）。
49 段有理价规范塔与 `ChanTest.Fm2555BridgeFramesWitnesses.P49.prices` 同一历史绑定的 `Chan.Defs.Dynamics.DivFrame`。 -/
def frame_t : DivFrame rCN_cb_may_t 1 prices where
  stage := dec_t
  atRule := rfl
  atDepth := rfl
  observed := by decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by simp

/-- 来源独审补证 `BridgeFrames.lean`（`Audit2555.BridgeFrames.P49.verified_t`）。
在 49 段同一历史绑定帧与主干真实 `divJudge` 下，买侧 `cut = 10` 处主干 `firstPoint`、
净价、C8 与 C9 均为 `true`，连接段读收笔为 `false`。 -/
theorem verified_t : ValidDecomp towert = true ∧ IsCanonical towert = true ∧
    firstPoint dec_t judge .up 10 = true ∧ firstPoint_close dec_t judge .up 10 = false ∧
    firstPoint_price dec_t judge .up 10 = true ∧ firstPoint_noConnDir dec_t judge .up 10 = true ∧
    c9 dec_t judge .up 10 = true := by decide +kernel

end P49

end ChanTest.Fm2555BridgeFramesWitnesses
