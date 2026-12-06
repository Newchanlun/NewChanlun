module

public import Chan.Defs.Level.Rule
public import Chan.Defs.Signal.Phase
public import Chan.Defs.Dynamics.Divergence

/-!
# A 项：双轨取法的设计比较（落法甲 vs 落法乙、平端策略比较）

本模块在替换后的 `trial` 副本（落法甲 + 平端沿用首段方向 `fallbackFirst`）上形式化：
1. 双轨 `Seg` 的外延相等引理 `seg_ext` 与直接构造 `DirectedEndpoints` 的 `segToDirectedEndpoints`；
2. 三种平端方向策略的对称性比较：
   - 策略 F1（沿用首段方向 `netDirFallbackFirst`）：同时保持 `OrderEmb` 保序不变与 `OrderDual` 镜像等变；
   - 策略 F2（平端单列为无方向 `netDirOpt : Option Dir`）：同时保持 `OrderEmb` 保序不变与 `OrderDual` 镜像等变；
   - 朴素对照 F0（`entry ≤ exit` 一律判向上 `netDirNaiveLe`）：在平端处破坏 `OrderDual` 镜像等变（给出有限反例定理）。
3. 落法乙的独立包装结构 `DualSegWrap`：不改动裸三字段 `BareSeg`，另加带真实端价的包装层；
   证明逐层传播版 `DualSegWrap` 与落法甲的 `Seg` 存在双射同构（说明二者在全塔传播时数学等价，
   差别仅在于改动面与受锁声明数量）。
-/

@[expose] public section

namespace Dual2493.PartA

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics

universe u v

section SegHelpers

variable {P : Type u} [LinearOrder P]

/-- 双轨 `Seg` 的外延相等：五个数据字段相等即推出整个 `Seg` 相等。 -/
theorem seg_ext {s1 s2 : Seg P}
    (hd : s1.dir = s2.dir) (hr : s1.range = s2.range) (hsp : s1.source = s2.source)
    (hen : s1.entry = s2.entry) (hex : s1.exit = s2.exit) : s1 = s2 := by
  cases s1; cases s2
  simp only at hd hr hsp hen hex
  subst hd; subst hr; subst hsp; subst hen; subst hex
  rfl

/-- `Bar` 的外延相等。 -/
theorem bar_ext {b1 b2 : Bar P} (hlo : b1.lo = b2.lo) (hhi : b1.hi = b2.hi) : b1 = b2 := by
  cases b1; cases b2
  simp only at hlo hhi
  subst hlo; subst hhi
  rfl

/-- 落法甲下，任意 `Seg` 本身直接给出绑定真实端价 `entry`/`exit` 的 `DirectedEndpoints` 证书。 -/
def segToDirectedEndpoints (s : Seg P) : DirectedEndpoints s where
  entry := s.entry
  exit := s.exit
  entryInside := s.entryInside
  exitInside := s.exitInside
  directed := s.directed

/-- `segToDirectedEndpoints` 绑定的起止价正是 `s.entry` 与 `s.exit`。 -/
theorem segToDirectedEndpoints_prices (s : Seg P) :
    (segToDirectedEndpoints s).entry = s.entry ∧ (segToDirectedEndpoints s).exit = s.exit :=
  ⟨rfl, rfl⟩

end SegHelpers

section FlatPolicies

variable {A : Type u} {B : Type v} [LinearOrder A] [LinearOrder B]

/-- 平端策略 F1（选定）：净方向优先，平端 `a.entry = z.exit` 沿用块首段方向 `a.dir`。 -/
def netDirFallbackFirst (a z : Seg A) : Dir :=
  CoarseDirPolicy.dualTrack.dirOf a z

/-- 平端策略 F2（无方向对照）：净方向严格区分上下，平端 `a.entry = z.exit` 单列为 `none`。 -/
def netDirOpt (a z : Seg A) : Option Dir :=
  if a.entry < z.exit then some .up
  else if z.exit < a.entry then some .down
  else none

/-- 平端朴素对照 F0（反面警示）：平端按 `a.entry ≤ z.exit` 固定归入 `.up`。 -/
def netDirNaiveLe (a z : Seg A) : Dir :=
  if a.entry ≤ z.exit then .up else .down

private theorem emb_lt_iff_local (f : OrderEmb A B) (x y : A) : f.apply x < f.apply y ↔ x < y := by
  simp only [lt_iff_le_not_ge, f.le_iff]

/-- F1（沿用首段方向）满足严格保序嵌入不变。 -/
theorem netDirFallbackFirst_mapEmb (f : OrderEmb A B) (a z : Seg A) :
    netDirFallbackFirst (a.mapEmb f) (z.mapEmb f) = netDirFallbackFirst a z := by
  simp only [netDirFallbackFirst, CoarseDirPolicy.dirOf, Seg.mapEmb, emb_lt_iff_local]

/-- F1（沿用首段方向）满足镜像对偶等变（方向精确取反）。 -/
theorem netDirFallbackFirst_dual (a z : Seg A) :
    netDirFallbackFirst (dualSeg a) (dualSeg z) = (netDirFallbackFirst a z).flip := by
  simp only [netDirFallbackFirst, CoarseDirPolicy.dirOf, dualSeg, OrderDual.toDual_lt_toDual]
  by_cases h1 : a.entry < z.exit
  · have h2 : ¬ z.exit < a.entry := lt_asymm h1
    simp [h1, h2, Dir.flip]
  · by_cases h2 : z.exit < a.entry
    · simp [h1, h2, Dir.flip]
    · simp [h1, h2]

/-- F2（平端单列 `none`）满足严格保序嵌入不变。 -/
theorem netDirOpt_mapEmb (f : OrderEmb A B) (a z : Seg A) :
    netDirOpt (a.mapEmb f) (z.mapEmb f) = netDirOpt a z := by
  simp only [netDirOpt, Seg.mapEmb, emb_lt_iff_local]

/-- F2（平端单列 `none`）满足镜像对偶等变。 -/
theorem netDirOpt_dual (a z : Seg A) :
    netDirOpt (dualSeg a) (dualSeg z) = (netDirOpt a z).map Dir.flip := by
  simp only [netDirOpt, dualSeg, OrderDual.toDual_lt_toDual]
  by_cases h1 : a.entry < z.exit
  · have h2 : ¬ z.exit < a.entry := lt_asymm h1
    simp [h1, h2, Dir.flip]
  · by_cases h2 : z.exit < a.entry
    · simp [h1, h2, Dir.flip]
    · simp [h1, h2]

/-- 朴素策略 F0（`a.entry ≤ z.exit` 一律取 `.up`）在平端块上破坏镜像对偶等变。 -/
theorem netDirNaiveLe_not_dual :
    ∃ a z : Seg Nat, netDirNaiveLe (dualSeg a) (dualSeg z) ≠ (netDirNaiveLe a z).flip := by
  let a : Seg Nat := ⟨.up, ⟨0, 1, by decide⟩, ⟨0, 1, by decide⟩, 0, 1,
    by decide, by decide, by decide⟩
  let z : Seg Nat := ⟨.down, ⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, 1, 0,
    by decide, by decide, by decide⟩
  refine ⟨a, z, ?_⟩
  simp [a, z, netDirNaiveLe, dualSeg, Dir.flip]

end FlatPolicies

section WrapperComparison

variable {P : Type u} [LinearOrder P]

/-- 落法乙示意：保持三字段 `BareSeg` 不动（等价于主干原 `Seg`）。 -/
structure BareSeg (P : Type u) [LinearOrder P] where
  dir : Dir
  range : Bar P
  source : Span
  deriving DecidableEq

/-- 落法乙包装层：在 `BareSeg` 外另包真实端价与方向相容证书。 -/
structure DualSegWrap (P : Type u) [LinearOrder P] where
  core : BareSeg P
  entry : P
  exit : P
  entryInside : core.range.lo ≤ entry ∧ entry ≤ core.range.hi
  exitInside : core.range.lo ≤ exit ∧ exit ≤ core.range.hi
  directed : match core.dir with | .up => entry ≤ exit | .down => exit ≤ entry
  deriving DecidableEq

/-- 落法甲 `Seg` 与落法乙全塔包装 `DualSegWrap` 之间的前向转换。 -/
def segToWrap (s : Seg P) : DualSegWrap P :=
  ⟨⟨s.dir, s.range, s.source⟩, s.entry, s.exit, s.entryInside, s.exitInside, s.directed⟩

/-- 落法乙全塔包装 `DualSegWrap` 与落法甲 `Seg` 之间的反向转换。 -/
def wrapToSeg (w : DualSegWrap P) : Seg P :=
  ⟨w.core.dir, w.core.range, w.core.source, w.entry, w.exit, w.entryInside, w.exitInside, w.directed⟩

/-- 全塔传播版落法乙与落法甲在类型层面存在一一双射（左右逆均为恒等）。 -/
theorem seg_wrap_equiv (s : Seg P) (w : DualSegWrap P) :
    wrapToSeg (segToWrap s) = s ∧ segToWrap (wrapToSeg w) = w := by
  cases s; cases w with | mk c _ _ _ _ _ => cases c; exact ⟨rfl, rfl⟩

end WrapperComparison

end Dual2493.PartA
