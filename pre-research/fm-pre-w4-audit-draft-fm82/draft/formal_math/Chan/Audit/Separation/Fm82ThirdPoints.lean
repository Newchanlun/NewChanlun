module

public import Chan.Audit.Separation.CenterChoice
public import Chan.Defs.Level.NoCap
public import Chan.Defs.Signal.Points

/-!
# FM-82：B-11 三类事件、模板与信号的分离

以下只比较各组构造段表上观察到的读数。由段表构造的账本不冒称规范塔提取结果。
-/

@[expose] public section

namespace Chan.Audit.Separation.Fm82ThirdPoints

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Order Chan.Defs.Signal
open Chan.Audit.Separation.CenterChoice

/-- 构造折线的单步段：包络、实际端点和起笔方向来自相邻价格。 -/
def leg {P : Type} [LinearOrder P] (i : Nat) (a b : P) : Seg P :=
  ⟨if a < b then .up else .down,
   ⟨min a b, max a b, le_trans (min_le_left _ _) (le_max_left _ _)⟩,
   ⟨i, i + 1, Nat.le_succ _⟩, a, b,
   ⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩

/-- 按相邻价及其时间索引生成段表。 -/
def legs {P : Type} [LinearOrder P] (prices : List P) (i : Nat := 0) : List (Seg P) :=
  match prices with
  | a :: b :: rest => leg i a b :: legs (b :: rest) (i + 1)
  | _ => []

/-- 无完成块的观察账；成枢证书必须与同一段表一致。 -/
def openStage {P : Type} [LinearOrder P] (xs : List (Seg P)) (depth origin : Nat)
    (bounded : origin ≤ xs.length) (zs : List (Center P))
    (chron : zs.Pairwise (fun a b => a.stop ≤ b.start))
    (actual : ∀ z ∈ zs, z.stop ≤ xs.length ∧ xs.extract z.start z.stop = z.cover) :
    Decomposition P :=
  ⟨depth, noCapRule, xs, [0],
    { validMarks := by simp
      price := fun i => DirectedEndpoints.fromSeg xs[i.val]
      legal := by simp
      completed := []
      aligned := rfl
      centers := zs
      chronological := chron
      actual := actual
      respectsCuts := by simp
      accounts := by simp
      origin := origin
      originBounded := bounded },
    fun i => xs[i]?.map Seg.dir, by intros; rfl⟩

/-- 记入由同一段表窗口取得的一座中枢。 -/
def oneStage {P : Type} [LinearOrder P] (xs : List (Seg P)) (z : Center P)
    (depth : Nat) (actual : z.stop ≤ xs.length ∧ xs.extract z.start z.stop = z.cover) :
    Decomposition P :=
  openStage xs depth 0 (Nat.zero_le _) [z] (by simp) (by simpa using actual)

def earlySteps : List (Seg Nat) := legs [9, 5, 8, 1, 2, 3]
def earlyCenter := (Center.window? earlySteps 0 3).get (by decide)

/-- B-11 附录第 2 条：折线后两段均向上。位置 2 与 3 都满足几何，只有 3 过时序门；
首选位置仍是 2，因此两处均未成为正式向下破坏。此段表不具备底层交替性。 -/
theorem firstShapeDoesNotFallThrough :
    earlyCenter.thirdShapeAt .down earlySteps (earlyCenter.stop - 1) = true ∧
    earlyCenter.thirdShapeAt .down earlySteps earlyCenter.stop = true ∧
    earlyCenter.firstShapeIndex? .down earlySteps = some 2 ∧
    earlyCenter.stop - 1 < earlyCenter.start + 3 ∧
    earlyCenter.start + 3 ≤ earlyCenter.stop ∧
    earlyCenter.thirdAt .down earlySteps (earlyCenter.stop - 1) = false ∧
    earlyCenter.thirdAt .down earlySteps earlyCenter.stop = false ∧
    earlyCenter.departureIndex? .down earlySteps = none := by
  decide +kernel

def templateSteps : List (Seg Nat) := legs [1, 8, 4, 9, 3, 10, 9]
def templateCenter := (Center.window? templateSteps 0 5).get (by decide)
def templateStage := oneStage templateSteps templateCenter 1 (by decide)

/-- B-11 附录第 3 条：切点 6 的离开起价 3 位于前序波动内但小于核下沿 4。
同一段表、端点读取和切点上，正式几何为真，以核为固定区间的模板四种配置都为假。
这里比较的是指定区间上的独立模板，不量化所有可能的模板区间。 -/
theorem templateAndGeometry :
    templateCenter.core.lo = 4 ∧ templateCenter.core.hi = 8 ∧
    templateStage.prices? 4 = some (3, 10) ∧
    thirdGeometry templateStage .up 6 = true ∧
    ([(false, false), (false, true), (true, false), (true, true)].all fun (gap, endpoints) =>
      !BreakoutRetest .up templateCenter.core templateStage.steps 6 templateStage.prices? gap endpoints) = true := by
  decide +kernel

def fixedSteps : List (Seg Nat) :=
  [leg 0 1 0, leg 1 0 1, leg 2 2 0, leg 3 2 3, leg 4 3 2]
def fixedCenter := (Center.window? fixedSteps 0 3).get (by decide)

/-- B-11：重述 ChanTest.Fm10bChoiceCases.B4Witness 的五段不共端输入。
在位置 3，正式结构事件为真，固定首对读法为假。此条不判信号。 -/
theorem fixedPairSeparates :
    fixedCenter.thirdAt .up fixedSteps 3 = true ∧
    fixedFirstPairThirdControl fixedCenter .up fixedSteps 3 = false := by
  decide +kernel

/-- B-11：同一五段反例否证没有共端前提的 B4Claim。 -/
theorem refuteFixedPairUnderAlternating : ¬ B4Claim.{0} := by
  intro claim
  have chain : fixedSteps.IsChain (fun a b => a.dir ≠ b.dir) := by decide +kernel
  have alt : Alternating fixedSteps := by
    intro n a b ha hb
    obtain ⟨_, ha'⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hn, hb'⟩ := List.getElem?_eq_some_iff.mp hb
    simpa only [ha', hb'] using List.isChain_iff_getElem.mp chain n hn
  have h := claim Nat fixedCenter .up fixedSteps 3 alt
  rw [fixedPairSeparates.1, fixedPairSeparates.2] at h
  contradiction

def missedEntrySteps : List (Seg Nat) :=
  [leg 0 3 2, leg 1 2 3, leg 2 3 2, leg 3 0 5, leg 4 5 4]
def missedEntryCenter := (Center.window? missedEntrySteps 0 4).get (by decide)
def missedEntryStage := oneStage missedEntrySteps missedEntryCenter 1 (by decide)

def goodSteps : List (Seg Nat) := legs [2, 0, 1, 0, 3, 2]
def goodCenter := (Center.window? goodSteps 0 4).get (by decide)
def unlistedStage := openStage goodSteps 1 0 (by decide) [] (by simp) (by simp)
def baseStage := oneStage goodSteps goodCenter 0 (by decide)

/-- B-11 附录第 4 条：重述 ChanTest.Fm10bChoiceCases.missingStart 的段表。
核被破坏，但起价 0 在前序波动区间 [2, 3] 之外，切点 5 不报三买。 -/
theorem destroyedButEntryOutside :
    missedEntryCenter.destroyed missedEntrySteps = true ∧
    missedEntryCenter.thirdAt .up missedEntrySteps 3 = true ∧
    thirdGeometry missedEntryStage .up 5 = false ∧
    thirdPoint missedEntryStage .up 5 = false ∧
    isThirdBuy missedEntryStage 5 = false := by
  decide +kernel

/-- B-11 附录第 4 条：沿用 missingRecent 的段表及空枢账。未登记的中枢被破坏，
切点 5 不报第三类点。 -/
theorem destroyedButNotListed :
    goodCenter.destroyed goodSteps = true ∧
    goodCenter.thirdAt .up goodSteps 3 = true ∧
    (unlistedStage.recent unlistedStage.origin 5).isNone = true ∧
    thirdPoint unlistedStage .up 5 = false ∧
    isThirdBuy unlistedStage 5 = false := by
  decide +kernel

/-- B-11 附录第 4 条：沿用 missingDepth 的零深度账。切点 5 的类三买为真，
正式三买为假。 -/
theorem destroyedButOnlyPseudo :
    goodCenter.destroyed goodSteps = true ∧
    goodCenter.thirdAt .up goodSteps 3 = true ∧
    thirdPoint baseStage .up 5 = true ∧
    isThirdBuy baseStage 5 = false ∧
    isPseudoThirdBuy baseStage 5 = true := by
  decide +kernel

end Chan.Audit.Separation.Fm82ThirdPoints

