module

public import ChanTest.Fm10bChoiceSignal
public import Chan.Defs.Level.NoCap
public import Mathlib.Data.List.Chain

/-!
# #2296 语义裁定第 2 项与第 5 项的有限反例与边界见证

本模块承接 `2296-witness-r1` 中的 `ChoiceCases.lean`，给出 `B4Claim` 的五段反例，
以及 `thirdPoint` 与 `isThirdBuy` 各自前提必要性与边界情形的有限构造见证。
-/

@[expose] public section

namespace ChanTest.Fm10bChoiceCases

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Signal
open Chan.Audit.Separation.CenterChoice
open ChanTest.Fm10bChoiceSignal

/-- 构造方向为 `d`、值域为 `[min a b, max a b]`、来源跨度为 `[i, i + 1]` 的单位段。 -/
def seg (d : Dir) (a b i : Nat) : Seg Nat :=
  let mn := min a b
  let mx := max a b
  have hle : mn ≤ mx := le_trans (min_le_left _ _) (le_max_left _ _)
  ⟨d, ⟨mn, mx, hle⟩, ⟨i, i + 1, Nat.le_succ _⟩,
    match d with | .up => mn | .down => mx,
    match d with | .up => mx | .down => mn,
    by cases d
       · exact ⟨le_rfl, hle⟩
       · exact ⟨hle, le_rfl⟩,
    by cases d
       · exact ⟨hle, le_rfl⟩
       · exact ⟨le_rfl, hle⟩,
    by cases d <;> exact hle⟩

/-- 将相邻价位列表转为依次编号的段列，方向由相邻两价大小决定。 -/
def poly (xs : List Nat) (i : Nat := 0) : List (Seg Nat) :=
  match xs with
  | a :: b :: tl => seg (if a < b then .up else .down) a b i :: poly (b :: tl) (i+1)
  | _ => []

/-- 从已证明非空的 `Center.window? xs 0 j` 取出中枢。 -/
def center (xs : List (Seg Nat)) (j : Nat)
    (h : (Center.window? xs 0 j).isSome = true) : Center Nat :=
  (Center.window? xs 0 j).get h

/-- 列表满足相邻方向互异链条件 `List.IsChain` 时满足 `Alternating`。 -/
theorem alternating_of_chain (xs : List (Seg Nat))
    (h : xs.IsChain (fun a b => a.dir ≠ b.dir)) : Alternating xs := by
  intro n a b ha hb
  obtain ⟨_,ha'⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hn,hb'⟩ := List.getElem?_eq_some_iff.mp hb
  have hdir := List.isChain_iff_getElem.mp h n hn
  simpa only [ha',hb'] using hdir

/-- 五段交替但不共端反例，用于分离 `Center.thirdAt` 与 `fixedFirstPairThirdControl`。 -/
def b4xs := [seg .down 0 1 0, seg .up 0 1 1, seg .down 0 2 2,
  seg .up 2 3 3, seg .down 2 3 4]

/-- `b4xs` 上取前 3 段构成的中枢。 -/
def b4z := center b4xs 3 (by decide)

/-- 证明 `b4xs` 方向交替，且在 `k = 3` 处 `b4z.thirdAt .up b4xs 3 = true` 而 `fixedFirstPairThirdControl b4z .up b4xs 3 = false`。 -/
theorem B4Witness :
    Alternating b4xs ∧ b4z.thirdAt .up b4xs 3 = true ∧
      fixedFirstPairThirdControl b4z .up b4xs 3 = false :=
  ⟨alternating_of_chain _ (by decide), by decide, by decide⟩

/-- 由 `B4Witness` 否证仅含 `Alternating` 假设的全称命题 `B4Claim.{0}`。 -/
theorem B4Counter : ¬ B4Claim.{0} := by
  intro h
  have h0 := h Nat b4z .up b4xs 3 B4Witness.1
  rw [B4Witness.2.1,B4Witness.2.2] at h0
  contradiction

/-- 按段方向将值域两端装配为 `Endpoints`（向上从 `lo` 到 `hi`，向下从 `hi` 到 `lo`）。 -/
def endpoints (s : Seg Nat) : Endpoints s := by
  cases s with
  | mk d r _ _ _ _ _ _ =>
    cases d
    · exact ⟨r.lo,r.hi,⟨le_rfl,r.ordered⟩,⟨r.ordered,le_rfl⟩,r.ordered⟩
    · exact ⟨r.hi,r.lo,⟨r.ordered,le_rfl⟩,⟨le_rfl,r.ordered⟩,r.ordered⟩

/-- 构造使用 `noCapRule`、切点 `[0]`、给定深度与中枢表的 `Decomposition Nat`。 -/
def stage (xs : List (Seg Nat)) (depth : Nat) (zs : List (Center Nat))
    (chron : zs.Pairwise (fun a b => a.stop ≤ b.start))
    (actual : ∀ z ∈ zs, z.stop ≤ xs.length ∧ xs.extract z.start z.stop = z.cover) :
    Decomposition Nat :=
  let l : StageLedger noCapRule depth xs [0] :=
    {validMarks := by simp
     price := fun i => endpoints xs[i]
     legal := by simp
     completed := []
     aligned := rfl
     centers := zs
     chronological := chron
     actual := actual
     respectsCuts := by simp
     accounts := by simp
     origin := 0
     originBounded := Nat.zero_le _}
  ⟨depth,noCapRule,xs,[0],l,fun i => xs[i]?.map Seg.dir,by intro _ _; rfl⟩

/-- 构造仅登记单个中枢 `z` 的 `Decomposition Nat`。 -/
def one (xs : List (Seg Nat)) (z : Center Nat) (depth : Nat)
    (actual : z.stop ≤ xs.length ∧ xs.extract z.start z.stop = z.cover) :
    Decomposition Nat :=
  stage xs depth [z] (by simp) (by simpa using actual)

/-- 离开段实际起价 0 落在前序凸包 `[2, 3]` 之外的五段输入。 -/
def badEntryXs := [seg .down 2 3 0,seg .up 2 3 1,seg .down 2 3 2,
  seg .up 0 5 3,seg .down 4 5 4]

/-- `badEntryXs` 上取前 4 段构成的中枢。 -/
def badEntryZ := center badEntryXs 4 (by decide)

/-- 深度为 1、登记 `badEntryZ` 的分解。 -/
def badEntryD := one badEntryXs badEntryZ 1 (by decide)

/-- 见证最近中枢匹配、`thirdAt` 为真且切点合法，但 `EntryOK` 不成立且 `thirdPoint` 为假。 -/
theorem missingStart :
    badEntryD.recent badEntryD.origin 5 = some badEntryZ ∧
    badEntryZ.thirdAt .up badEntryD.steps 3 = true ∧
    (2 ≤ 5 ∧ 5 ≤ badEntryD.steps.length) ∧
    ¬ EntryOK badEntryD badEntryZ 5 ∧ thirdPoint badEntryD .up 5 = false := by
  refine ⟨by decide,by decide,by decide,?_,by decide⟩
  rintro (h | ⟨a,prior,x,b,hp,hv,hl,_⟩)
  · exact (by decide : 5-2 ≠ badEntryZ.stop) h
  · change some (0,5) = some (x,b) at hp
    change [seg .down 2 3 0,seg .up 2 3 1,seg .down 2 3 2] = a :: prior at hv
    cases hp
    cases hv
    exact (by decide +kernel : ¬ (hullInterval (seg .down 2 3 0).range
      [(seg .up 2 3 1).range,(seg .down 2 3 2).range]).lo ≤ 0) hl

/-- 推论：`badEntryD` 在切点 5 不满足 `StartOK`。 -/
theorem missingSeam : ¬ StartOK badEntryD badEntryZ 5 := by
  intro h
  exact missingStart.2.2.2.1 (start_entryOK _ _ _ (by decide) h)

/-- 折线 `[2, 0, 1, 0, 3, 2]` 对应的五段共端输入。 -/
def good := poly [2,0,1,0,3,2]

/-- `good` 上取前 4 段构成的中枢。 -/
def goodZ := center good 4 (by decide)

/-- 深度为 1 但中枢表为空的分解。 -/
def absentD := stage good 1 [] (by simp) (by simp)

/-- 见证未在账本中登记最近中枢时，`thirdAt` 与 `StartOK` 成立而 `thirdPoint` 为假。 -/
theorem missingRecent :
    absentD.recent absentD.origin 5 = none ∧
    goodZ.thirdAt .up absentD.steps 3 = true ∧ StartOK absentD goodZ 5 ∧
    thirdPoint absentD .up 5 = false :=
  ⟨by decide,by decide,Or.inr ⟨1,0,3,by decide,by decide⟩,by decide⟩

/-- 折线 `[0, 1, 0, 1, 0, 1]` 对应的五段无离开输入。 -/
def inert := poly [0,1,0,1,0,1]

/-- `inert` 上取前 4 段构成的中枢。 -/
def inertZ := center inert 4 (by decide)

/-- 深度为 1、登记 `inertZ` 的分解。 -/
def inertD := one inert inertZ 1 (by decide)

/-- 见证最近中枢匹配且 `StartOK` 成立，但 `thirdAt` 为假时 `thirdPoint` 也为假。 -/
theorem missingEvent :
    inertD.recent inertD.origin 5 = some inertZ ∧
    inertZ.thirdAt .up inertD.steps 3 = false ∧ StartOK inertD inertZ 5 ∧
    thirdPoint inertD .up 5 = false :=
  ⟨by decide,by decide,Or.inr ⟨0,1,0,by decide,by decide⟩,by decide⟩

/-- 深度为 0、登记 `goodZ` 的分解。 -/
def baseD := one good goodZ 0 (by decide)

/-- 见证深度为 0 时，`thirdAt`、`StartOK` 与 `thirdPoint` 皆为真，而 `isThirdBuy` 为假。 -/
theorem missingDepth :
    baseD.recent baseD.origin 5 = some goodZ ∧ goodZ.thirdAt .up baseD.steps 3 = true ∧
    StartOK baseD goodZ 5 ∧ thirdPoint baseD .up 5 = true ∧ isThirdBuy baseD 5 = false :=
  ⟨by decide,by decide,Or.inr ⟨1,0,3,by decide,by decide⟩,by decide,by decide⟩

/-- 离开段起价 1 不与前段终价 0 相接，但落在前序凸包 `[0, 2]` 内的五段输入。 -/
def insideXs := [seg .down 0 2 0,seg .up 0 1 1,seg .down 0 1 2,
  seg .up 1 3 3,seg .down 2 3 4]

/-- `insideXs` 上取前 4 段构成的中枢。 -/
def insideZ := center insideXs 4 (by decide)

/-- 深度为 1、登记 `insideZ` 的分解。 -/
def insideD := one insideXs insideZ 1 (by decide)

/-- 见证 `StartOK` 不是 `thirdPoint = true` 的必要条件：`¬ StartOK` 但 `EntryOK` 与 `thirdPoint` 均成立。 -/
theorem seam_not_necessary :
    insideD.recent insideD.origin 5 = some insideZ ∧
    insideZ.thirdAt .up insideD.steps 3 = true ∧ ¬ StartOK insideD insideZ 5 ∧
    EntryOK insideD insideZ 5 ∧ thirdPoint insideD .up 5 = true := by
  refine ⟨by decide,by decide,?_,?_,by decide⟩
  · rintro (h | ⟨a,x,b,hp,hc⟩)
    · exact (by decide : 5-2 ≠ insideZ.stop) h
    · change some (1,0) = some (a,x) at hp
      cases hp
      change some (1,3) = some (0,b) at hc
      cases hc
  · exact Or.inr ⟨seg .down 0 2 0,[seg .up 0 1 1,seg .down 0 1 2],1,3,
      by decide,by decide,by decide,by decide⟩

/-- 深度为 1、登记 `b4z` 的分解。 -/
def gapD := one b4xs b4z 1 (by decide)

/-- 见证 `cut - 2 = b4z.stop`（即 `5 - 2 = 3`）处不满足 `Seam`，但满足 `StartOK`、`b4z.thirdAt` 与 `thirdPoint`，而对照版 `pointWith fixedFirstPairThirdControl` 为假。 -/
theorem gapExemption :
    ¬ Seam gapD 5 ∧ StartOK gapD b4z 5 ∧ b4z.thirdAt .up gapD.steps 3 = true ∧
    thirdPoint gapD .up 5 = true ∧ pointWith fixedFirstPairThirdControl gapD .up 5 = false := by
  refine ⟨?_,Or.inl (by decide),by decide,by decide,by decide⟩
  rintro ⟨a,x,b,hp,hc⟩
  change some (2,0) = some (a,x) at hp
  cases hp
  change some (2,3) = some (0,b) at hc
  cases hc

/-- 见证 `thirdPoint gapD .up 5 = true`，但不存在最近中枢使对照谓词 `fixedFirstPairThirdControl` 在下标 `5 - 2` 为真。 -/
theorem S4_actual_A1_F1_counter :
    thirdPoint gapD .up 5 = true ∧
      ¬ (∃ z, gapD.recent gapD.origin 5 = some z ∧
        fixedFirstPairThirdControl z .up gapD.steps (5-2) = true) := by
  refine ⟨gapExemption.2.2.2.1,?_⟩
  rintro ⟨z,hz,hf⟩
  change some b4z = some z at hz
  cases hz
  exact (by decide : fixedFirstPairThirdControl b4z .up b4xs 3 ≠ true) hf

end ChanTest.Fm10bChoiceCases
