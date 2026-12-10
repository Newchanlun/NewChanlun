module

public import ChanLab.Proved.Signal.StructIso.Core
public import ChanLab.Proved.Tower.Polyline
import Chan.Proofs.InterfaceLaws

/-! # 深度零与整塔结构同构的异序型见证

两侧都由 `Tower.segsOfPricesNat` 构造，逐段来源均为 ⟨0, 1⟩。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open ChanLab.Tower

@[expose] public section

/-- 最短 2 段异序型结构同构对 A：`[0, 2, 1]`（首上，末点高于起点）。 -/
def iso2A : List (Seg Nat) := segsOfPricesNat [0, 2, 1]

/-- 最短 2 段异序型结构同构对 B：`[1, 2, 0]`（首上，末点低于起点）。 -/
def iso2B : List (Seg Nat) := segsOfPricesNat [1, 2, 0]

/-- 2 段异序型 `AltSeq` 对 A。 -/
def iso2AAlt : AltSeq Nat :=
  ⟨iso2A, by decide +kernel⟩

/-- 2 段异序型 `AltSeq` 对 B。 -/
def iso2BAlt : AltSeq Nat :=
  ⟨iso2B, by decide +kernel⟩

/-- 3 段有中枢核心（`CanSeedCenter = true`）的异序型同构对 A：`[0, 1, 0, 1]`。 -/
def iso3A : List (Seg Nat) := segsOfPricesNat [0, 1, 0, 1]

/-- 3 段有中枢核心（`CanSeedCenter = true`）的异序型同构对 B：`[0, 1, 0, 2]`。 -/
def iso3B : List (Seg Nat) := segsOfPricesNat [0, 1, 0, 2]

/-- 4 段有切点（`walkRow = [3]`）的异序型同构对 A：`[0, 1, 0, 3, 2]`。 -/
def iso4A : List (Seg Nat) := segsOfPricesNat [0, 1, 0, 3, 2]

/-- 4 段有切点（`walkRow = [3]`）的异序型同构对 B：`[0, 2, 1, 4, 3]`。 -/
def iso4B : List (Seg Nat) := segsOfPricesNat [0, 2, 1, 4, 3]

/-- 5 段带三买（`cut = 5` 处 `isThirdBuy = true`）的异序型同构对 A：`[1, 0, 1, 0, 3, 2]`。 -/
def iso5A : List (Seg Nat) := segsOfPricesNat [1, 0, 1, 0, 3, 2]

/-- 5 段带三买（`cut = 5` 处 `isThirdBuy = true`）的异序型同构对 B：`[1, 0, 2, 0, 3, 2]`。 -/
def iso5B : List (Seg Nat) := segsOfPricesNat [1, 0, 2, 0, 3, 2]

end

public section

/-- 辅助：长度为 2 的段列对任意 `s j` 都不可能形成 3 段中枢窗口。 -/
private theorem window?_none_of_length_two {A : Type _} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (s j : Nat) :
    Center.window? xs s j = none := by
  unfold Center.window?
  split
  · rfl
  · have hlen_ext : (xs.extract s j).length ≤ 2 := by
      simp only [List.extract, List.length_take, List.length_drop]
      omega
    cases he : xs.extract s j with
    | nil => rfl
    | cons a t1 =>
      cases t1 with
      | nil => rfl
      | cons b t2 =>
        cases t2 with
        | nil => rfl
        | cons c t3 =>
          rw [he] at hlen_ext
          simp at hlen_ext

/-- 辅助：长度为 2 的段列任意位置均 `CanSeedCenter = false`。 -/
private theorem canSeedCenter_false_of_length_two {A : Type _} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (s : Nat) :
    CanSeedCenter xs s = false := by
  unfold CanSeedCenter
  have h1 : xs[s + 2]? = none := List.getElem?_eq_none (by omega)
  cases xs[s]? <;> cases xs[s + 1]? <;> simp [h1]

/-- 辅助：长度为 2 的段列在任意规则参数下 `firstSeedIn` 恒为 `none`。 -/
private theorem firstSeedIn_none_of_length_two {A : Type _} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (pos hi : Nat) :
    firstSeedIn xs pos hi = none := by
  unfold firstSeedIn
  split
  · apply List.find?_eq_none.mpr
    intro s _
    simp [canSeedCenter_false_of_length_two hlen s]
  · rfl

/-- 辅助：长度为 2 的段列在默认九段规则下任意 `(k, past, i, j)` 均无合法块评分。 -/
private theorem rank_none_of_length_two {A : Type} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (k : Nat) (past : List Nat) (i j : Nat) :
    RRule.{0}.rank k xs past i j = none := by
  cases h : RRule.{0}.rank k xs past i j with
  | none => rfl
  | some sc =>
    exfalso
    have hlaw := carryNine_default_interfaceLaws.{0} k xs []
      (OrderEmb.strict (id : A → A) (fun _ _ h => h)) past i j
    unfold checkStageInterfaceLaws at hlaw
    simp only [h, Option.isSome_some, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at hlaw
    omega

/-- 辅助：长度为 2 的段列在默认九段规则下 `winners` 恒为空。 -/
private theorem winners_nil_of_length_two {A : Type} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (k : Nat) (past : List Nat) (i : Nat) :
    winners RRule.{0} k xs past i = [] := by
  have hends : RRule.{0}.ends k xs past i = [] := by
    unfold BlockRule.ends
    have hfm : ∀ l : List Nat,
        l.filterMap (fun j =>
          if i < j then (RRule.{0}.rank k xs past i j).map (fun s => (j, s)) else none) = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons a tl ih =>
        simp [rank_none_of_length_two hlen k past i a, ih]
    exact hfm _
  unfold winners
  rw [hends]
  rfl

/-- 辅助：长度为 2 的段列在默认规则下 `walkRow` 恒为空。 -/
private theorem walkRow_nil_of_length_two {A : Type} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (k : Nat) (past : List Nat) (i : Nat) :
    walkRow RRule.{0} k xs past i = [] := by
  unfold walkRow
  rw [winners_nil_of_length_two hlen k past i]

/-- 辅助：长度为 2 的段列 `confirmedWalk` 恒为空。 -/
private theorem confirmedWalk_nil_of_length_two {A : Type} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (k : Nat) (past : List Nat) (i : Nat) :
    confirmedWalk RRule.{0} k xs past i = [] := by
  unfold confirmedWalk
  rw [winners_nil_of_length_two hlen k past i]

/-- 辅助：长度为 2 的段列 `confirmedRow` 恒为空。 -/
private theorem confirmedRow_nil_of_length_two {A : Type} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (k : Nat) :
    confirmedRow RRule.{0} k xs = [] :=
  confirmedWalk_nil_of_length_two hlen k [] 0

/-- 辅助：长度为 2 的段列 `greedyCenters` 恒为空。 -/
private theorem greedyCenters_nil_of_length_two {A : Type _} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length = 2) (pol : CenterPolicy) (pos hi : Nat) :
    greedyCenters pol xs pos hi = [] := by
  rw [greedyCenters.eq_def]
  have hfs := firstSeedIn_none_of_length_two hlen pos hi
  split
  · rfl
  · rename_i s hs
    rw [hfs] at hs
    cases hs

/-- 辅助：长度为 2 的任意段列在 `origin ≤ 2` 时 `decompAtDepth0?` 必返回无中枢的深度 0 分解。 -/
private theorem decompAtDepth0?_of_length_two {A : Type} [LinearOrder A]
    (pol : CenterPolicy) {xs : List (Seg A)} (hlen : xs.length = 2)
    (origin : Nat) (ho : origin ≤ 2) :
    ∃ d : Decomposition A,
      decompAtDepth0? pol RRule.{0} origin xs = some d ∧
      d.depth = 0 ∧ d.origin = origin ∧ d.steps.length = 2 ∧ d.ledger.centers = [] := by
  have hrow : walkRow RRule.{0} 0 xs [] 0 = [] := walkRow_nil_of_length_two hlen 0 [] 0
  have horg : origin ≤ xs.length := by omega
  have hval : ([0] : List Nat) ≠ [] ∧ ([0] : List Nat).IsChain (· < ·) ∧ (∀ j ∈ ([0] : List Nat), j ≤ xs.length) := by
    refine ⟨by simp, by simp, ?_⟩
    intro j hj; simp at hj; omega
  have hleg : ∀ p ∈ (([0] : List Nat).zip ([0] : List Nat).tail).zipIdx,
      (RRule.{0}.rank 0 xs (([0] : List Nat).take p.2).reverse p.1.1 p.1.2).isSome = true := by
    intro p hp; simp at hp
  unfold decompAtDepth0?
  rw [hrow]
  unfold certifyStage
  dsimp only
  split_ifs
  refine ⟨_, rfl, rfl, rfl, hlen, ?_⟩
  show (mkFinishedList pol xs ([] : List (Nat × Nat)) _).flatMap Finished.centers ++
      greedyCenters pol xs 0 xs.length = []
  rw [greedyCenters_nil_of_length_two hlen]
  rfl

/-- 辅助：当两个分解都没有任何中枢（`recent = none`）且深度、起点与步表长度相同时，
全部阶段与信号谓词在所有切点与方向上均一致。 -/
private theorem signals_eq_of_no_centers {A B : Type _} [LinearOrder A] [LinearOrder B]
    (d1 : Decomposition A) (d2 : Decomposition B)
    (hdepth : d1.depth = d2.depth)
    (horig : d1.origin = d2.origin) (hlen : d1.steps.length = d2.steps.length)
    (hrec1 : ∀ cut, d1.recent d1.origin cut = none)
    (hrec2 : ∀ cut, d2.recent d2.origin cut = none) :
    ∀ cut side,
      phaseAt d1 cut = phaseAt d2 cut ∧
      thirdGeometry d1 side cut = thirdGeometry d2 side cut ∧
      thirdPoint d1 side cut = thirdPoint d2 side cut ∧
      isThirdBuy d1 cut = isThirdBuy d2 cut ∧
      isThirdSell d1 cut = isThirdSell d2 cut ∧
      isPseudoThirdBuy d1 cut = isPseudoThirdBuy d2 cut ∧
      isPseudoThirdSell d1 cut = isPseudoThirdSell d2 cut ∧
      oscillationPoint d1 side cut = oscillationPoint d2 side cut ∧
      isOscillationBuy d1 cut = isOscillationBuy d2 cut ∧
      isOscillationSell d1 cut = isOscillationSell d2 cut ∧
      isConfirmedOscillationBuy d1 cut = isConfirmedOscillationBuy d2 cut ∧
      isConfirmedOscillationSell d1 cut = isConfirmedOscillationSell d2 cut := by
  intro cut side
  have hph : phaseAt d1 cut = phaseAt d2 cut := by
    unfold phaseAt
    rw [hrec1 cut, hrec2 cut, horig, hlen]
  have htg_false : ∀ s, thirdGeometry d1 s cut = false ∧ thirdGeometry d2 s cut = false := by
    intro s
    unfold thirdGeometry
    rw [hrec1 cut, hrec2 cut]
    simp
  have htp_false : ∀ s, thirdPoint d1 s cut = false ∧ thirdPoint d2 s cut = false := by
    intro s
    unfold thirdPoint
    rw [(htg_false s).1, (htg_false s).2]
    simp
  have hop_false : ∀ s, oscillationPoint d1 s cut = false ∧ oscillationPoint d2 s cut = false := by
    intro s
    unfold oscillationPoint
    rw [hrec1 cut, hrec2 cut]
    simp
  have htg : thirdGeometry d1 side cut = thirdGeometry d2 side cut := by
    rw [(htg_false side).1, (htg_false side).2]
  have htp : thirdPoint d1 side cut = thirdPoint d2 side cut := by
    rw [(htp_false side).1, (htp_false side).2]
  have hop : oscillationPoint d1 side cut = oscillationPoint d2 side cut := by
    rw [(hop_false side).1, (hop_false side).2]
  refine ⟨hph, htg, htp, ?_, ?_, ?_, ?_, hop, ?_, ?_, ?_, ?_⟩
  · unfold isThirdBuy; rw [hdepth, (htp_false .up).1, (htp_false .up).2]
  · unfold isThirdSell; rw [hdepth, (htp_false .down).1, (htp_false .down).2]
  · unfold isPseudoThirdBuy; rw [hdepth, (htp_false .up).1, (htp_false .up).2]
  · unfold isPseudoThirdSell; rw [hdepth, (htp_false .down).1, (htp_false .down).2]
  · unfold isOscillationBuy; rw [(hop_false .up).1, (hop_false .up).2]
  · unfold isOscillationSell; rw [(hop_false .down).1, (hop_false .down).2]
  · unfold isConfirmedOscillationBuy isOscillationBuy; rw [(hop_false .up).1, (hop_false .up).2]; simp
  · unfold isConfirmedOscillationSell isOscillationSell; rw [(hop_false .down).1, (hop_false .down).2]; simp

/-- 2 段最短反例 `iso2A = [0, 2, 1]` 与 `iso2B = [1, 2, 0]` 满足完整的单层 `StructIso RRule`。 -/
theorem iso2A_iso2B_structIso : StructIso RRule.{0} iso2A iso2B := by
  have hlenA : iso2A.length = 2 := by decide +kernel
  have hlenB : iso2B.length = 2 := by decide +kernel
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases i with _ | _ | k
    · decide +kernel
    · decide +kernel
    · simp [iso2A, iso2B, segsOfPricesNat, mkSegNat]
  · intro k past i
    rw [walkRow_nil_of_length_two hlenA, walkRow_nil_of_length_two hlenB]
  · intro k
    rw [confirmedRow_nil_of_length_two hlenA, confirmedRow_nil_of_length_two hlenB]
  · intro s j
    rw [window?_none_of_length_two hlenA, window?_none_of_length_two hlenB]
  · intro pol pos hi
    rw [greedyCenters_nil_of_length_two hlenA, greedyCenters_nil_of_length_two hlenB]
  · intro pol origin
    by_cases ho : origin ≤ 2
    · obtain ⟨d1, h1, hd1, ho1, hl1, hc1⟩ := decompAtDepth0?_of_length_two pol hlenA origin ho
      obtain ⟨d2, h2, hd2, ho2, hl2, hc2⟩ := decompAtDepth0?_of_length_two pol hlenB origin ho
      rw [h1, h2]
      refine signals_eq_of_no_centers d1 d2 (by omega) (by omega) (by omega) ?_ ?_
      · intro cut; unfold Decomposition.recent; rw [hc1]; rfl
      · intro cut; unfold Decomposition.recent; rw [hc2]; rfl
    · have h1 : decompAtDepth0? pol RRule.{0} origin iso2A = none := by
        unfold decompAtDepth0? certifyStage
        have : ¬ origin ≤ iso2A.length := by omega
        simp [this]
      have h2 : decompAtDepth0? pol RRule.{0} origin iso2B = none := by
        unfold decompAtDepth0? certifyStage
        have : ¬ origin ≤ iso2B.length := by omega
        simp [this]
      rw [h1, h2]
      trivial

/-- `iso2A` 与 `iso2B` 在整座规范级别塔切点表上也完全一致，满足 `TowerStructIso`。 -/
theorem iso2A_iso2B_towerStructIso (dir : CoarseDirPolicy) :
    TowerStructIso RRule.{0} dir iso2AAlt iso2BAlt := by
  refine ⟨iso2A_iso2B_structIso, ?_⟩
  cases dir
  decide +kernel

/-- 但 `iso2A = [0, 2, 1]` 与 `iso2B = [1, 2, 0]` 序型不同（首尾端点次序 `0 < 1` 与 `1 > 0` 相反）。 -/
theorem iso2A_iso2B_not_sameSegOrderType : ¬ SameSegOrderType iso2A iso2B := by
  intro h
  have hord := h.2.2 0 1 (iso2A[0]'(by decide +kernel)) (iso2A[1]'(by decide +kernel))
    (iso2B[0]'(by decide +kernel)) (iso2B[1]'(by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 3
  have h1 : segEnd (iso2A[0]'(by decide +kernel)) 0 ≤ segEnd (iso2A[1]'(by decide +kernel)) 3 := by
    decide +kernel
  have h2 : ¬ (segEnd (iso2B[0]'(by decide +kernel)) 0 ≤ segEnd (iso2B[1]'(by decide +kernel)) 3) := by
    decide +kernel
  exact h2 (hord.mp h1)

/-- 3 段有中枢核心的异序型同构见证：`iso3A` 与 `iso3B` 在深度 0 上切点、中枢与全部信号一致，但序型不同。 -/
theorem iso3A_iso3B_nontrivial_witness :
    CanSeedCenter iso3A 0 = true ∧
    CanSeedCenter iso3B 0 = true ∧
    walkRow RRule.{0} 0 iso3A [] 0 = walkRow RRule.{0} 0 iso3B [] 0 ∧
    (greedyCenters .maxExt iso3A 0 3).map (fun z => (z.start, z.stop)) =
      (greedyCenters .maxExt iso3B 0 3).map (fun z => (z.start, z.stop)) ∧
    ¬ SameSegOrderType iso3A iso3B := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  have hord := h.2.2 2 0 (iso3A[2]'(by decide +kernel)) (iso3A[0]'(by decide +kernel))
    (iso3B[2]'(by decide +kernel)) (iso3B[0]'(by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 1
  have h1 : segEnd (iso3A[2]'(by decide +kernel)) 1 ≤ segEnd (iso3A[0]'(by decide +kernel)) 1 := by
    decide +kernel
  have h2 : ¬ (segEnd (iso3B[2]'(by decide +kernel)) 1 ≤ segEnd (iso3B[0]'(by decide +kernel)) 1) := by
    decide +kernel
  exact h2 (hord.mp h1)

/-- 4 段有切点的异序型同构见证：`iso4A = [0, 1, 0, 3, 2]` 与 `iso4B = [0, 2, 1, 4, 3]`
均在 `cut = 3` 切出首块且中枢起止相同，但序型不同。 -/
theorem iso4A_iso4B_cut_witness :
    walkRow RRule.{0} 0 iso4A [] 0 = [3] ∧
    walkRow RRule.{0} 0 iso4B [] 0 = [3] ∧
    (greedyCenters .maxExt iso4A 0 3).map (fun z => (z.start, z.stop)) = [(0, 3)] ∧
    (greedyCenters .maxExt iso4B 0 3).map (fun z => (z.start, z.stop)) = [(0, 3)] ∧
    ¬ SameSegOrderType iso4A iso4B := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  have hord := h.2.2 1 0 (iso4A[1]'(by decide +kernel)) (iso4A[0]'(by decide +kernel))
    (iso4B[1]'(by decide +kernel)) (iso4B[0]'(by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 0 0
  have h1 : segEnd (iso4A[1]'(by decide +kernel)) 0 ≤ segEnd (iso4A[0]'(by decide +kernel)) 0 := by
    decide +kernel
  have h2 : ¬ (segEnd (iso4B[1]'(by decide +kernel)) 0 ≤ segEnd (iso4B[0]'(by decide +kernel)) 0) := by
    decide +kernel
  exact h2 (hord.mp h1)

/-- 5 段带三买的异序型同构见证：`iso5A = [1, 0, 1, 0, 3, 2]` 与 `iso5B = [1, 0, 2, 0, 3, 2]`
均在 `cut = 4` 切出首块、`0..4` 形成唯一最大延伸中枢且在 `cut = 5` 构成标准三买几何，但序型不同。 -/
theorem iso5A_iso5B_thirdBuy_witness :
    walkRow RRule.{0} 0 iso5A [] 0 = [4] ∧
    walkRow RRule.{0} 0 iso5B [] 0 = [4] ∧
    (greedyCenters .maxExt iso5A 0 4).map (fun z => (z.start, z.stop)) = [(0, 4)] ∧
    (greedyCenters .maxExt iso5B 0 4).map (fun z => (z.start, z.stop)) = [(0, 4)] ∧
    (match Center.window? iso5A 0 4, Center.window? iso5B 0 4 with
      | some z1, some z2 => z1.thirdAt .up iso5A 3 && z2.thirdAt .up iso5B 3
      | _, _ => false) = true ∧
    ¬ SameSegOrderType iso5A iso5B := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  have hord := h.2.2 1 0 (iso5A[1]'(by decide +kernel)) (iso5A[0]'(by decide +kernel))
    (iso5B[1]'(by decide +kernel)) (iso5B[0]'(by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 1 1
  have h1 : segEnd (iso5A[1]'(by decide +kernel)) 1 ≤ segEnd (iso5A[0]'(by decide +kernel)) 1 := by
    decide +kernel
  have h2 : ¬ (segEnd (iso5B[1]'(by decide +kernel)) 1 ≤ segEnd (iso5B[0]'(by decide +kernel)) 1) := by
    decide +kernel
  exact h2 (hord.mp h1)

end

end ChanLab.Signal
