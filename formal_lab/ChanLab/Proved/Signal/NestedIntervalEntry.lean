module

public import ChanLab.Proved.Signal.SignalGapBound
public import ChanLab.Proved.Tower.BacktestNoRepaint
public import ChanLab.Proved.Tower.BlockLengthBounds
public import ChanLab.Proved.Tower.ThirdDeparturePersist
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.OrderIntervals

/-!
# S2：区间套入场的结构定理与可判定充分条件（#2634 猜想第三批己）

研究第 1 层（`canonicalCuts` 第 1 行或 `walkRow R 1`，以及经 `decompAtDepth1?` 求值的第 1 层第三类买卖点）
确立时，对应的底层原始下标 `c` 上第 0 层的信号情况：

1. **弱版区间套恒成立（任意确定性最小三段规则、任意粗化方向策略、任意 `AltSeq P`）**：
   - `canonicalCuts_row1_tail_subset_row0`：`canonicalCuts` 第 1 行除首元 `0` 外的每个切点必为第 0 层切点；
   - `level1_cut_maps_to_level0_cut`：任意 `1 ≤ cut1 ≤ (walkRow r 0 base.items [] 0).length`
     映射回底层后必为第 0 层切点，且 `(prev, c) ∈ rowBlocks (walkRow r 0 base.items [] 0)`；
   - `level1_thirdPoint_maps_to_level0_cut`：经 `decompAtDepth1?` 提取的第 1 层分解上，
     每处 `isThirdBuy d1 cut1` 或 `isThirdSell d1 cut1` 对应的底层下标必为第 0 层切点。
2. **强版区间套（第 0 层交易信号：确认版震荡买卖点或类三买卖点）的可判定充分条件**：
   无条件强版被 19 段与 22 段反例否证（见 `ChanLab.Refuted.Signal.NestedIntervalSignalAlways`），
   原因是落在第 0 层升级块（九段封顶或途径二）尾部时，末段可停在核内或位于序列末端。
   本文件在 `R := carryNineRule CarryNineParams.default`、`.maxExt` 口径与 `Zigzag P` 上证明：
   - **充分条件 A（精确落在底层下标 `c`）**（`ordinary_block_end_confirmedOsc`）：
     只要收尾于 `c` 的第 0 层块 `(prev, c)` 是普通脱核块（可判定条件
     `carryClass CarryNineParams.default xs [] prev c = some 0`），且满足 `EndAtExtremes d0`，
     则 `c < xs.length` 且在 `c` 处必触发确认版震荡买点（向下脱核）或卖点（向上脱核）；
   - **充分条件 B（底层类三买卖点落在 `c + 1`）**（`ordinary_block_ge4_pseudoThird_next`）：
     在条件 A 之上若首枢长度不少于 4（`firstSeedFrom xs prev = some seed ∧ seed + 4 ≤ c`）
     且满足 `StartAtExtremes d0`，则在紧随其后的切点 `c + 1` 处必触发类三买点（向上脱核）或类三卖点（向下脱核）；
   - **推论**（`nested_level1_event_ordinary_has_level0_signal`）：直接特化到第 1 层块尾与第 1 层第三类买卖点。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Path Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws Chan.Proofs.OrderIntervals
open ChanLab.Tower

universe u

@[expose] public section

/-- 段的实际入口价位于该段的方向起端（上段为低点、下段为高点）；对一切折线 `prices ps` 恒成立。 -/
def StartAtExtremes {P : Type u} [LinearOrder P] (d : Decomposition P) : Prop :=
  ∀ (i : Nat) (hi : i < d.steps.length), (d.ledger.price ⟨i, hi⟩).entry = d.steps[i].zigStart

/-- 切点 `c` 处是否存在第 0 层交易信号（类三买卖点或确认版震荡买卖点）。 -/
def hasLevel0TradingSignal {P : Type u} [LinearOrder P] (d0 : Decomposition P) (c : Nat) : Bool :=
  isPseudoThirdBuy d0 c || isPseudoThirdSell d0 c ||
  isConfirmedOscillationBuy d0 c || isConfirmedOscillationSell d0 c

/-- 第 1 层局部下标 `cut1` 对应的底层原始坐标。 -/
def level1RawMap {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (base : AltSeq P) (cut1 : Nat) : Nat :=
  (0 :: walkRow r 0 base.items [] 0)[cut1]?.getD 0

/-- 第 1 层局部下标 `cut1` 对应的收尾第 0 层块起点（`0 :: walkRow` 中紧邻的前一切点）。 -/
def level1BlockPrevCut {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (base : AltSeq P) (cut1 : Nat) : Nat :=
  (0 :: walkRow r 0 base.items [] 0)[cut1 - 1]?.getD 0

end

public section

variable {P : Type u} [LinearOrder P]

/-! ## 一、弱版区间套：第 1 层块尾与三买卖点必落于第 0 层切点 -/

theorem isChain_lt_cons_lt : ∀ {a : Nat} {l : List Nat},
    List.IsChain (· < ·) (a :: l) → ∀ x ∈ l, a < x
  | _, [], _, _, h => by cases h
  | a, b :: t, hc, x, hx => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.mp hx with rfl | htail
    · exact hc.1
    · exact Nat.lt_trans hc.1 (isChain_lt_cons_lt hc.2 x htail)

theorem mapM_option_length {α β : Type _} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      simp only [hx] at h
      cases hxs : xs.mapM f with
      | none => simp [hxs] at h
      | some zs =>
        simp only [hxs, pure, Option.some.injEq] at h
        subst h
        simp [mapM_option_length hxs]

/-- **弱版区间套（`canonicalCuts` 第 1 行）**：
对任意满足 `DeterministicRule` 与 `MinThree` 的规则、任意粗化方向策略 `dir` 与任意 `AltSeq P`，
若 `canonicalCuts r dir base = raw0 :: raw1 :: rest`，则第 1 行除首元 `0` 外的每个切点均属于
第 0 层规范切点行 `walkRow r 0 base.items [] 0`。 -/
theorem canonicalCuts_row1_tail_subset_row0 {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    (hd : DeterministicRule r) (hm : MinThree r) (base : AltSeq P)
    {raw0 raw1 : List Nat} {rest : List (List Nat)}
    (hcuts : canonicalCuts r dir base = raw0 :: raw1 :: rest) :
    ∀ c ∈ raw1.tail, c ∈ walkRow r 0 base.items [] 0 := by
  obtain ⟨t, _, ht_cuts⟩ := canonicalCuts_exists_localCanonical (dir := dir) hd hm base
  have hraw0 : raw0 = 0 :: walkRow r 0 base.items [] 0 := by
    unfold canonicalCuts at hcuts
    cases hlen : base.items.length with
    | zero =>
      rw [hlen] at hcuts; simp [canonicalCutsGo] at hcuts
    | succ f =>
      rw [hlen] at hcuts
      unfold canonicalCutsGo at hcuts
      cases hwr : walkRow r 0 (Stage.bottom base).items [] 0 with
      | nil => rw [hwr] at hcuts; cases hcuts
      | cons j js =>
        rw [hwr] at hcuts
        dsimp only at hcuts
        cases ha : (Stage.bottom base).ascend dir ((0 :: j :: js).map fun idx => (Stage.bottom base).raw[idx]?.getD 0) with
        | none => rw [ha] at hcuts; cases hcuts
        | some q =>
          rw [ha] at hcuts
          injection hcuts with h0 _
          have hwr' : walkRow r 0 base.items [] 0 = j :: js := hwr
          have hmap : (0 :: j :: js).map (fun idx => (Stage.bottom base).raw[idx]?.getD 0) = 0 :: j :: js := by
            have hw := walkRow_walk r 0 base.items hd [] 0
            rw [hwr'] at hw
            have hle := (walk_marks_valid hw (Nat.zero_le _)).2
            have hcongr : (0 :: j :: js).map (fun idx => (Stage.bottom base).raw[idx]?.getD 0) =
                (0 :: j :: js).map id := by
              apply List.map_congr_left
              intro idx hidx
              have hlt : idx < base.items.length + 1 := Nat.lt_succ_of_le (hle idx hidx)
              simp [Stage.bottom, List.getElem?_range hlt]
            simpa using hcongr
          rw [hwr', ← h0, hmap]
  cases hr : t.partition.rows with
  | nil =>
    have : t.cuts = [] := by simp [LevelTower.cuts, hr]
    rw [ht_cuts, hcuts] at this; cases this
  | cons r0 rs =>
    cases rs with
    | nil =>
      have : t.cuts = [r0.marks] := by simp [LevelTower.cuts, hr]
      rw [ht_cuts, hcuts] at this; cases this
    | cons r1 rs' =>
      have heq : r0.marks :: r1.marks :: rs'.map CutChain.marks = raw0 :: raw1 :: rest := by
        have h : t.cuts = r0.marks :: r1.marks :: rs'.map CutChain.marks := by
          simp [LevelTower.cuts, hr]
        rw [← h, ht_cuts, hcuts]
      injection heq with hr0_eq heq2
      injection heq2 with hr1_eq _
      have hnest := t.partition.nested (r0, r1) (by rw [hr]; simp)
      have hanch := t.anchored r1 (by rw [hr]; simp)
      have hinc := r1.increasing
      intro c hc
      have hcmem1 : c ∈ r1.marks := by
        rw [hr1_eq]
        exact List.mem_of_mem_tail hc
      have hcmem0 : c ∈ r0.marks := hnest c hcmem1
      rw [hr0_eq, hraw0] at hcmem0
      have hcpos : 0 < c := by
        cases hrm : r1.marks with
        | nil => exact absurd hrm r1.nonempty
        | cons x xs =>
          have hx0 : x = 0 := by
            unfold CutChain.anchoredZero at hanch
            rw [hrm] at hanch
            simpa using hanch
          subst hx0
          rw [hrm] at hinc
          rw [← hr1_eq, hrm] at hc
          exact isChain_lt_cons_lt hinc c hc
      rcases List.mem_cons.mp hcmem0 with rfl | htail
      · omega
      · exact htail

/-- **弱版区间套（下标映射版）**：
对任意规则 `r`、任意 `AltSeq P` 与任意 `1 ≤ cut1 ≤ (walkRow r 0 base.items [] 0).length`，
`level1RawMap r base cut1` 必属于 `walkRow r 0 base.items [] 0`，
且 `(level1BlockPrevCut r base cut1, level1RawMap r base cut1)` 必为 `rowBlocks (walkRow r 0 base.items [] 0)` 中的块。 -/
theorem level1_cut_maps_to_level0_cut {r : BlockRule.{u}} (base : AltSeq P) {cut1 : Nat}
    (hlo : 1 ≤ cut1) (hhi : cut1 ≤ (walkRow r 0 base.items [] 0).length) :
    level1RawMap r base cut1 ∈ walkRow r 0 base.items [] 0 ∧
      (level1BlockPrevCut r base cut1, level1RawMap r base cut1) ∈
        rowBlocks (walkRow r 0 base.items [] 0) := by
  set row0 := walkRow r 0 base.items [] 0
  have hlt : cut1 - 1 < row0.length := by omega
  have hraw : level1RawMap r base cut1 = row0[cut1 - 1]'hlt := by
    unfold level1RawMap
    change (0 :: row0)[cut1]?.getD 0 = row0[cut1 - 1]'hlt
    cases cut1 with
    | zero => omega
    | succ k =>
      simp only [List.getElem?_cons_succ, Nat.add_sub_cancel]
      rw [List.getElem?_eq_getElem (by omega : k < row0.length)]
      rfl
  have hprev : level1BlockPrevCut r base cut1 = (0 :: row0)[cut1 - 1]'(by simp; omega) := by
    unfold level1BlockPrevCut
    change (0 :: row0)[cut1 - 1]?.getD 0 = (0 :: row0)[cut1 - 1]'(by simp; omega)
    rw [List.getElem?_eq_getElem (by simp; omega)]
    rfl
  refine ⟨by rw [hraw]; exact List.getElem_mem hlt, ?_⟩
  unfold rowBlocks
  have hlt_zip : cut1 - 1 < ((0 :: row0).zip row0).length := by simp; omega
  have hget : ((0 :: row0).zip row0)[cut1 - 1]'hlt_zip =
      (level1BlockPrevCut r base cut1, level1RawMap r base cut1) := by
    simp [List.getElem_zip, hprev, hraw]
  rw [← hget]
  exact List.getElem_mem hlt_zip

/-- 辅助引理：从规范塔提取的深度 1 分解，其段数恰好等于第 0 层切点数 `(walkRow r 0 base.items [] 0).length`。 -/
theorem decompAtDepth1?_steps_length {pol : CenterPolicy} {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    (hd : DeterministicRule r) (hm : MinThree r) (base : AltSeq P) {origin : Nat}
    {d1 : Decomposition P} (hd1 : decompAtDepth1? pol r dir origin base = some d1) :
    d1.steps.length = (walkRow r 0 base.items [] 0).length := by
  obtain ⟨t, ht, hloc, _⟩ := canonicalTower?_isSome r dir hd hm base
  unfold decompAtDepth1? decompAtDepth? at hd1
  rw [ht] at hd1
  dsimp only at hd1
  unfold Decomposition.ofTowerStage? at hd1
  split at hd1
  · cases hd1
  · rename_i levels top hs
    -- 先证 `t.cuts` 非空（否则 `levels = []`，深度 1 越界返回 `none`），且首层由 `0 :: walkRow` 上升
    cases hct : t.cuts with
    | nil =>
      unfold LevelTower.stages? at hs
      rw [hct] at hs
      simp [realize] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp at hd1
    | cons raw0 rest =>
      unfold LevelTower.stages? at hs
      rw [hct] at hs
      unfold realize at hs
      cases ha : (Stage.bottom base).ascend dir raw0 with
      | none => simp [ha] at hs
      | some q =>
        obtain ⟨localCuts0, stage1⟩ := q
        simp only [ha, bind, Option.bind] at hs
        cases hr : realize dir stage1 rest with
        | none => simp [hr] at hs
        | some qq =>
          obtain ⟨more, last⟩ := qq
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          -- 由 `IsLocalCanonical t` 得 `localCuts0 = 0 :: walkRow r 0 base.items [] 0`
          have hdet0 : DeterministicBlocks r 0 base.items localCuts0 = true := by
            unfold IsLocalCanonical LevelTower.stages? at hloc
            rw [hct] at hloc
            simp only [realize, ha, bind, Option.bind, hr, Bool.and_eq_true] at hloc
            exact List.all_eq_true.mp hloc.1 ((Stage.bottom base, localCuts0), 0) (by simp)
          obtain ⟨tail, hlc, hw⟩ := blocks_walk r 0 base.items hdet0
          have hweq := walkRow_eq_of_walk r 0 base.items hw
          rw [← hweq] at hlc
          -- 由 `ascend` 得 `stage1.items.length = localCuts0.length - 1 = (walkRow ...).length`
          have hs1_len : stage1.items.length = (walkRow r 0 base.items [] 0).length := by
            unfold Stage.ascend at ha
            split at ha
            · cases ha
            · simp only [bind, Option.bind] at ha
              cases hmap : (((raw0.map fun j => (Stage.bottom base).raw.idxOf j).zip
                  (raw0.map fun j => (Stage.bottom base).raw.idxOf j).tail).mapM
                  fun p => BlockRule.coarsen (Stage.bottom base).items p.1 p.2 dir) with
              | none => simp [hmap] at ha
              | some blks =>
                simp only [hmap, Option.some.injEq, Prod.mk.injEq] at ha
                obtain ⟨hlc_eq, hs1_eq⟩ := ha
                rw [← hs1_eq]
                dsimp only
                have hlen_m := mapM_option_length hmap
                rw [hlc_eq] at hlen_m
                rw [hlc] at hlen_m
                simpa [List.length_zip, List.length_tail] using hlen_m
          -- 现在分析 `d1.steps` 必为 `stage1.items`
          cases hrest : rest with
          | nil =>
            rw [hrest] at hr
            simp only [realize, Option.some.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr
            simp only [List.length_cons, List.length_nil] at hd1
            split at hd1
            · cases hd1
            · rename_i stage marks hst
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hst
              obtain ⟨hst_eq, _⟩ := hst
              subst hst_eq
              split at hd1
              · cases hd1
              · injection hd1 with hd1_eq
                rw [← hd1_eq]
                exact hs1_len
          | cons raw1 rest' =>
            rw [hrest] at hr
            unfold realize at hr
            cases ha1 : stage1.ascend dir raw1 with
            | none => simp [ha1] at hr
            | some q1 =>
              simp only [ha1, bind, Option.bind] at hr
              cases hr1 : realize dir q1.2 rest' with
              | none => simp [hr1] at hr
              | some qq1 =>
                simp only [hr1, Option.some.injEq, Prod.mk.injEq] at hr
                obtain ⟨rfl, rfl⟩ := hr
                have hne1 : ((1 : Nat) == qq1.1.length + 1 + 1) = false := by simp
                split at hd1
                · cases hd1
                · rename_i stage marks hst
                  simp only [List.length_cons, hne1, Bool.false_eq_true, ↓reduceIte,
                    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                    Prod.mk.injEq] at hst
                  obtain ⟨hst_eq, _⟩ := hst
                  subst hst_eq
                  split at hd1
                  · cases hd1
                  · injection hd1 with hd1_eq
                    rw [← hd1_eq]
                    exact hs1_len

/-- **弱版区间套（第 1 层第三类买卖点）**：
经 `decompAtDepth1?` 提取的第 1 层分解上，每处第 1 层三买（`isThirdBuy d1 cut1`）或三卖（`isThirdSell d1 cut1`），
其对应底层下标 `level1RawMap r base cut1` 必为第 0 层切点，且其收尾第 0 层块必在 `rowBlocks (walkRow r 0 base.items [] 0)` 中。 -/
theorem level1_thirdPoint_maps_to_level0_cut {pol : CenterPolicy} {r : BlockRule.{u}}
    {dir : CoarseDirPolicy} (hd : DeterministicRule r) (hm : MinThree r) (base : AltSeq P)
    {origin cut1 : Nat} {d1 : Decomposition P}
    (hd1 : decompAtDepth1? pol r dir origin base = some d1)
    (hth : isThirdBuy d1 cut1 = true ∨ isThirdSell d1 cut1 = true) :
    1 ≤ cut1 ∧ cut1 ≤ (walkRow r 0 base.items [] 0).length ∧
      level1RawMap r base cut1 ∈ walkRow r 0 base.items [] 0 ∧
      (level1BlockPrevCut r base cut1, level1RawMap r base cut1) ∈
        rowBlocks (walkRow r 0 base.items [] 0) := by
  have hlen := decompAtDepth1?_steps_length hd hm base hd1
  have hbounds : 1 ≤ cut1 ∧ cut1 ≤ d1.steps.length := by
    have htp : ∃ side, thirdPoint d1 side cut1 = true := by
      rcases hth with hb | hs
      · unfold isThirdBuy at hb; simp only [Bool.and_eq_true] at hb; exact ⟨.up, hb.2⟩
      · unfold isThirdSell at hs; simp only [Bool.and_eq_true] at hs; exact ⟨.down, hs.2⟩
    obtain ⟨side, htp⟩ := htp
    unfold thirdPoint thirdGeometry at htp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htp
    have hge2 : ¬ (cut1 < 2) := by
      intro hlt; simp [hlt] at htp
    have hph := htp.1.2
    unfold phaseAt at hph
    have hle : ¬ (d1.steps.length < cut1) := by
      intro hgt; simp [hgt] at hph
    omega
  have hlo : 1 ≤ cut1 := hbounds.1
  have hhi : cut1 ≤ (walkRow r 0 base.items [] 0).length := by omega
  have hm := level1_cut_maps_to_level0_cut (r := r) base hlo hhi
  exact ⟨hlo, hhi, hm.1, hm.2⟩

/-! ## 二、强版区间套的可判定充分条件（普通脱核块 ⟹ 确认版震荡信号 + 延伸块 ⟹ 类三信号） -/

/-- 辅助引理：在 `decompAtDepth0? .maxExt R 0 zz.toAltSeq.items = some d0` 中，
若 `(prev, c) ∈ rowBlocks (walkRow R 0 zz.toAltSeq.items [] 0)` 且 `carryClass default xs [] prev c = some 0`，
则该块在 `.maxExt` 账本中登记唯一中枢 `z = [seed, c)`，且在 `c` 处脱核（`c < xs.length`），
并对任意满足 `seed + 3 ≤ cut ≤ c + 1` 的切点都有 `d0.recent 0 cut = some z`。 -/
theorem ordinary_block_center_and_recent (zz : Zigzag P)
    (d0 : Decomposition P)
    (hd0 : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items = some d0)
    {prev c : Nat}
    (hblk : (prev, c) ∈ rowBlocks (walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0))
    (hord : carryClass CarryNineParams.default zz.toAltSeq.items [] prev c = some 0) :
    ∃ seed z leave,
      firstSeedFrom zz.toAltSeq.items prev = some seed ∧
      seed + 3 ≤ c ∧ c < seed + 9 ∧
      Center.window? zz.toAltSeq.items seed c = some z ∧
      zz.toAltSeq.items[c]? = some leave ∧
      ¬ z.extendsWith leave ∧
      z ∈ d0.ledger.centers ∧
      d0.steps = zz.toAltSeq.items ∧
      d0.origin = 0 ∧
      (∀ cut, seed + 3 ≤ cut → cut ≤ c + 1 → d0.recent 0 cut = some z) := by
  set xs := zz.toAltSeq.items
  obtain ⟨seed, hseed, hcases⟩ := carryClass_default_eq_zero_cases hord
  -- 在 Zigzag 上排除九段普通封顶分支
  have hbrk : seed + 3 ≤ c ∧ c < seed + 9 ∧
      ∃ z leave, Center.window? xs seed c = some z ∧ xs[c]? = some leave ∧ ¬ z.extendsWith leave := by
    rcases hcases with ⟨hc9, hw9_is⟩ | hcb
    · exfalso
      obtain ⟨z9, hw9⟩ := Option.isSome_iff_exists.mp (by rwa [hc9] at hw9_is)
      have hna : nineAt xs seed = true := zigzag_nineAt_of_window_nine zz hw9
      have hne : nineEnd? CarryNineParams.default xs seed = some c := by
        simp [nineEnd?, hna, hc9]
      unfold carryClass at hord
      rw [carrySeed?_default, hseed] at hord
      simp only [Option.bind_eq_bind, Option.bind_some] at hord
      have hok : (decide (c > xs.length) || decide (c < seed + 3)) = false := by
        have := (window?_info hw9).2.2.2.1; simp; omega
      have hcap : (decide (seed + 9 ≤ c) && (Center.window? xs seed (seed + 9)).isSome) = true := by
        simp [hc9, hw9]
      simp [hok, hcap, hne] at hord
    · exact hcb
  obtain ⟨hge3, hlt9, z, leave, hwz, hlv, hnot_ext⟩ := hbrk
  have hinfo := window?_info hwz
  have hex_eq : extRun xs seed = c - seed := (extRun_eq_of_not_extendsWith (List.prefix_refl xs) hwz hlv hnot_ext).2
  -- 展开 `decompAtDepth0?` 以读取 `d0.ledger.centers`、`d0.steps`、`d0.origin`
  have hd0_orig := hd0
  unfold decompAtDepth0? at hd0
  dsimp only at hd0
  cases hcert : certifyStage .maxExt (carryNineRule CarryNineParams.default) 0 0 xs
      (0 :: walkRow (carryNineRule CarryNineParams.default) 0 xs [] 0) with
  | none => rw [hcert] at hd0; cases hd0
  | some L =>
    rw [hcert] at hd0
    simp only [Option.some.injEq] at hd0
    have hd0_steps : d0.steps = xs := by rw [← hd0]
    unfold certifyStage at hcert
    split at hcert
    · split at hcert
      · rename_i hValid
        split at hcert
        · rename_i hLegal
          simp only [Option.some.injEq] at hcert
          set marks := 0 :: walkRow (carryNineRule CarryNineParams.default) 0 xs [] 0
          -- `(prev, c) ∈ marks.zip marks.tail`，故 `greedyCenters .maxExt xs prev c` 的中枢在 `d0.ledger.centers` 中
          have hpair : (prev, c) ∈ marks.zip marks.tail := hblk
          have hfin_of_pair : ∀ (ps : List (Nat × Nat))
              (hps : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 ≤ xs.length)
              (p : Nat × Nat),
              p ∈ ps →
              ∃ x ∈ mkFinishedList .maxExt xs ps hps,
                x.centers = greedyCenters .maxExt xs p.1 p.2 := by
            intro ps
            induction ps with
            | nil => intro _ _ hp; cases hp
            | cons q rest ih =>
              intro hps p hp
              rcases q with ⟨qa, qb⟩
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp'
              · exact ⟨_, List.mem_cons_self, rfl⟩
              · obtain ⟨x, hx, hc⟩ := ih (fun r hr => hps r (List.mem_cons_of_mem _ hr)) p hp'
                exact ⟨x, List.mem_cons_of_mem _ hx, hc⟩
          -- 证 `z ∈ greedyCenters .maxExt xs prev c`
          have hfsi : firstSeedIn xs prev c = some seed := by
            have hp := firstSeedFrom_props hseed
            have hcs : CanSeedCenter xs seed = true := (canSeedCenter_iff_window3 xs seed).mpr hp.2.2.1
            cases h : firstSeedIn xs prev c with
            | none =>
              have hno := firstSeedIn_none_iff xs prev c h seed hp.1 hge3
              rw [hcs] at hno; cases hno
            | some s =>
              have hs := firstSeedIn_some_info h
              have h1 : seed ≤ s := by
                by_contra hlt
                have hnone := hp.2.2.2 s hs.1 (by omega)
                have hsome := (canSeedCenter_iff_window3 xs s).mp hs.2.2.1
                rw [hnone] at hsome; cases hsome
              have h2 : s ≤ seed := by
                by_contra hlt
                have hfalse := hs.2.2.2 seed hp.1 (by omega)
                rw [hcs] at hfalse; cases hfalse
              congr 1; omega
          have hcs_stop : centerStop .maxExt xs seed c = c := by
            unfold centerStop; dsimp only; omega
          have hz_in_gc : z ∈ greedyCenters .maxExt xs prev c := by
            have hlt_pc : prev < centerStop .maxExt xs seed c := by
              rw [hcs_stop]; have := (firstSeedFrom_props hseed).1; omega
            rw [greedyCenters]
            split
            · rename_i hnone; rw [hfsi] at hnone; cases hnone
            · rename_i s' hs'
              rw [hfsi] at hs'; injection hs' with hs_eq; subst hs_eq
              dsimp only
              split
              · rename_i hwn; rw [hcs_stop, hwz] at hwn; cases hwn
              · rename_i z0 hz0
                rw [hcs_stop, hwz] at hz0; injection hz0 with hz_eq; subst hz_eq
                simp only [hlt_pc, ↓reduceDIte]
                exact List.mem_cons_self
          have hd0_org : d0.origin = 0 := by rw [← hd0, ← hcert]
          have hz_mem : z ∈ d0.ledger.centers := by
            rw [← hd0, ← hcert]
            dsimp only
            apply List.mem_append_left
            obtain ⟨b, hb_mem, hb_c⟩ := hfin_of_pair _ _ (prev, c) hpair
            exact List.mem_flatMap.mpr ⟨b, hb_mem, by rw [hb_c]; exact hz_in_gc⟩
          refine ⟨seed, z, leave, hseed, hge3, hlt9, hwz, hlv, hnot_ext, hz_mem, hd0_steps, hd0_org, ?_⟩
          -- 证对任意 `seed + 3 ≤ cut ≤ c + 1`，`d0.recent 0 cut = some z`
          intro cut hcut_lo hcut_hi
          have hfilt_pair : (d0.ledger.centers.filter (fun w => decide (0 ≤ w.start ∧ w.start + 3 ≤ cut))).Pairwise
              (fun a b => a.stop ≤ b.start) := d0.ledger.chronological.filter _
          have hz_in_filt : z ∈ d0.ledger.centers.filter (fun w => decide (0 ≤ w.start ∧ w.start + 3 ≤ cut)) := by
            rw [List.mem_filter]
            exact ⟨hz_mem, by simp [hinfo.1, hcut_lo]⟩
          have hne_filt : d0.ledger.centers.filter (fun w => decide (0 ≤ w.start ∧ w.start + 3 ≤ cut)) ≠ [] :=
            List.ne_nil_of_mem hz_in_filt
          obtain ⟨wLast, hwLast⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hne_filt)
          have hrec_eq : d0.recent 0 cut = some wLast := hwLast
          rw [hrec_eq]
          congr 1
          -- 若 `wLast ≠ z`，由 `Pairwise` 必有 `z.stop ≤ wLast.start`；又 `z.stop = c`，
          -- 故 `c ≤ wLast.start`，从而 `wLast.start + 3 ≥ c + 3 > cut`，与 `wLast ∈ filt` 矛盾！
          obtain ⟨init, hinit⟩ := List.getLast?_eq_some_iff.mp hwLast
          have hwLast_mem : wLast ∈ d0.ledger.centers.filter (fun w => decide (0 ≤ w.start ∧ w.start + 3 ≤ cut)) :=
            List.mem_of_getLast? hwLast
          rw [List.mem_filter] at hwLast_mem
          have hwLast_st : wLast.start + 3 ≤ cut := by simpa using hwLast_mem.2
          rw [hinit] at hz_in_filt hfilt_pair
          rcases List.mem_append.mp hz_in_filt with hzin | hzlast
          · exfalso
            have hrel := (List.pairwise_append.mp hfilt_pair).2.2 z hzin wLast (List.mem_singleton_self wLast)
            omega
          · exact (List.mem_singleton.mp hzlast).symm
        · cases hcert
      · cases hcert
    · cases hcert

/-- **强版区间套充分条件 A（普通脱核块 ⟹ 精确在 `c` 处有确认版震荡买点或卖点）**：
对任意 `Zigzag P`、满足 `EndAtExtremes d0` 的深度 0 分解 `d0`（`R`、`.maxExt`、`origin = 0`）
以及规范行中任意一块 `(prev, c)`，只要可判定条件 `carryClass default xs [] prev c = some 0` 成立，
则 `c < xs.length`，且：
- 向下脱核时 `isConfirmedOscillationBuy d0 c = true`；
- 向上脱核时 `isConfirmedOscillationSell d0 c = true`；
从而 `hasLevel0TradingSignal d0 c = true` 恒成立。 -/
theorem ordinary_block_end_confirmedOsc (zz : Zigzag P)
    (d0 : Decomposition P)
    (hd0 : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items = some d0)
    (hend : EndAtExtremes d0)
    {prev c : Nat}
    (hblk : (prev, c) ∈ rowBlocks (walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0))
    (hord : carryClass CarryNineParams.default zz.toAltSeq.items [] prev c = some 0) :
    c < zz.toAltSeq.items.length ∧
      (isConfirmedOscillationBuy d0 c = true ∨ isConfirmedOscillationSell d0 c = true) ∧
      hasLevel0TradingSignal d0 c = true := by
  obtain ⟨seed, z, leave, _, hge3, _, hwz, hlv, hnot_ext, _, hsteps, horg, hrec⟩ :=
    ordinary_block_center_and_recent zz d0 hd0 hblk hord
  have hinfo := window?_info hwz
  have hclt : c < zz.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hclt_d : c < d0.steps.length := by rw [hsteps]; exact hclt
  have hcm1_lt : c - 1 < zz.toAltSeq.items.length := by omega
  have hcm1_lt_d : c - 1 < d0.steps.length := by rw [hsteps]; exact hcm1_lt
  have hrec_c : d0.recent d0.origin c = some z := by rw [horg]; exact hrec c hge3 (by omega)
  have hph_c : phaseAt d0 c = some .oscillation := by
    unfold phaseAt
    have h1 : ¬ (c < d0.origin || d0.steps.length < c) := by rw [horg]; simp; omega
    have h2 : c ≤ z.stop := by omega
    simp [h1, hrec_c, h2]
  set sPrev := zz.toAltSeq.items[c - 1]'hcm1_lt
  have hget_prev : d0.steps[c - 1]? = some sPrev := by
    rw [hsteps, List.getElem?_eq_getElem hcm1_lt]
  have hget_c : d0.steps[c]? = some leave := by rw [hsteps]; exact hlv
  have hpr : d0.prices? (c - 1) = some ((d0.ledger.price ⟨c - 1, hcm1_lt_d⟩).entry, sPrev.zigEnd) := by
    unfold Decomposition.prices?
    simp only [hcm1_lt_d, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, true_and]
    have h1 := hend (c - 1) hcm1_lt_d
    have h2 : d0.steps[c - 1]'hcm1_lt_d = sPrev := by
      have hg := List.getElem?_eq_getElem hcm1_lt_d
      rw [hget_prev] at hg
      exact Option.some.inj hg.symm
    rw [h1, h2]
  have hov_prev : z.extendsWith sPrev := by
    obtain ⟨s, hs, _, hov⟩ := window?_getElem?_overlaps hwz (t := c - 1) (by omega) (by omega)
    rw [List.getElem?_eq_getElem hcm1_lt] at hs
    injection hs with hs_eq
    subst hs_eq
    exact hov
  have hjp : JoinedAltPair sPrev leave := by
    have hj := zigzag_joinedAltPair zz (i := c - 1) (by omega)
    have hEqC : zz.toAltSeq.items[c - 1 + 1]'(by omega) = leave := by
      have hg := List.getElem?_eq_getElem (l := zz.toAltSeq.items) (i := c - 1 + 1) (by omega)
      have hopt : zz.toAltSeq.items[c - 1 + 1]? = some leave := by
        rwa [show c - 1 + 1 = c by omega]
      rw [hopt] at hg
      exact Option.some.inj hg.symm
    rwa [hEqC] at hj
  have hsig : isConfirmedOscillationBuy d0 c = true ∨ isConfirmedOscillationSell d0 c = true := by
    rcases (not_extendsWith_iff_leaves z leave).mp hnot_ext with hup | hdn
    · right
      have hev := leavesUp_thirdBuyEvent_of_joinedAlt hov_prev hup hjp
      have hnot_ahead : ahead .down sPrev.zigEnd (edge .up z.core) = false := by
        simp only [Seg.zigEnd, hev.1, ahead, edge, decide_eq_false_iff_not, not_lt]
        exact le_of_lt hev.2.2.1
      unfold isConfirmedOscillationSell isOscillationSell oscillationPoint
      simp only [hph_c, hrec_c, hget_prev, hpr, hget_c, hev.1, hov_prev, hev.2.1, hnot_ahead,
        show 0 < c by omega, and_self, decide_true, Bool.not_false, Bool.and_self,
        Option.any_some, beq_self_eq_true, Dir.flip]
    · left
      have hev := leavesDown_thirdSellEvent_of_joinedAlt hov_prev hdn hjp
      have hnot_ahead : ahead .up sPrev.zigEnd (edge .down z.core) = false := by
        simp only [Seg.zigEnd, hev.1, ahead, edge, decide_eq_false_iff_not, not_lt]
        exact le_of_lt hev.2.2.1
      unfold isConfirmedOscillationBuy isOscillationBuy oscillationPoint
      simp only [hph_c, hrec_c, hget_prev, hpr, hget_c, hev.1, hov_prev, hev.2.1, hnot_ahead,
        show 0 < c by omega, and_self, decide_true, Bool.not_false, Bool.and_self,
        Option.any_some, beq_self_eq_true, Dir.flip]
  refine ⟨hclt, hsig, ?_⟩
  unfold hasLevel0TradingSignal
  rcases hsig with hb | hs
  · simp [hb]
  · simp [hs]

/-- 辅助引理：列表元素落在 `hullInterval` 内。 -/
theorem mem_hullInterval_of_mem {a : Bar P} {l : List (Bar P)} {b : Bar P}
    (hb : b = a ∨ b ∈ l) :
    (hullInterval a l).lo ≤ b.lo ∧ b.hi ≤ (hullInterval a l).hi := by
  induction l generalizing a b with
  | nil =>
    rcases hb with rfl | hmem
    · exact ⟨le_rfl, le_rfl⟩
    · cases hmem
  | cons x xs ih =>
    let ax : Bar P := ⟨min a.lo x.lo, max a.hi x.hi,
      le_trans (min_le_left _ _) (le_trans a.ordered (le_max_left _ _))⟩
    have hax : hullInterval a (x :: xs) = hullInterval ax xs := rfl
    rw [hax]
    rcases hb with rfl | hmem
    · have h1 := ih (a := ax) (b := ax) (Or.inl rfl)
      exact ⟨le_trans h1.1 (min_le_left _ _), le_trans (le_max_left _ _) h1.2⟩
    · rcases List.mem_cons.mp hmem with rfl | htail
      · have h1 := ih (a := ax) (b := ax) (Or.inl rfl)
        exact ⟨le_trans h1.1 (min_le_right _ _), le_trans (le_max_right _ _) h1.2⟩
      · exact ih (a := ax) (b := b) (Or.inr htail)

/-- **强版区间套充分条件 B（长度 ≥ 4 的普通脱核块 ⟹ 在 `c + 1` 处必有类三买卖点）**：
在充分条件 A 之上，若 `firstSeedFrom xs prev = some seed` 且 `seed + 4 ≤ c`、
且满足 `StartAtExtremes d0`，则在紧随其后的切点 `c + 1` 处必触发类三买点（向上脱核）或类三卖点（向下脱核）。 -/
theorem ordinary_block_ge4_pseudoThird_next (zz : Zigzag P)
    (d0 : Decomposition P)
    (hd0 : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items = some d0)
    (hstart : StartAtExtremes d0)
    {prev c seed : Nat}
    (hblk : (prev, c) ∈ rowBlocks (walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0))
    (hord : carryClass CarryNineParams.default zz.toAltSeq.items [] prev c = some 0)
    (hseed : firstSeedFrom zz.toAltSeq.items prev = some seed)
    (hge4 : seed + 4 ≤ c) :
    isPseudoThirdBuy d0 (c + 1) = true ∨ isPseudoThirdSell d0 (c + 1) = true := by
  obtain ⟨seed', z, leave, hseed', _, _, hwz, hlv, hnot_ext, _, hsteps, horg, hrec⟩ :=
    ordinary_block_center_and_recent zz d0 hd0 hblk hord
  rw [hseed] at hseed'; injection hseed' with hseq; subst hseq
  have hinfo := window?_info hwz
  have hclt : c < zz.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hclt_d : c < d0.steps.length := by rw [hsteps]; exact hclt
  have hdepth0 : d0.depth = 0 := by
    unfold decompAtDepth0? at hd0; dsimp only at hd0
    cases hc : certifyStage .maxExt (carryNineRule CarryNineParams.default) 0 0 zz.toAltSeq.items
        (0 :: walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0) with
    | none => rw [hc] at hd0; cases hd0
    | some L => rw [hc] at hd0; simp only [Option.some.injEq] at hd0; subst hd0; rfl
  have hrec_c1 : d0.recent d0.origin (c + 1) = some z := by
    rw [horg]; exact hrec (c + 1) (by omega) (le_refl _)
  have hrec_cm1 : d0.recent d0.origin (c - 1) = some z := by
    rw [horg]; exact hrec (c - 1) (by omega) (by omega)
  have hph_c1 : phaseAt d0 (c + 1) = some .departure := by
    unfold phaseAt
    have h1 : ¬ (c + 1 < d0.origin || d0.steps.length < c + 1) := by rw [horg]; simp; omega
    have h2 : ¬ (c + 1 ≤ z.stop) := by omega
    have hget : d0.steps[c]? = some leave := by rw [hsteps]; exact hlv
    simp only [h1, ↓reduceIte, hrec_c1, h2, Nat.add_sub_cancel, hget]
    simp [hnot_ext]
  have hph_cm1 : phaseAt d0 (c - 1) = some .oscillation := by
    unfold phaseAt
    have h1 : ¬ (c - 1 < d0.origin || d0.steps.length < c - 1) := by rw [horg]; simp; omega
    have h2 : c - 1 ≤ z.stop := by omega
    simp [h1, hrec_cm1, h2]
  have hcm1_lt_d : c - 1 < d0.steps.length := by omega
  have hpr_cm1 : d0.prices? (c - 1) =
      some ((d0.steps[c - 1]'hcm1_lt_d).zigStart, (d0.ledger.price ⟨c - 1, hcm1_lt_d⟩).exit) := by
    unfold Decomposition.prices?
    simp only [hcm1_lt_d, ↓reduceDIte, hstart (c - 1) hcm1_lt_d]
  -- 证 `entry` 落入 `xs.extract seed (c - 1)` 的 `hullInterval`
  have hhull_ok : ∀ (a : Seg P) (prior : List (Seg P)),
      d0.steps.extract z.start (c - 1) = a :: prior →
      let hull := hullInterval a.range (prior.map Seg.range)
      hull.lo ≤ (d0.steps[c - 1]'hcm1_lt_d).zigStart ∧
        (d0.steps[c - 1]'hcm1_lt_d).zigStart ≤ hull.hi := by
    intro a prior hex
    have hcm2_lt : c - 2 < zz.toAltSeq.items.length := by omega
    have hjoin := (zigzag_joinedAltPair zz (i := c - 2) (by omega)).2
    have hst_eq : (d0.steps[c - 1]'hcm1_lt_d).zigStart = (zz.toAltSeq.items[c - 2]'hcm2_lt).zigEnd := by
      have hg : d0.steps[c - 1]'hcm1_lt_d = zz.toAltSeq.items[c - 1]'(by omega) := by
        have h1 := List.getElem?_eq_getElem hcm1_lt_d
        have h2 := List.getElem?_eq_getElem (l := zz.toAltSeq.items) (i := c - 1) (by omega)
        have h3 : d0.steps[c - 1]? = zz.toAltSeq.items[c - 1]? := by rw [hsteps]
        rw [h1, h2] at h3
        exact Option.some.inj h3
      have hidx_eq : zz.toAltSeq.items[c - 2 + 1]'(by omega) = zz.toAltSeq.items[c - 1]'(by omega) := by
        congr 1; omega
      rw [hg, ← hidx_eq, ← hjoin]
    have hmem_ex : zz.toAltSeq.items[c - 2]'hcm2_lt ∈ a :: prior := by
      rw [← hex, hsteps, hinfo.1, List.extract_eq_take_drop]
      have hidx_len : c - 2 - seed < ((zz.toAltSeq.items.drop seed).take (c - 1 - seed)).length := by
        simp only [List.length_take, List.length_drop]; omega
      have hget_ex : ((zz.toAltSeq.items.drop seed).take (c - 1 - seed))[c - 2 - seed]'hidx_len =
          zz.toAltSeq.items[c - 2]'hcm2_lt := by
        rw [List.getElem_take, List.getElem_drop]
        congr 1; omega
      rw [← hget_ex]
      exact List.getElem_mem hidx_len
    have hmem_bar : (zz.toAltSeq.items[c - 2]'hcm2_lt).range = a.range ∨
        (zz.toAltSeq.items[c - 2]'hcm2_lt).range ∈ prior.map Seg.range := by
      rcases List.mem_cons.mp hmem_ex with heq | htail
      · exact Or.inl (congrArg Seg.range heq)
      · exact Or.inr (List.mem_map.mpr ⟨_, htail, rfl⟩)
    have hbh := mem_hullInterval_of_mem hmem_bar
    have hze_in : (zz.toAltSeq.items[c - 2]'hcm2_lt).range.lo ≤ (zz.toAltSeq.items[c - 2]'hcm2_lt).zigEnd ∧
        (zz.toAltSeq.items[c - 2]'hcm2_lt).zigEnd ≤ (zz.toAltSeq.items[c - 2]'hcm2_lt).range.hi := by
      cases hd : (zz.toAltSeq.items[c - 2]'hcm2_lt).dir <;>
        simp [Seg.zigEnd, hd, (zz.toAltSeq.items[c - 2]'hcm2_lt).range.ordered]
    rw [hst_eq]
    exact ⟨le_trans hbh.1 hze_in.1, le_trans hze_in.2 hbh.2⟩
  have hpersist := zigzag_firstBlock_zMax_departure_persist (List.prefix_refl zz.toAltSeq.items)
    hseed hge4 hwz hlv hnot_ext
  have hne_stop : ((c - 1) == z.stop) = false := by simp; omega
  have hex_ne : d0.steps.extract z.start (c - 1) ≠ [] := by
    intro hemp
    have hlen_ex := congrArg List.length hemp
    rw [List.extract_eq_take_drop, hsteps, hinfo.1] at hlen_ex
    simp only [List.length_take, List.length_drop, List.length_nil] at hlen_ex
    omega
  cases hex_eq : d0.steps.extract z.start (c - 1) with
  | nil => exact absurd hex_eq hex_ne
  | cons a prior =>
    have hhl := hhull_ok a prior hex_eq
    have hhl_zz : (hullInterval a.range (prior.map Seg.range)).lo ≤
          (zz.toAltSeq.items[c - 1]'(by omega)).zigStart ∧
        (zz.toAltSeq.items[c - 1]'(by omega)).zigStart ≤
          (hullInterval a.range (prior.map Seg.range)).hi := by
      have hg : d0.steps[c - 1]'hcm1_lt_d = zz.toAltSeq.items[c - 1]'(by omega) := by
        have h1 := List.getElem?_eq_getElem hcm1_lt_d
        have h2 := List.getElem?_eq_getElem (l := zz.toAltSeq.items) (i := c - 1) (by omega)
        have h3 : d0.steps[c - 1]? = zz.toAltSeq.items[c - 1]? := by rw [hsteps]
        rw [h1, h2] at h3
        exact Option.some.inj h3
      simpa [hg] using hhl
    rcases (not_extendsWith_iff_leaves z leave).mp hnot_ext with hup | hdn
    · left
      have hdep := (hpersist.2.2.2.1 hup).1
      have hth := (departureIndex?_eq_some_iff z .up zz.toAltSeq.items (c - 1)).mp hdep
      unfold isPseudoThirdBuy thirdPoint thirdGeometry
      have hge2 : ¬ (c + 1 < 2) := by omega
      have hsub2 : c + 1 - 2 = c - 1 := by omega
      simp only [hdepth0, decide_true, hge2, ↓reduceIte, hsub2, hrec_c1, hpr_cm1,
        hsteps, hth, hne_stop, Bool.false_eq_true, hex_eq, hhl_zz.1, hhl_zz.2, and_self,
        hph_c1, hph_cm1, Bool.and_self]
    · right
      have hdep := (hpersist.2.2.2.2 hdn).1
      have hth := (departureIndex?_eq_some_iff z .down zz.toAltSeq.items (c - 1)).mp hdep
      unfold isPseudoThirdSell thirdPoint thirdGeometry
      have hge2 : ¬ (c + 1 < 2) := by omega
      have hsub2 : c + 1 - 2 = c - 1 := by omega
      simp only [hdepth0, decide_true, hge2, ↓reduceIte, hsub2, hrec_c1, hpr_cm1,
        hsteps, hth, hne_stop, Bool.false_eq_true, hex_eq, hhl_zz.1, hhl_zz.2, and_self,
        hph_c1, hph_cm1, Bool.and_self]

/-- **S2 综合推论（第 1 层块尾或第 1 层第三类买卖点 ⟹ 满足普通块条件时必有第 0 层信号）**：
在默认九段规则 `R`、`.maxExt` 口径与任意 `Zigzag P` 上，设 `cut1` 为任意第 1 层有效切点
（包含任意第 1 层块尾 `u ∈ walkRow R 1 stage1.items [] 0` 与任意第 1 层第三类买卖点
`isThirdBuy d1 cut1 ∨ isThirdSell d1 cut1`），记其对应底层坐标 `c := level1RawMap R zz.toAltSeq cut1`、
收尾块起点 `prev := level1BlockPrevCut R zz.toAltSeq cut1`：
1. 恒有 `c ∈ walkRow R 0 zz.toAltSeq.items [] 0`（第 0 层切点）；
2. 若可判定条件 `carryClass default zz.toAltSeq.items [] prev c = some 0` 成立且 `EndAtExtremes d0`，
   则在 `c` 处必触发确认版震荡买点或卖点（`hasLevel0TradingSignal d0 c = true`）；
3. 若进一步 `firstSeedFrom zz.toAltSeq.items prev = some seed ∧ seed + 4 ≤ c` 且 `StartAtExtremes d0`，
   则在 `c + 1` 处必触发类三买点或类三卖点。 -/
theorem nested_level1_event_ordinary_has_level0_signal (zz : Zigzag P)
    (d0 : Decomposition P)
    (hd0 : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items = some d0)
    (hend : EndAtExtremes d0) (hstart : StartAtExtremes d0)
    {cut1 : Nat}
    (hlo : 1 ≤ cut1)
    (hhi : cut1 ≤ (walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0).length)
    (hord : carryClass CarryNineParams.default zz.toAltSeq.items []
      (level1BlockPrevCut (carryNineRule CarryNineParams.default) zz.toAltSeq cut1)
      (level1RawMap (carryNineRule CarryNineParams.default) zz.toAltSeq cut1) = some 0) :
    level1RawMap (carryNineRule CarryNineParams.default) zz.toAltSeq cut1 ∈
        walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0 ∧
      (isConfirmedOscillationBuy d0 (level1RawMap (carryNineRule CarryNineParams.default) zz.toAltSeq cut1) = true ∨
       isConfirmedOscillationSell d0 (level1RawMap (carryNineRule CarryNineParams.default) zz.toAltSeq cut1) = true) ∧
      (∀ seed, firstSeedFrom zz.toAltSeq.items
          (level1BlockPrevCut (carryNineRule CarryNineParams.default) zz.toAltSeq cut1) = some seed →
        seed + 4 ≤ level1RawMap (carryNineRule CarryNineParams.default) zz.toAltSeq cut1 →
        isPseudoThirdBuy d0 (level1RawMap (carryNineRule CarryNineParams.default) zz.toAltSeq cut1 + 1) = true ∨
        isPseudoThirdSell d0 (level1RawMap (carryNineRule CarryNineParams.default) zz.toAltSeq cut1 + 1) = true) := by
  obtain ⟨hmem, hblk⟩ := level1_cut_maps_to_level0_cut (r := carryNineRule CarryNineParams.default)
    zz.toAltSeq hlo hhi
  have hosc := (ordinary_block_end_confirmedOsc zz d0 hd0 hend hblk hord).2.1
  refine ⟨hmem, hosc, fun seed hseed hge4 =>
    ordinary_block_ge4_pseudoThird_next zz d0 hd0 hstart hblk hord hseed hge4⟩

end

end ChanLab.Signal
