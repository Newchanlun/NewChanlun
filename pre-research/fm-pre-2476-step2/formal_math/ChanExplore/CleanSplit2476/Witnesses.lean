import ChanExplore.CleanSplit2476.Relations

/-!
# 票 #2476 第二步：C 项与 E 项全部内核见证及补充下界定理

本文件以纯 Lean 内核归约与完整类型构造（零 `sorry`、零 `native_decide`、零新增公理）固定：
1. **C1 补充下界与最短第 0 层分歧见证**：
   - `cleanSplit_eq_carry_of_len_le_8`：长度 `≤ 8` 的任意 `AltSeq P` 上，`cleanSplitRule` 与现行整塔逐层相等；
   - `wC1ShortestL0Diff9`（9 段）：最短第 0 层分歧见证（`carry = [[0,9]]`，`clean = [[0,3,6,9]]`）。
2. **C2 某一组不成核时三派分歧见证**：
   - `wC2NonClean9`（底层 9 段 `Zigzag Nat`，末组不成核）：
     `carry = [[0,9]]`、`clean = [[0,9]]`、`regroup = []`、`drop = [[0,3,6]]`；
   - `wC2NonClean11`（底层 11 段 `Zigzag Nat`，延长至 11 段）：
     `carry = [[0,9]]`、`clean = [[0,9]]`、`regroup = [[0,3,6,11]]`、`drop = [[0,3,6]]`；
   - `wC2NonClean13DropSkip`（底层 13 段 `Zigzag Nat`，三者两两全异）：
     `carry = [[0,9,12]]`、`clean = [[0,9,12]]`、`regroup = [[0,3,6,11]]`、`drop = [[0,3,6,12]]`；
   - `wC2UpperMidFail9`（非共端 9 段一般段列，中组不成核而末组成核）：
     单层 `carry = [0,9]`、`clean = [0,9]`、`regroup = [0]`、`drop = [0,3,9]`；
   - `wC2UpperMidLastFail9`（非共端 9 段一般段列，中末两组均不成核）：
     单层 `carry = [0,9]`、`clean = [0,9]`、`regroup = [0]`、`drop = [0,3]`。
3. **C3 非共端上层边界反例（对比底层 `Zigzag` 自动性定理）**：
   - `wC3UpperWindow9NotNineAt`（非共端 9 段一般段列）：九段同核延伸成立且三组各自成核，
     但三组凸包无公共交（`nineAt = false`），证明 `zigzag_window9_imp_nineAt` 不能推广至非共端上层。
   - 配合 `wC2UpperMidFail9`，亦证明 `zigzag_window9_imp_mid_seed` 不能推广至非共端上层。
4. **C4 高层分歧最短见证与一般包含性否定反例（全部构造真实 `Zigzag Nat` 与 `LocalCanonicalDecomp`）**：
   - `wC4ShortestL1Diff13`（13 段）：结合 `zigzag_len_le_12_no_l1_cuts` 钉死 13 段为第 1 层分歧全价域精确最短长度；
     `carry = [[0,9,12]]`（深度 1），`clean = [[0,3,6,9,12],[0,9]]`（深度 2）；
   - `wC4CarryDeeper23`（23 段）：`carry` 深度 2 `[[0,9,12,15,18,22],[0,18]]`、`clean` 深度 1 `[[0,3,6,9,12,15,18,22]]`，
     否定塔深单调性；
   - `wC4IncompL1_25`（25 段）：`carry` L1 为 `[0,19]`、`clean` L1 为 `[0,9]`，两者 L1 切点集互不包含；
   - `wC4UpperOnlyCleanSplit41`（41 段）：第 0 层完全相同，仅在第 1 层触发洁净三分
     （`carry` L1 为 `[0,39]`、`clean` L1 为 `[0,10,25,39]`）。
5. **E 项超过九段（12 段、15 段、18 段）行为内核固定**：
   - `wEOverNine12`、`wEOverNine15`、`wEOverNine18`：证明围绕同一旧核持续震荡 12 段、15 段时，
     `cleanSplitRule` 按 `RestartPolicy.afterNine` 从第 9 段后重新起算，不会把第 10 至 12 段或第 13 至 15 段自动按旧核每 3 段继续切块，
     直到满新核第 9 段（总第 18 段）或脱核/途径二才继续结算。
-/

namespace ChanExplore.CleanSplit2476

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

section Helpers

/-- 辅助：长度 `≤ 8` 的任意 `AltSeq P` 上，`cleanSplitRule` 与现行默认档规范塔逐层完全相同。 -/
theorem cleanSplit_eq_carry_of_len_le_8 {P : Type u} [LinearOrder P]
    (dir : CoarseDirPolicy) (base : AltSeq P)
    (hlen : base.items.length ≤ 8)
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base) :
    tClean.val.cuts = tCarry.val.cuts := by
  have hreal := tCarry.val.realized
  obtain ⟨⟨levels, top⟩, hstages⟩ := Option.isSome_iff_exists.mp hreal
  have hst_len : ∀ (k : Nat) (s : Stage P) (rows : List (List Nat))
      (lv : List (Stage P × List Nat)) (tp : Stage P),
      realize dir s rows = some (lv, tp) →
      Run (carryNineRule CarryNineParams.default) dir k s rows →
      s.items.length ≤ 8 →
      ∀ entry ∈ lv, entry.1.items.length ≤ 8 := by
    intro k s rows lv tp hr hrun hsle
    induction hrun generalizing lv with
    | top _ =>
      simp [realize] at hr
      obtain ⟨rfl, rfl⟩ := hr
      intro _ hmem; cases hmem
    | @next k s row tail lc up hasc hdet htail ih =>
      cases hrt : realize dir up tail with
      | none => simp [realize, hasc, hrt] at hr
      | some pair =>
        obtain ⟨lv', tp'⟩ := pair
        simp [realize, hasc, hrt] at hr
        obtain ⟨rfl, rfl⟩ := hr
        obtain ⟨t0, hlc0, w0⟩ := blocks_walk _ k s.items hdet
        have hsize := walk_size _ k s.items w0
          (fun p i j sc h => carry_minThree k s.items p i j sc h) (Nat.zero_le _)
        have hgeom := walk_geometry _ k s.items dir w0 (Nat.zero_le _)
        obtain ⟨_, _, bs, hbs, hblen⟩ := hgeom
        have hup_len : up.items.length = t0.length := by
          unfold Stage.ascend at hasc
          split at hasc
          · contradiction
          · have hidx_eq : row.map (fun j => s.raw.idxOf j) = lc := by
              cases hm : ((row.map (fun j => s.raw.idxOf j)).zip
                (row.map (fun j => s.raw.idxOf j)).tail).mapM
                (fun p => BlockRule.coarsen s.items p.1 p.2 dir) with
              | none => simp [hm] at hasc
              | some bs' => simp [hm] at hasc; exact hasc.1
            rw [hidx_eq, hlc0] at hasc
            dsimp only [List.tail_cons] at hasc
            rw [hbs] at hasc
            simp only [bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hasc
            rw [← hasc.2]; exact hblen
        have huple : up.items.length ≤ 8 := by omega
        intro entry hentry
        rcases List.mem_cons.mp hentry with rfl | hmem'
        · exact hsle
        · exact ih lv' hrt huple entry hmem'
  have hle_all := hst_len 0 (Stage.bottom base) tCarry.val.cuts levels top hstages
    (run_of_localCanonical tCarry.val tCarry.property.2) hlen
  refine cleanSplit_eq_carry_tower_of_noCleanNine dir base tCarry tClean hstages ?_
  intro entry hentry seed
  have hle8 := hle_all entry hentry
  apply Bool.eq_false_iff.mpr
  intro hcl
  obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp (cleanNineAt_imp_window9 hcl)
  have := (window?_le_len hz9).2
  omega

/-- 从严格交替价格列表在内核中直接构造真正的 `Zigzag Nat`。 -/
def mkZigzag (ps : List Nat)
    (halt : decide ((segsOfPrices ps).IsChain (fun a b => a.dir ≠ b.dir)) = true)
    (hjoin : ((segsOfPrices ps).zip (segsOfPrices ps).tail).all
      (fun p => decide (p.1.zigEnd = p.2.zigStart)) = true) : Zigzag Nat :=
  ⟨⟨segsOfPrices ps, of_decide_eq_true halt⟩, fun p hp =>
    of_decide_eq_true (List.all_eq_true.mp hjoin p hp)⟩

/-- 将已由内核判定验证通过的切点表包装成真正的 `LocalCanonicalDecomp`。 -/
def mkLocalCanonicalOfCuts (r : BlockRule.{0}) (dir : CoarseDirPolicy) (base : AltSeq Nat)
    (rows : List (List Nat))
    (hrows : rows.all (fun row => decide (2 ≤ row.length) &&
      decide (row.IsChain (· < ·)) &&
      row.all (fun x => decide (x ≤ base.items.length)) &&
      decide (row.head? = some 0)) = true)
    (hnest : (rows.zip rows.tail).all (fun p => p.2.all (fun j => p.1.contains j)) = true)
    (hreal : (realize dir (Stage.bottom base) rows).isSome = true)
    (hval : ValidDecomp (mkTowerOfCuts r dir base rows hrows hnest hreal) = true)
    (hcan : IsLocalCanonical (mkTowerOfCuts r dir base rows hrows hnest hreal) = true) :
    LocalCanonicalDecomp r dir base :=
  ⟨mkTowerOfCuts r dir base rows hrows hnest hreal, hval, hcan⟩

theorem mkLocalCanonicalOfCuts_cuts (r : BlockRule.{0}) (dir : CoarseDirPolicy) (base : AltSeq Nat)
    (rows : List (List Nat)) (hrows hnest hreal hval hcan) :
    (mkLocalCanonicalOfCuts r dir base rows hrows hnest hreal hval hcan).val.cuts = rows := by
  simp [mkLocalCanonicalOfCuts, mkTowerOfCuts, LevelTower.cuts]

/-- 借助现行规则唯一性，从单次内核构造直接锁定所有规范分解的切点表。 -/
theorem carry_unique_cuts_of_witness (dir : CoarseDirPolicy) (base : AltSeq Nat)
    (rows : List (List Nat))
    (hrows : rows.all (fun row => decide (2 ≤ row.length) &&
      decide (row.IsChain (· < ·)) &&
      row.all (fun x => decide (x ≤ base.items.length)) &&
      decide (row.head? = some 0)) = true)
    (hnest : (rows.zip rows.tail).all (fun p => p.2.all (fun j => p.1.contains j)) = true)
    (hreal : (realize dir (Stage.bottom base) rows).isSome = true)
    (hval : ValidDecomp (mkTowerOfCuts (carryNineRule CarryNineParams.default) dir base rows hrows hnest hreal) = true)
    (hcan : IsLocalCanonical (mkTowerOfCuts (carryNineRule CarryNineParams.default) dir base rows hrows hnest hreal) = true)
    (t : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base) :
    t.val.cuts = rows := by
  let w := mkLocalCanonicalOfCuts (carryNineRule CarryNineParams.default) dir base rows hrows hnest hreal hval hcan
  obtain ⟨a, ha⟩ := localCanonical_exists_unique carry_det (carry_minThree (A := Nat)) (dir := dir) (base := base)
  exact (ha t).symm.trans ((ha w).trans (mkLocalCanonicalOfCuts_cuts ..))

/-- 借助 `cleanSplitRule` 唯一性，从单次内核构造直接锁定所有规范分解的切点表。 -/
theorem cleanSplit_unique_cuts_of_witness (dir : CoarseDirPolicy) (base : AltSeq Nat)
    (rows : List (List Nat))
    (hrows : rows.all (fun row => decide (2 ≤ row.length) &&
      decide (row.IsChain (· < ·)) &&
      row.all (fun x => decide (x ≤ base.items.length)) &&
      decide (row.head? = some 0)) = true)
    (hnest : (rows.zip rows.tail).all (fun p => p.2.all (fun j => p.1.contains j)) = true)
    (hreal : (realize dir (Stage.bottom base) rows).isSome = true)
    (hval : ValidDecomp (mkTowerOfCuts cleanSplitRule dir base rows hrows hnest hreal) = true)
    (hcan : IsLocalCanonical (mkTowerOfCuts cleanSplitRule dir base rows hrows hnest hreal) = true)
    (t : LocalCanonicalDecomp cleanSplitRule dir base) :
    t.val.cuts = rows := by
  let w := mkLocalCanonicalOfCuts cleanSplitRule dir base rows hrows hnest hreal hval hcan
  obtain ⟨a, ha⟩ := cleanSplit_localCanonical_unique dir base
  exact (ha t).symm.trans ((ha w).trans (mkLocalCanonicalOfCuts_cuts ..))

end Helpers

/-! ## C1 最短第 0 层分歧见证（9 段） -/

section WitnessC1

def wC1Prices9 : List Nat := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1]

def wC1Zigzag9 : Zigzag Nat := mkZigzag wC1Prices9 rfl rfl

theorem wC1ShortestL0Diff9_spec
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wC1Zigzag9.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wC1Zigzag9.val) :
    wC1Zigzag9.val.items.length = 9 ∧
    cleanNineAt wC1Zigzag9.val.items 0 = true ∧
    tCarry.val.cuts = [[0, 9]] ∧
    tClean.val.cuts = [[0, 3, 6, 9]] ∧
    evalTowerCuts regroupRule .firstSegment wC1Zigzag9.val = [[0, 3, 6, 9]] ∧
    evalTowerCuts dropRule .firstSegment wC1Zigzag9.val = [[0, 3, 6, 9]] :=
  ⟨rfl, rfl,
   carry_unique_cuts_of_witness .firstSegment wC1Zigzag9.val [[0, 9]] rfl rfl rfl rfl rfl tCarry,
   cleanSplit_unique_cuts_of_witness .firstSegment wC1Zigzag9.val [[0, 3, 6, 9]] rfl rfl rfl rfl rfl tClean,
   rfl, rfl⟩

end WitnessC1

/-! ## C2 某一组不成核时的分歧见证（底层 9 段 / 11 段 / 13 段，及非共端上层 9 段） -/

section WitnessC2

/-- 底层 9 段 `Zigzag Nat`：九段同核延伸、`nineAt = true`，首中两组成核、末组 `[6,9)` 不成核。 -/
def wC2NonClean9Prices : List Nat := [0, 2, 0, 2, 0, 3, 2, 3, 0, 1]

def wC2NonClean9 : Zigzag Nat := mkZigzag wC2NonClean9Prices rfl rfl

theorem wC2NonClean9_spec
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wC2NonClean9.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wC2NonClean9.val) :
    wC2NonClean9.val.items.length = 9 ∧
    nineAt wC2NonClean9.val.items 0 = true ∧
    Center.CanSeedCenter wC2NonClean9.val.items 0 = true ∧
    Center.CanSeedCenter wC2NonClean9.val.items 3 = true ∧
    Center.CanSeedCenter wC2NonClean9.val.items 6 = false ∧
    cleanNineAt wC2NonClean9.val.items 0 = false ∧
    tCarry.val.cuts = [[0, 9]] ∧
    tClean.val.cuts = [[0, 9]] ∧
    (∃ tR : LocalCanonicalDecomp regroupRule .firstSegment wC2NonClean9.val, tR.val.cuts = []) ∧
    (∃ tD : LocalCanonicalDecomp dropRule .firstSegment wC2NonClean9.val, tD.val.cuts = [[0, 3, 6]]) ∧
    evalTowerCuts regroupRule .firstSegment wC2NonClean9.val = [] ∧
    evalTowerCuts dropRule .firstSegment wC2NonClean9.val = [[0, 3, 6]] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl,
   carry_unique_cuts_of_witness .firstSegment wC2NonClean9.val [[0, 9]] rfl rfl rfl rfl rfl tCarry,
   cleanSplit_unique_cuts_of_witness .firstSegment wC2NonClean9.val [[0, 9]] rfl rfl rfl rfl rfl tClean,
   ⟨mkLocalCanonicalOfCuts regroupRule .firstSegment wC2NonClean9.val [] rfl rfl rfl rfl rfl,
    mkLocalCanonicalOfCuts_cuts ..⟩,
   ⟨mkLocalCanonicalOfCuts dropRule .firstSegment wC2NonClean9.val [[0, 3, 6]] rfl rfl rfl rfl rfl,
    mkLocalCanonicalOfCuts_cuts ..⟩,
   rfl, rfl⟩

/-- 将 `wC2NonClean9` 延续至 11 段：`regroupRule` 等到第 11 段按 3+3+5 三分，`cleanSplitRule` 保持 9 段一块。 -/
def wC2NonClean11Prices : List Nat := [0, 2, 0, 2, 0, 3, 2, 3, 0, 1, 0, 1]

def wC2NonClean11 : Zigzag Nat := mkZigzag wC2NonClean11Prices rfl rfl

theorem wC2NonClean11_spec
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wC2NonClean11.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wC2NonClean11.val) :
    wC2NonClean11.val.items.length = 11 ∧
    nineAt wC2NonClean11.val.items 0 = true ∧
    cleanNineAt wC2NonClean11.val.items 0 = false ∧
    tCarry.val.cuts = [[0, 9]] ∧
    tClean.val.cuts = [[0, 9]] ∧
    (∃ tR : LocalCanonicalDecomp regroupRule .firstSegment wC2NonClean11.val, tR.val.cuts = [[0, 3, 6, 11]]) ∧
    (∃ tD : LocalCanonicalDecomp dropRule .firstSegment wC2NonClean11.val, tD.val.cuts = [[0, 3, 6]]) ∧
    evalTowerCuts regroupRule .firstSegment wC2NonClean11.val = [[0, 3, 6, 11]] ∧
    evalTowerCuts dropRule .firstSegment wC2NonClean11.val = [[0, 3, 6]] :=
  ⟨rfl, rfl, rfl,
   carry_unique_cuts_of_witness .firstSegment wC2NonClean11.val [[0, 9]] rfl rfl rfl rfl rfl tCarry,
   cleanSplit_unique_cuts_of_witness .firstSegment wC2NonClean11.val [[0, 9]] rfl rfl rfl rfl rfl tClean,
   ⟨mkLocalCanonicalOfCuts regroupRule .firstSegment wC2NonClean11.val [[0, 3, 6, 11]] rfl rfl rfl rfl rfl,
    mkLocalCanonicalOfCuts_cuts ..⟩,
   ⟨mkLocalCanonicalOfCuts dropRule .firstSegment wC2NonClean11.val [[0, 3, 6]] rfl rfl rfl rfl rfl,
    mkLocalCanonicalOfCuts_cuts ..⟩,
   rfl, rfl⟩

/-- 底层 13 段 `Zigzag Nat`：`cleanSplit`、`regroup`、`drop` 给出互不相同的三条第 0 层切点行，
    展示 `dropRule` 丢弃 `[6,9)` 后从 `minStart = 9` 续接出偶数长块 `[6,12)`。 -/
def wC2NonClean13Prices : List Nat := [0, 5, 3, 5, 3, 5, 4, 5, 2, 3, 2, 3, 0, 1]

def wC2NonClean13 : Zigzag Nat := mkZigzag wC2NonClean13Prices rfl rfl

theorem wC2NonClean13DropSkip_spec
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wC2NonClean13.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wC2NonClean13.val) :
    wC2NonClean13.val.items.length = 13 ∧
    nineAt wC2NonClean13.val.items 0 = true ∧
    Center.CanSeedCenter wC2NonClean13.val.items 0 = true ∧
    Center.CanSeedCenter wC2NonClean13.val.items 3 = true ∧
    Center.CanSeedCenter wC2NonClean13.val.items 6 = false ∧
    tCarry.val.cuts = [[0, 9, 12]] ∧
    tClean.val.cuts = [[0, 9, 12]] ∧
    (∃ tR : LocalCanonicalDecomp regroupRule .firstSegment wC2NonClean13.val, tR.val.cuts = [[0, 3, 6, 11]]) ∧
    (∃ tD : LocalCanonicalDecomp dropRule .firstSegment wC2NonClean13.val, tD.val.cuts = [[0, 3, 6, 12]]) ∧
    evalTowerCuts regroupRule .firstSegment wC2NonClean13.val = [[0, 3, 6, 11]] ∧
    evalTowerCuts dropRule .firstSegment wC2NonClean13.val = [[0, 3, 6, 12]] :=
  ⟨rfl, rfl, rfl, rfl, rfl,
   carry_unique_cuts_of_witness .firstSegment wC2NonClean13.val [[0, 9, 12]] rfl rfl rfl rfl rfl tCarry,
   cleanSplit_unique_cuts_of_witness .firstSegment wC2NonClean13.val [[0, 9, 12]] rfl rfl rfl rfl rfl tClean,
   ⟨mkLocalCanonicalOfCuts regroupRule .firstSegment wC2NonClean13.val [[0, 3, 6, 11]] rfl rfl rfl rfl rfl,
    mkLocalCanonicalOfCuts_cuts ..⟩,
   ⟨mkLocalCanonicalOfCuts dropRule .firstSegment wC2NonClean13.val [[0, 3, 6, 12]] rfl rfl rfl rfl rfl,
    mkLocalCanonicalOfCuts_cuts ..⟩,
   rfl, rfl⟩

/-- 非共端 9 段一般段列（模拟上层）：中组 `[3,6)` 不成核、首末两组成核，且 `nineAt = true`。
    同时说明 `zigzag_window9_imp_mid_seed` 不能推广到非共端上层。 -/
def wC2UpperMidFail9 : List (Seg Nat) :=
  segsOfSpecs [
    (true, 0, 10), (false, 0, 10), (true, 0, 10),
    (false, 0, 1), (true, 2, 3), (false, 4, 5),
    (true, 4, 6), (false, 4, 6), (true, 4, 6)
  ]

theorem wC2UpperMidFail9_spec :
    wC2UpperMidFail9.length = 9 ∧
    (Center.window? wC2UpperMidFail9 0 9).isSome = true ∧
    nineAt wC2UpperMidFail9 0 = true ∧
    Center.CanSeedCenter wC2UpperMidFail9 0 = true ∧
    Center.CanSeedCenter wC2UpperMidFail9 3 = false ∧
    Center.CanSeedCenter wC2UpperMidFail9 6 = true ∧
    cleanNineAt wC2UpperMidFail9 0 = false ∧
    evalLocalRow (carryNineRule CarryNineParams.default) 1 wC2UpperMidFail9 = [0, 9] ∧
    evalLocalRow cleanSplitRule 1 wC2UpperMidFail9 = [0, 9] ∧
    evalLocalRow regroupRule 1 wC2UpperMidFail9 = [0] ∧
    evalLocalRow dropRule 1 wC2UpperMidFail9 = [0, 3, 9] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 非共端 9 段一般段列（模拟上层）：中组 `[3,6)` 与末组 `[6,9)` 均不成核，且 `nineAt = true`。 -/
def wC2UpperMidLastFail9 : List (Seg Nat) :=
  segsOfSpecs [
    (true, 0, 10), (false, 0, 10), (true, 0, 10),
    (false, 0, 1), (true, 2, 3), (false, 4, 5),
    (true, 4, 5), (false, 6, 7), (true, 8, 9)
  ]

theorem wC2UpperMidLastFail9_spec :
    wC2UpperMidLastFail9.length = 9 ∧
    (Center.window? wC2UpperMidLastFail9 0 9).isSome = true ∧
    nineAt wC2UpperMidLastFail9 0 = true ∧
    Center.CanSeedCenter wC2UpperMidLastFail9 0 = true ∧
    Center.CanSeedCenter wC2UpperMidLastFail9 3 = false ∧
    Center.CanSeedCenter wC2UpperMidLastFail9 6 = false ∧
    cleanNineAt wC2UpperMidLastFail9 0 = false ∧
    evalLocalRow (carryNineRule CarryNineParams.default) 1 wC2UpperMidLastFail9 = [0, 9] ∧
    evalLocalRow cleanSplitRule 1 wC2UpperMidLastFail9 = [0, 9] ∧
    evalLocalRow regroupRule 1 wC2UpperMidLastFail9 = [0] ∧
    evalLocalRow dropRule 1 wC2UpperMidLastFail9 = [0, 3] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end WitnessC2

/-! ## C3 非共端上层反例：九段同核且三组成核，但三凸包无公共交（`nineAt = false`） -/

section WitnessC3

def wC3UpperWindow9NotNineAt : List (Seg Nat) :=
  segsOfSpecs [
    (true, 0, 10), (false, 0, 10), (true, 0, 10),
    (false, 0, 1), (true, 0, 1), (false, 0, 1),
    (true, 9, 10), (false, 9, 10), (true, 9, 10)
  ]

theorem wC3UpperWindow9NotNineAt_spec :
    wC3UpperWindow9NotNineAt.length = 9 ∧
    (Center.window? wC3UpperWindow9NotNineAt 0 9).isSome = true ∧
    Center.CanSeedCenter wC3UpperWindow9NotNineAt 0 = true ∧
    Center.CanSeedCenter wC3UpperWindow9NotNineAt 3 = true ∧
    Center.CanSeedCenter wC3UpperWindow9NotNineAt 6 = true ∧
    nineAt wC3UpperWindow9NotNineAt 0 = false ∧
    cleanNineAt wC3UpperWindow9NotNineAt 0 = false ∧
    cleanSplitRule.rank 1 wC3UpperWindow9NotNineAt [] 0 9 = some 0 ∧
    cleanSplitRule.confirmed 1 wC3UpperWindow9NotNineAt [] 0 9 = true ∧
    evalLocalRow (carryNineRule CarryNineParams.default) 1 wC3UpperWindow9NotNineAt = [0, 9] ∧
    evalLocalRow cleanSplitRule 1 wC3UpperWindow9NotNineAt = [0, 9] ∧
    evalLocalRow regroupRule 1 wC3UpperWindow9NotNineAt = [0] ∧
    evalLocalRow dropRule 1 wC3UpperWindow9NotNineAt = [0, 3, 6, 9] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end WitnessC3

/-! ## C4 第 1 层及更高层：最短 13 段分歧与全部一般包含性否定反例 -/

section WitnessC4

/-- C4 最短第 1 层分歧见证（13 段，价域 0 至 5）：
    `carry` 无第 1 层（深度 1），`cleanSplit` 出现第 1 层 `[0, 9]`（深度 2）。
    配合 `zigzag_len_le_12_no_l1_cuts`，13 段为全价域精确最短长度。 -/
def wC4ShortestL1Diff13Prices : List Nat := [0, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 5, 2, 3]

def wC4ShortestL1Diff13 : Zigzag Nat := mkZigzag wC4ShortestL1Diff13Prices rfl rfl

theorem wC4ShortestL1Diff13_spec
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wC4ShortestL1Diff13.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wC4ShortestL1Diff13.val) :
    wC4ShortestL1Diff13.val.items.length = 13 ∧
    tCarry.val.cuts = [[0, 9, 12]] ∧
    tClean.val.cuts = [[0, 3, 6, 9, 12], [0, 9]] ∧
    tCarry.val.cuts.length = 1 ∧
    tClean.val.cuts.length = 2 ∧
    tCarry.val.cuts[1]? = none ∧
    tClean.val.cuts[1]? = some [0, 9] := by
  have hc := carry_unique_cuts_of_witness .firstSegment wC4ShortestL1Diff13.val [[0, 9, 12]] rfl rfl rfl rfl rfl tCarry
  have hs := cleanSplit_unique_cuts_of_witness .firstSegment wC4ShortestL1Diff13.val [[0, 3, 6, 9, 12], [0, 9]] rfl rfl rfl rfl rfl tClean
  exact ⟨rfl, hc, hs, by simp [hc], by simp [hs], by simp [hc], by simp [hs]⟩

/-- C4 塔深非单调反例（23 段）：主干现行深度 2，而 `cleanSplitRule` 反为深度 1。 -/
def wC4CarryDeeper23Prices : List Nat :=
  [4, 13, 7, 14, 8, 9, 3, 11, 8, 12, 10, 15, 7, 9, 0, 15, 12, 14, 2, 6, 3, 5, 0, 2]

def wC4CarryDeeper23 : Zigzag Nat := mkZigzag wC4CarryDeeper23Prices rfl rfl

theorem wC4CarryDeeper23_spec
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wC4CarryDeeper23.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wC4CarryDeeper23.val) :
    wC4CarryDeeper23.val.items.length = 23 ∧
    tCarry.val.cuts = [[0, 9, 12, 15, 18, 22], [0, 18]] ∧
    tClean.val.cuts = [[0, 3, 6, 9, 12, 15, 18, 22]] ∧
    tCarry.val.cuts.length = 2 ∧
    tClean.val.cuts.length = 1 ∧
    tCarry.val.cuts[1]? = some [0, 18] ∧
    tClean.val.cuts[1]? = none := by
  have hc := carry_unique_cuts_of_witness .firstSegment wC4CarryDeeper23.val
    [[0, 9, 12, 15, 18, 22], [0, 18]] rfl rfl rfl rfl rfl tCarry
  have hs := cleanSplit_unique_cuts_of_witness .firstSegment wC4CarryDeeper23.val
    [[0, 3, 6, 9, 12, 15, 18, 22]] rfl rfl rfl rfl rfl tClean
  exact ⟨rfl, hc, hs, by simp [hc], by simp [hs], by simp [hc], by simp [hs]⟩

/-- C4 第 1 层切点集互不包含反例（25 段）：两者均深度 2，但 `carry` L1 为 `[0, 19]`，`clean` L1 为 `[0, 9]`。 -/
def wC4IncompL1_25Prices : List Nat :=
  [8, 6, 8, 5, 6, 1, 7, 4, 8, 0, 1, 0, 3, 2, 4, 3, 6, 4, 8, 6, 8, 7, 8, 5, 6, 3]

def wC4IncompL1_25 : Zigzag Nat := mkZigzag wC4IncompL1_25Prices rfl rfl

theorem wC4IncompL1_25_spec
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wC4IncompL1_25.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wC4IncompL1_25.val) :
    wC4IncompL1_25.val.items.length = 25 ∧
    tCarry.val.cuts = [[0, 9, 12, 19, 23], [0, 19]] ∧
    tClean.val.cuts = [[0, 3, 6, 9, 12, 19, 23], [0, 9]] ∧
    (¬ ∀ x ∈ [0, 19], x ∈ [0, 9]) ∧
    (¬ ∀ x ∈ [0, 9], x ∈ [0, 19]) := by
  have hc := carry_unique_cuts_of_witness .firstSegment wC4IncompL1_25.val
    [[0, 9, 12, 19, 23], [0, 19]] rfl rfl rfl rfl rfl tCarry
  have hs := cleanSplit_unique_cuts_of_witness .firstSegment wC4IncompL1_25.val
    [[0, 3, 6, 9, 12, 19, 23], [0, 9]] rfl rfl rfl rfl rfl tClean
  exact ⟨rfl, hc, hs, by decide, by decide⟩

/-- C4 / C1 仅高层触发三分反例（41 段）：第 0 层完全相同，仅在第 1 层触发洁净九段三分。 -/
def wC4UpperOnly41Prices : List Nat :=
  [10, 12, 10, 12, 0, 4, 0, 9, 7, 13, 1, 6, 4, 14, 7, 10, 5, 14, 0, 5, 4, 6,
   2, 7, 5, 15, 10, 11, 8, 9, 8, 10, 5, 15, 10, 15, 0, 5, 2, 13, 12, 13]

def wC4UpperOnly41 : Zigzag Nat := mkZigzag wC4UpperOnly41Prices rfl rfl

theorem wC4UpperOnly41_spec
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wC4UpperOnly41.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wC4UpperOnly41.val) :
    wC4UpperOnly41.val.items.length = 41 ∧
    tCarry.val.cuts = [[0, 4, 7, 10, 13, 21, 25, 28, 36, 39], [0, 39]] ∧
    tClean.val.cuts = [[0, 4, 7, 10, 13, 21, 25, 28, 36, 39], [0, 10, 25, 39]] ∧
    tCarry.val.cuts[0]? = tClean.val.cuts[0]? ∧
    tCarry.val.cuts[1]? ≠ tClean.val.cuts[1]? := by
  have hc := carry_unique_cuts_of_witness .firstSegment wC4UpperOnly41.val
    [[0, 4, 7, 10, 13, 21, 25, 28, 36, 39], [0, 39]] rfl rfl rfl rfl rfl tCarry
  have hs := cleanSplit_unique_cuts_of_witness .firstSegment wC4UpperOnly41.val
    [[0, 4, 7, 10, 13, 21, 25, 28, 36, 39], [0, 10, 25, 39]] rfl rfl rfl rfl rfl tClean
  exact ⟨rfl, hc, hs, by simp [hc, hs], by simp [hc, hs]⟩

end WitnessC4

/-! ## E 项超过九段（12 段、15 段、18 段同核震荡）行为内核见证 -/

section WitnessEOverNine

def wEOverNine12Prices : List Nat := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]
def wEOverNine15Prices : List Nat := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]
def wEOverNine18Prices : List Nat := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]

def wEOverNine12 : Zigzag Nat := mkZigzag wEOverNine12Prices rfl rfl
def wEOverNine15 : Zigzag Nat := mkZigzag wEOverNine15Prices rfl rfl
def wEOverNine18 : Zigzag Nat := mkZigzag wEOverNine18Prices rfl rfl

theorem wEOverNine_spec
    (t12 : LocalCanonicalDecomp cleanSplitRule .firstSegment wEOverNine12.val)
    (t15 : LocalCanonicalDecomp cleanSplitRule .firstSegment wEOverNine15.val)
    (t18 : LocalCanonicalDecomp cleanSplitRule .firstSegment wEOverNine18.val) :
    wEOverNine12.val.items.length = 12 ∧
    t12.val.cuts = [[0, 3, 6, 9]] ∧
    wEOverNine15.val.items.length = 15 ∧
    t15.val.cuts = [[0, 3, 6, 9]] ∧
    wEOverNine18.val.items.length = 18 ∧
    t18.val.cuts = [[0, 3, 6, 9, 12, 15, 18]] :=
  ⟨rfl,
   cleanSplit_unique_cuts_of_witness .firstSegment wEOverNine12.val [[0, 3, 6, 9]] rfl rfl rfl rfl rfl t12,
   rfl,
   cleanSplit_unique_cuts_of_witness .firstSegment wEOverNine15.val [[0, 3, 6, 9]] rfl rfl rfl rfl rfl t15,
   rfl,
   cleanSplit_unique_cuts_of_witness .firstSegment wEOverNine18.val [[0, 3, 6, 9, 12, 15, 18]] rfl rfl rfl rfl rfl t18⟩

end WitnessEOverNine

end ChanExplore.CleanSplit2476
