module

public import ChanLab.Proved.Signal.CrossBlockFirstBuy

/-!
# 猜想 12：同一中阴段内一二三买依次抬高的精确条件与三强度判例

记一买切点 `cut1`（价格 `p1`）、二买切点 `cut2 = cut1 + 2`（价格 `p2`）、以 `origin = cut1` 观察的
类三买切点 `c3`（`isPseudoThirdBuy dOrg c3 = true`，最近同级中枢 `zNew = dOrg.recent cut1 c3`，价格 `p3`）。
本文件在任意线性序价格空间 `[LinearOrder P]` 上证明：
1. `crossBlockSecondStrength_price_iff`：在一买价低于下跌末枢核下沿（由 `firstExit` 与 `fromSeg` 保证）时，
   `p1 < p2` 精确等价于二买强度为 `.strongest` 或 `.intermediate`；`.weak` 时恒有 `p2 ≤ p1`。
2. `thirdPoint_up_price_gt_core_hi`：对任意分解 `dOrg`（不限于深度 0，同时覆盖 `isPseudoThirdBuy` 与
   `isThirdBuy`），只要 `thirdPoint dOrg .up c3 = true` 且 `dOrg.recent dOrg.origin c3 = some zNew`，
   必有 `zNew.core.hi < p3`。
3. `one_two_three_rising_of_condition`：因此，当且仅当满足二买强度条件
   `st2 = .strongest ∨ st2 = .intermediate` 且叠加新中枢核上沿条件 `p2 ≤ zNew.core.hi` 时，
   必然有 `p1 < p2 ∧ p2 < p3`。
4. `one_two_three_rising_first_center`：若 `zNew` 正是自一买切点 `cut1` 成核的首个后续中枢
   （`zNew.start = cut1`）且回试段出口处于其低端（`p2 = test.range.lo`，对全部折线段恒成立），
   则 `p2 ≤ zNew.core.lo ≤ zNew.core.hi` 自动成立，此时仅靠 `st2 ∈ {.strongest, .intermediate}`
   即足以保证 `p1 < p2 < p3`。
5. 给出 `strongest`、`intermediate`、`weak` 三种强度的完整内核判例，以及 `intermediate` 下若允许
   更低后续中枢导致 `p3 ≤ p2` 的 19 段反例内核核验。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Path Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower

universe u

@[expose] public section

/-- 跨块二买强弱分级与一二买价格关系的精确刻画：
在跨块二买成立且一买实价 `p1` 与离开段出口一致（从而 `p1 < z2.core.lo`）时：
- `st = .strongest → p1 < p2`
- `st = .intermediate → p1 < p2`
- `st = .weak → p2 ≤ p1`
从而 `p1 < p2 ↔ st = .strongest ∨ st = .intermediate`。 -/
theorem crossBlockSecondStrength_price_iff {P : Type u} [LinearOrder P]
    (d0 : Decomposition P) (judge : StrengthJudge P) (cut2 : Nat)
    (st : SecondStrength) (p1 p2 : P)
    (hst : crossBlockSecondStrength? d0 judge cut2 = some st)
    (hp1 : (d0.prices? (cut2 - 3)).map Prod.snd = some p1)
    (hp2 : (d0.prices? (cut2 - 1)).map Prod.snd = some p2)
    (hleave_exit : ∀ s, d0.steps[cut2 - 3]? = some s → p1 = s.exit) :
    (p1 < p2 ↔ st = .strongest ∨ st = .intermediate) ∧ (st = .weak → p2 ≤ p1) := by
  unfold crossBlockSecondStrength? at hst
  by_cases hlt : cut2 < 3
  · simp [hlt] at hst
  · simp only [hlt, ↓reduceIte] at hst
    cases hfb : crossBlockFirstBuyDetail? d0 judge (cut2 - 2) with
    | none => rw [hfb] at hst; simp at hst
    | some det =>
      rcases det with ⟨z1, z2, connIdx, leaveIdx⟩
      cases horg : withOrigin? d0 (cut2 - 2) with
      | none => rw [hfb, horg] at hst; simp at hst
      | some dOrg =>
        rw [hfb, horg] at hst
        dsimp only at hst
        by_cases hph : phaseAt dOrg cut2 != some .transition
        · simp [hph] at hst
        · simp only [hph, Bool.false_eq_true, ↓reduceIte] at hst
          have hdOrg_steps : dOrg.steps = d0.steps := by
            unfold withOrigin? at horg
            split at horg
            · simp only [Option.some.injEq] at horg; subst horg; rfl
            · cases horg
          have hdOrg_prices : ∀ k, dOrg.prices? k = d0.prices? k := by
            intro k
            unfold withOrigin? at horg
            split at horg
            · simp only [Option.some.injEq] at horg; subst horg; rfl
            · cases horg
          cases hreb : dOrg.steps[cut2 - 2]? with
          | none => rw [hreb] at hst; cases hst
          | some rebound =>
            cases htest : dOrg.steps[cut2 - 1]? with
            | none => rw [hreb, htest] at hst; cases hst
            | some test =>
              cases hpr1 : dOrg.prices? (cut2 - 3) with
              | none => rw [hreb, htest, hpr1] at hst; cases hst
              | some pair1 =>
                cases hpr2 : dOrg.prices? (cut2 - 1) with
                | none => rw [hreb, htest, hpr1, hpr2] at hst; cases hst
                | some pair2 =>
                  rw [hreb, htest, hpr1, hpr2] at hst
                  dsimp only at hst
                  rw [hdOrg_prices (cut2 - 3)] at hpr1
                  rw [hdOrg_prices (cut2 - 1)] at hpr2
                  rw [hpr1] at hp1; simp only [Option.map_some, Option.some.injEq] at hp1
                  rw [hpr2] at hp2; simp only [Option.map_some, Option.some.injEq] at hp2
                  subst hp1; subst hp2
                  by_cases hdir : rebound.dir != .up || test.dir != .down
                  · simp [hdir] at hst
                  · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hst
                    -- 从 crossBlockFirstBuyDetail? 提取 firstExit z2 .down leave.exit
                    have hp1_lt_core : pair1.2 < z2.core.lo := by
                      unfold crossBlockFirstBuyDetail? at hfb
                      have hge1 : ¬ (cut2 - 2 < 1) := by omega
                      simp only [hge1, ↓reduceIte] at hfb
                      split at hfb
                      · cases hfb
                      · rename_i b1 b2 _
                        split at hfb
                        · rename_i z1' z2' _ _
                          split at hfb
                          · cases hfb
                          · split at hfb
                            · cases hfb
                            · have hidx : cut2 - 2 - 1 = cut2 - 3 := by omega
                              rw [hidx] at hfb
                              cases hlv : d0.steps[cut2 - 3]? with
                              | none => rw [hlv] at hfb; cases hfb
                              | some leave =>
                                rw [hlv] at hfb
                                dsimp only at hfb
                                split at hfb
                                · cases hfb
                                · rename_i hok
                                  split at hfb
                                  · cases hfb
                                  · simp only [Option.some.injEq, Prod.mk.injEq] at hfb
                                    rcases hfb with ⟨_, rfl, _, _⟩
                                    simp only [Bool.not_eq_true', Bool.and_eq_false_iff,
                                      not_or, Bool.not_eq_false] at hok
                                    have hfe := hok.2
                                    unfold firstExit at hfe
                                    simp only [ahead, edge] at hfe
                                    rw [hleave_exit leave hlv]
                                    exact of_decide_eq_true hfe
                        · cases hfb
                    -- 由 DirectedEndpoints.exitInside 得 test.range.lo ≤ pair2.2
                    have htest_lo_le : test.range.lo ≤ pair2.2 := by
                      unfold Decomposition.prices? at hpr2
                      split at hpr2
                      · rename_i hlen
                        simp only [Option.some.injEq] at hpr2
                        have hget : d0.steps[cut2 - 1]? = some d0.steps[cut2 - 1] :=
                          List.getElem?_eq_getElem hlen
                        rw [hdOrg_steps, hget] at htest
                        simp only [Option.some.injEq] at htest
                        subst htest
                        have hex := (d0.ledger.price ⟨cut2 - 1, hlen⟩).exitInside.1
                        rw [← hpr2]
                        exact hex
                      · cases hpr2
                    by_cases hstr : ahead .up (edge .down test.range) (edge .up z2.core) = true
                    · simp only [hstr, ↓reduceIte, Option.some.injEq] at hst
                      subst hst
                      simp only [ahead, edge] at hstr
                      have hlt12 : pair1.2 < pair2.2 :=
                        lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_of_lt hp1_lt_core) z2.core.ordered) (of_decide_eq_true hstr)) htest_lo_le
                      exact ⟨⟨fun _ => Or.inl rfl, fun _ => hlt12⟩, fun h => by cases h⟩
                    · simp only [hstr, Bool.false_eq_true, ↓reduceIte] at hst
                      by_cases hint : ahead .up pair2.2 pair1.2 = true
                      · simp only [hint, ↓reduceIte, Option.some.injEq] at hst
                        subst hst
                        simp only [ahead, decide_eq_true_eq] at hint
                        exact ⟨⟨fun _ => Or.inr rfl, fun _ => hint⟩, fun h => by cases h⟩
                      · simp only [hint, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hst
                        subst hst
                        simp only [ahead, decide_eq_true_eq, not_lt] at hint
                        exact ⟨⟨fun hlt12 => False.elim (not_le_of_gt hlt12 hint),
                          fun hor => by rcases hor with h | h <;> cases h⟩, fun _ => hint⟩

/-- 任意分解 `dOrg` 上的买侧三类点（同时覆盖深度 0 的 `isPseudoThirdBuy` 与正深度的 `isThirdBuy`）
均满足三买实价严格高于最近中枢核上沿 `zNew.core.hi < p3`。 -/
theorem thirdPoint_up_price_gt_core_hi {P : Type u} [LinearOrder P]
    (dOrg : Decomposition P) (c3 : Nat) (zNew : Center P) (p3 : P)
    (h3 : thirdPoint dOrg .up c3 = true)
    (hrec : dOrg.recent dOrg.origin c3 = some zNew)
    (hp3 : (dOrg.prices? (c3 - 1)).map Prod.snd = some p3) :
    zNew.core.hi < p3 := by
  unfold thirdPoint thirdGeometry at h3
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  have hgeom := h3.1.1
  by_cases hlt : c3 < 2
  · simp [hlt] at hgeom
  · simp only [hlt, ↓reduceIte, hrec] at hgeom
    cases hpi : dOrg.prices? (c3 - 2) with
    | none => rw [hpi] at hgeom; cases hgeom
    | some _ =>
      rw [hpi] at hgeom
      simp only [Bool.and_eq_true] at hgeom
      have hta := hgeom.1
      unfold Center.thirdAt Center.firstShapeIndex? at hta
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hta
      have hshape := List.find?_some hta.2
      unfold Center.thirdShapeAt at hshape
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
      have hbody := hshape.2
      have hidx : c3 - 2 + 1 = c3 - 1 := by omega
      rw [hidx] at hbody
      cases hlv : dOrg.steps[c3 - 2]? with
      | none => rw [hlv] at hbody; cases hbody
      | some leave =>
        cases hbk : dOrg.steps[c3 - 1]? with
        | none => rw [hlv, hbk] at hbody; cases hbody
        | some back =>
          rw [hlv, hbk] at hbody
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
          have hleaves : zNew.core.hi < back.range.lo := hbody.2.2.2
          unfold Decomposition.prices? at hp3
          split at hp3
          · rename_i hlen
            simp only [Option.map_some, Option.some.injEq] at hp3
            have hget : dOrg.steps[c3 - 1]? = some dOrg.steps[c3 - 1] :=
              List.getElem?_eq_getElem hlen
            rw [hget] at hbk
            simp only [Option.some.injEq] at hbk
            subst hbk
            have hex := (dOrg.ledger.price ⟨c3 - 1, hlen⟩).exitInside.1
            rw [← hp3]
            exact lt_of_lt_of_le hleaves hex
          · simp at hp3

/-- 猜想 12 主定理（一二三买依次抬高的精确充分条件）：
当跨块一买于 `cut1`、二买于 `cut1 + 2` 强度为 `.strongest` 或 `.intermediate`、
以 `cut1` 为观察起点的类三买于 `c3` 成立且最近中枢 `zNew` 满足 `p2 ≤ zNew.core.hi` 时，
必有 `p1 < p2 ∧ p2 < p3`。 -/
theorem one_two_three_rising_of_condition {P : Type u} [LinearOrder P]
    (d0 dOrg : Decomposition P) (judge : StrengthJudge P)
    (cut1 c3 : Nat) (st : SecondStrength) (zNew : Center P) (p1 p2 p3 : P)
    (hcut1 : 1 ≤ cut1)
    (horg : withOrigin? d0 cut1 = some dOrg)
    (hst : crossBlockSecondStrength? d0 judge (cut1 + 2) = some st)
    (h3 : isPseudoThirdBuy dOrg c3 = true)
    (hrec : dOrg.recent cut1 c3 = some zNew)
    (hp1 : (d0.prices? (cut1 - 1)).map Prod.snd = some p1)
    (hp2 : (d0.prices? (cut1 + 1)).map Prod.snd = some p2)
    (hp3 : (dOrg.prices? (c3 - 1)).map Prod.snd = some p3)
    (hleave_exit : ∀ s, d0.steps[cut1 - 1]? = some s → p1 = s.exit)
    (hst_ok : st = .strongest ∨ st = .intermediate)
    (hcenter_bound : p2 ≤ zNew.core.hi) :
    p1 < p2 ∧ p2 < p3 := by
  have h12 : p1 < p2 := by
    have hsub1 : cut1 + 2 - 3 = cut1 - 1 := by omega
    have hsub2 : cut1 + 2 - 1 = cut1 + 1 := by omega
    have hiff := crossBlockSecondStrength_price_iff d0 judge (cut1 + 2) st p1 p2 hst
      (by rw [hsub1]; exact hp1) (by rw [hsub2]; exact hp2)
      (by rw [hsub1]; exact hleave_exit)
    exact hiff.1.mpr hst_ok
  have horg_eq : dOrg.origin = cut1 := by
    unfold withOrigin? at horg
    split at horg
    · simp only [Option.some.injEq] at horg; subst horg; rfl
    · cases horg
  unfold isPseudoThirdBuy at h3
  simp only [Bool.and_eq_true] at h3
  have hgt := thirdPoint_up_price_gt_core_hi dOrg c3 zNew p3 h3.2 (by rw [horg_eq]; exact hrec) hp3
  exact ⟨h12, lt_of_le_of_lt hcenter_bound hgt⟩

/-- 猜想 12 首中枢自动推论：若类三买对应的 `zNew` 正是自一买切点 `cut1` 成核的首个后续中枢
（`zNew.start = cut1`）且二买回试段出口处于其低端（`p2 = test.range.lo`，对一切折线恒成立），
则 `p2 ≤ zNew.core.lo ≤ zNew.core.hi` 自动成立，仅靠 `st = .strongest ∨ st = .intermediate`
即得 `p1 < p2 ∧ p2 < p3`。 -/
theorem one_two_three_rising_first_center {P : Type u} [LinearOrder P]
    (d0 dOrg : Decomposition P) (judge : StrengthJudge P)
    (cut1 c3 : Nat) (st : SecondStrength) (zNew : Center P) (p1 p2 p3 : P)
    (hcut1 : 1 ≤ cut1)
    (horg : withOrigin? d0 cut1 = some dOrg)
    (hst : crossBlockSecondStrength? d0 judge (cut1 + 2) = some st)
    (h3 : isPseudoThirdBuy dOrg c3 = true)
    (hrec : dOrg.recent cut1 c3 = some zNew)
    (hstart : zNew.start = cut1)
    (hp1 : (d0.prices? (cut1 - 1)).map Prod.snd = some p1)
    (hp2 : (d0.prices? (cut1 + 1)).map Prod.snd = some p2)
    (hp3 : (dOrg.prices? (c3 - 1)).map Prod.snd = some p3)
    (hleave_exit : ∀ s, d0.steps[cut1 - 1]? = some s → p1 = s.exit)
    (htest_lo : ∀ s, d0.steps[cut1 + 1]? = some s → p2 = s.range.lo)
    (hst_ok : st = .strongest ∨ st = .intermediate) :
    p1 < p2 ∧ p2 < p3 := by
  have hz_mem : zNew ∈ dOrg.ledger.centers := by
    unfold Decomposition.recent at hrec
    have hm := List.mem_of_getLast? hrec
    exact (List.mem_filter.mp hm).1
  have hact := dOrg.ledger.actual zNew hz_mem
  have hdOrg_steps : dOrg.steps = d0.steps := by
    unfold withOrigin? at horg
    split at horg
    · simp only [Option.some.injEq] at horg; subst horg; rfl
    · cases horg
  have hget_b : d0.steps[cut1 + 1]? = some zNew.b := by
    rw [← hdOrg_steps, ← hstart]
    have hcov : (dOrg.steps.extract zNew.start zNew.stop)[1]? = some zNew.b := by
      rw [hact.2]; rfl
    rw [List.extract_eq_take_drop] at hcov
    have hlen : 1 < zNew.stop - zNew.start := by
      have : zNew.stop = zNew.start + zNew.cover.length := rfl
      simp [Center.cover] at this; omega
    rw [List.getElem?_take_of_lt hlen, List.getElem?_drop] at hcov
    exact hcov
  have hp2_le_hi : p2 ≤ zNew.core.hi := by
    rw [htest_lo zNew.b hget_b]
    have hlo_le : zNew.b.range.lo ≤ zNew.core.lo := by
      unfold Center.core Center.seedBounds
      dsimp only
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    exact le_trans hlo_le zNew.core.ordered
  exact one_two_three_rising_of_condition d0 dOrg judge cut1 c3 st zNew p1 p2 p3
    hcut1 horg hst h3 hrec hp1 hp2 hp3 hleave_exit hst_ok hp2_le_hi

/-- 三种二买强度的核验折线（`weak`、`intermediate`、`strongest`）与无核界反例折线。 -/
def conj12WeakWitness14 : Zigzag Nat :=
  ⟨⟨prices [200, 240, 210, 250, 100, 150, 80, 120, 40, 60, 30, 55, 45, 75, 65],
    by decide +kernel⟩, by decide +kernel⟩

def conj12InterWitness14 : Zigzag Nat :=
  ⟨⟨prices [200, 240, 210, 250, 100, 150, 80, 120, 40, 60, 50, 60, 55, 75, 65],
    by decide +kernel⟩, by decide +kernel⟩

def conj12StrongestWitness20 : Zigzag Nat :=
  ⟨⟨prices [30, 34, 31, 35, 20, 24, 14, 18, 12, 17, 13, 17, 13, 17, 5, 25, 20, 26, 22, 30, 27],
    by decide +kernel⟩, by decide +kernel⟩

/-- 18 段反例折线：`cut1 = 8 (p1 = 10)`，`cut2 = 10 (p2 = 14, st2 = .intermediate)`，
后继在下方形成第二中枢 `zNew2`（`start = 12, core.hi = 5`）并于 `c3 = 18` 触发类三买（`p3 = 10 ≤ 14 = p2`）。 -/
def conj12InterFailP23Witness18 : Zigzag Nat :=
  ⟨⟨prices [30, 34, 31, 35, 20, 25, 18, 22, 10, 16, 14, 17, 1, 5, 2, 6, 3, 12, 10],
    by decide +kernel⟩, by decide +kernel⟩

/-- 内核判例：三种二买强度（`strongest`、`intermediate`、`weak`）全覆盖：
- `strongest`（20 段）：`cut1 = 14 (p1 = 5)`，`cut2 = 16 (p2 = 20)`，`c3 = 20 (p3 = 27)`，`5 < 20 < 27`；
- `intermediate`（14 段）：`cut1 = 8 (p1 = 40)`，`cut2 = 10 (p2 = 50)`，`c3 = 14 (p3 = 65)`，`40 < 50 < 65`；
- `weak`（14 段）：`cut1 = 8 (p1 = 40)`，`cut2 = 10 (p2 = 30)`，`c3 = 14 (p3 = 65)`，`30 ≤ 40 < 65`。 -/
theorem one_two_three_three_strength_examples :
    (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 conj12StrongestWitness20.toAltSeq.items with
    | some d =>
      match withOrigin? d 14 with
      | some dOrg =>
        decide (crossBlockSecondStrength? d ampStrengthNat 16 = some .strongest) &&
        isPseudoThirdBuy dOrg 20 &&
        decide ((d.prices? 13).map Prod.snd = some 5 ∧ (d.prices? 15).map Prod.snd = some 20 ∧
                (dOrg.prices? 19).map Prod.snd = some 27)
      | none => false
    | none => false) = true ∧
    (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 conj12InterWitness14.toAltSeq.items with
    | some d =>
      match withOrigin? d 8 with
      | some dOrg =>
        decide (crossBlockSecondStrength? d ampStrengthNat 10 = some .intermediate) &&
        isPseudoThirdBuy dOrg 14 &&
        decide ((d.prices? 7).map Prod.snd = some 40 ∧ (d.prices? 9).map Prod.snd = some 50 ∧
                (dOrg.prices? 13).map Prod.snd = some 65)
      | none => false
    | none => false) = true ∧
    (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 conj12WeakWitness14.toAltSeq.items with
    | some d =>
      match withOrigin? d 8 with
      | some dOrg =>
        decide (crossBlockSecondStrength? d ampStrengthNat 10 = some .weak) &&
        isPseudoThirdBuy dOrg 14 &&
        decide ((d.prices? 7).map Prod.snd = some 40 ∧ (d.prices? 9).map Prod.snd = some 30 ∧
                (dOrg.prices? 13).map Prod.snd = some 65)
      | none => false
    | none => false) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 内核判例：18 段折线 `conj12InterFailP23Witness18` 上 `st2 = .intermediate` 且 `isPseudoThirdBuy dOrg 18 = true`，
但 `p1 = 10, p2 = 14, p3 = 10`，违背 `p2 < p3`。 -/
theorem one_two_three_inter_fail_p23_witness :
    (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 conj12InterFailP23Witness18.toAltSeq.items with
    | some d =>
      match withOrigin? d 8 with
      | some dOrg =>
        decide (crossBlockSecondStrength? d ampStrengthNat 10 = some .intermediate) &&
        isPseudoThirdBuy dOrg 18 &&
        decide ((d.prices? 7).map Prod.snd = some 10 ∧ (d.prices? 9).map Prod.snd = some 14 ∧
                (dOrg.prices? 17).map Prod.snd = some 10)
      | none => false
    | none => false) = true := by
  decide +kernel

end

end ChanLab.Signal
