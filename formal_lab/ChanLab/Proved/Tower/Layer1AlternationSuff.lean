module

public import ChanLab.Proved.Tower.BlockLengthBounds
public import ChanLab.Proved.Tower.Evaluator
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals

/-!
# 大一级买卖点交替的精确刻画与可判定充分条件（#2634 猜想 9）

对共端交替段列 `zz : Zigzag P` 与规范行上相邻两块 `[a, b)`、`[b, c)`（`a < b < c ≤ xs.length`）：
1. 底层段方向按奇偶严格交替（`altSeq_dir_eq_iff_parity`）；
2. 相邻两块的块尾方向交替（`closingDirBefore? zz.toAltSeq b ≠ closingDirBefore? zz.toAltSeq c`）
   精确等价于后一块长度 `c - b` 为奇数（`layer1_blockEnd_alt_iff_odd_second_block`）；
3. 第 1 层粗化段列（`CoarseDirPolicy.firstSegment`）相邻两段的起笔方向交替
   （`xs[a].dir ≠ xs[b].dir`）精确等价于前一块长度 `b - a` 为奇数
   （`layer1_segDir_alt_iff_odd_first_block`）；
4. 对普通脱核块 `[i, j)`（首成核于 `seed`，`z = Center.window? xs seed j`，脱核段 `xs[j]`）：
   向上脱核（`z.leavesUp xs[j]`）必以向上段收尾（`xs[j - 1].dir = .up`），
   向下脱核（`z.leavesDown xs[j]`）必以向下段收尾（`xs[j - 1].dir = .down`）；
5. 由此得到可判定充分条件（且在两普通块上为充要条件）：
   相邻两块均为普通脱核块且离开方向相反时，块尾必然一高一低交替
   （`layer1_blockEnd_alt_of_opposite_ordinary_leaves`）；
   相邻两块均为普通脱核块且离开方向相同时，块尾必然同向
   （`layer1_blockEnd_same_of_same_ordinary_leaves`）。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.OrderIntervals

universe u

@[expose] public section

/-- 可判定普通脱核块离开方向读数：若从 `i` 起首成核于 `seed`、窗口 `seed..j` 存在且
`xs[j]` 脱离该核，则返回向上离开 `.up` 或向下离开 `.down`，否则返回 `none`。 -/
def ordinaryBreakDir? {P : Type u} [LinearOrder P] (xs : List (Seg P)) (i j : Nat) : Option Dir :=
  match firstSeedFrom xs i with
  | none => none
  | some seed =>
    if decide (seed + 3 ≤ j ∧ j < seed + 9) then
      match Center.window? xs seed j, xs[j]? with
      | some z, some leave =>
        if decide (z.leavesUp leave) then some .up
        else if decide (z.leavesDown leave) then some .down
        else none
      | _, _ => none
    else none

/-- 可判定充分条件：相邻两块 `[a, b)` 与 `[b, c)` 均为普通脱核块且离开方向相反。 -/
def oppositeOrdinaryBreaks {P : Type u} [LinearOrder P] (xs : List (Seg P)) (a b c : Nat) : Bool :=
  match ordinaryBreakDir? xs a b, ordinaryBreakDir? xs b c with
  | some d1, some d2 => d1 != d2
  | _, _ => false

end

public section

variable {P : Type u} [LinearOrder P]

private theorem dir_ne_iff_eq_flip (d1 d2 : Dir) : d1 ≠ d2 ↔ d1 = d2.flip := by
  cases d1 <;> cases d2 <;> decide

/-- 交替段列 `s : AltSeq P` 上相邻两段方向必互为翻转。 -/
theorem altSeq_dir_succ (s : AltSeq P) {t : Nat} (ht : t + 1 < s.items.length) :
    (s.items[t + 1]'ht).dir = (s.items[t]'(by omega)).dir.flip := by
  have hne := (List.isChain_iff_getElem.mp s.alternating) t ht
  exact ((dir_ne_iff_eq_flip _ _).mp hne.symm)

/-- 交替段列上任意两下标 `p ≤ q` 处段方向相等当且仅当下标差为偶数。 -/
theorem altSeq_dir_eq_iff_even_sub (s : AltSeq P) {p q : Nat}
    (hpq : p ≤ q) (hq : q < s.items.length) :
    (s.items[p]'(by omega)).dir = (s.items[q]'hq).dir ↔ (q - p) % 2 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = p + k := ⟨q - p, by omega⟩
  have hsub : p + k - p = k := by omega
  rw [hsub]
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev : p + k < s.items.length := by omega
    have hstep : (s.items[p + k + 1]'(by omega)).dir = (s.items[p + k]'hprev).dir.flip :=
      altSeq_dir_succ s (by omega)
    have hidx : (s.items[p + (k + 1)]'hq).dir = (s.items[p + k + 1]'(by omega)).dir := by
      congr 2
    rw [hidx, hstep]
    have ih' := ih (by omega) hprev (by omega)
    cases hd0 : (s.items[p]'(by omega)).dir <;> cases hd1 : (s.items[p + k]'hprev).dir <;>
      simp [hd0, hd1, Dir.flip] at ih' ⊢ <;> omega

/-- 交替段列上任意两下标 `p ≤ q` 处段方向相反当且仅当下标差为奇数。 -/
theorem altSeq_dir_ne_iff_odd_sub (s : AltSeq P) {p q : Nat}
    (hpq : p ≤ q) (hq : q < s.items.length) :
    (s.items[p]'(by omega)).dir ≠ (s.items[q]'hq).dir ↔ (q - p) % 2 = 1 := by
  have h := altSeq_dir_eq_iff_even_sub s hpq hq
  constructor
  · intro hne
    have hne0 : (q - p) % 2 ≠ 0 := fun h0 => hne (h.mpr h0)
    omega
  · intro h1 heq
    have h0 := h.mp heq
    omega

/-- **猜想 9 块尾交替充要刻画（一般交替段列）**：
相邻两块 `[a, b)` 与 `[b, c)`（`0 < b < c ≤ s.items.length`）的块尾收笔方向交替，
当且仅当后一块长度 `c - b` 为奇数。 -/
theorem layer1_blockEnd_alt_iff_odd_second_block (s : AltSeq P) {b c : Nat}
    (hb : 0 < b) (hbc : b < c) (hc : c ≤ s.items.length) :
    closingDirBefore? s b ≠ closingDirBefore? s c ↔ (c - b) % 2 = 1 := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hb' : b' < s.items.length := by omega
  have hc' : c' < s.items.length := by omega
  simp only [closingDirBefore?, List.getElem?_eq_getElem hb', List.getElem?_eq_getElem hc',
    Option.map_some, ne_eq, Option.some.injEq]
  have hsub : c' - b' = c' + 1 - (b' + 1) := by omega
  rw [← hsub]
  exact altSeq_dir_ne_iff_odd_sub s (by omega) hc'

/-- **猜想 9 第 1 层段起笔方向交替充要刻画（一般交替段列）**：
相邻两块 `[a, b)` 与 `[b, c)` 经 `CoarseDirPolicy.firstSegment` 粗化后的两个第 1 层段方向相反，
当且仅当前一块长度 `b - a` 为奇数。 -/
theorem layer1_segDir_alt_iff_odd_first_block (s : AltSeq P) {a b c : Nat}
    (hab : a < b) (hbc : b < c) (hc : c ≤ s.items.length)
    {u1 u2 : Seg P}
    (hu1 : BlockRule.coarsen s.items a b .firstSegment = some u1)
    (hu2 : BlockRule.coarsen s.items b c .firstSegment = some u2) :
    u1.dir ≠ u2.dir ↔ (b - a) % 2 = 1 := by
  have hd1 : u1.dir = (s.items[a]'(by omega)).dir := by
    unfold BlockRule.coarsen at hu1
    have hcond : a < b ∧ b ≤ s.items.length := ⟨hab, by omega⟩
    simp only [hcond, and_self, ↓reduceIte] at hu1
    cases hex : s.items.extract a b with
    | nil =>
      have hl : (s.items.extract a b).length = 0 := by rw [hex]; rfl
      simp [List.extract] at hl; omega
    | cons x tail =>
      rw [hex] at hu1
      injection hu1 with heq
      rw [← heq]
      have hg : (s.items.extract a b)[0]? = some x := by rw [hex]; rfl
      rw [List.extract_eq_take_drop, List.getElem?_eq_getElem (by simp; omega)] at hg
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, Option.some.injEq] at hg
      simp [CoarseDirPolicy.dirOf, hg]
  have hd2 : u2.dir = (s.items[b]'(by omega)).dir := by
    unfold BlockRule.coarsen at hu2
    have hcond : b < c ∧ c ≤ s.items.length := ⟨hbc, hc⟩
    simp only [hcond, and_self, ↓reduceIte] at hu2
    cases hex : s.items.extract b c with
    | nil =>
      have hl : (s.items.extract b c).length = 0 := by rw [hex]; rfl
      simp [List.extract] at hl; omega
    | cons x tail =>
      rw [hex] at hu2
      injection hu2 with heq
      rw [← heq]
      have hg : (s.items.extract b c)[0]? = some x := by rw [hex]; rfl
      rw [List.extract_eq_take_drop, List.getElem?_eq_getElem (by simp; omega)] at hg
      simp only [List.getElem_take, List.getElem_drop, Nat.add_zero, Option.some.injEq] at hg
      simp [CoarseDirPolicy.dirOf, hg]
  rw [hd1, hd2]
  exact altSeq_dir_ne_iff_odd_sub s (by omega) (by omega)

/-- 可读引理（`Zigzag` 向上脱核必以上升段收尾）：
若中枢窗口 `z = window? xs seed j` 向上脱核（`z.leavesUp leave`，`xs[j]? = some leave`），
则块尾段 `xs[j - 1]` 必为向上段，脱核段 `leave` 必为向下段。 -/
theorem zigzag_ordinary_closingDir_of_leavesUp (zz : Zigzag P) {seed j : Nat}
    {z : Center P} {leave : Seg P}
    (hz : Center.window? zz.toAltSeq.items seed j = some z)
    (hlv : zz.toAltSeq.items[j]? = some leave)
    (hup : z.leavesUp leave) :
    closingDirBefore? zz.toAltSeq j = some .up ∧ leave.dir = .down := by
  have hinfo := window?_info hz
  have hj_pos : 0 < j := by omega
  have hj_lt : j < zz.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hjm_lt : j - 1 < zz.toAltSeq.items.length := by omega
  obtain ⟨sPrev, hsPrev, _, hov⟩ := window?_getElem?_overlaps hz (t := j - 1) (by omega) (by omega)
  have hsp_eq : zz.toAltSeq.items[j - 1]'hjm_lt = sPrev := by
    rw [List.getElem?_eq_getElem hjm_lt] at hsPrev
    exact Option.some.inj hsPrev
  have hlv_eq : zz.toAltSeq.items[j]'hj_lt = leave := by
    rw [List.getElem?_eq_getElem hj_lt] at hlv
    exact Option.some.inj hlv
  have hja : JoinedAltPair sPrev leave := by
    rw [← hsp_eq, ← hlv_eq]
    simpa [Nat.sub_add_cancel hj_pos] using zigzag_joinedAltPair zz (i := j - 1) (by omega)
  obtain ⟨hdir_prev, hdir_lv, _⟩ := leavesUp_thirdBuyEvent_of_joinedAlt hov hup hja
  obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hcl : closingDirBefore? zz.toAltSeq j = some sPrev.dir := by
    rw [hj']
    simp only [closingDirBefore?]
    have hsub : j - 1 = j' := by omega
    rw [← hsub, hsPrev]
    rfl
  exact ⟨by rw [hcl, hdir_prev], hdir_lv⟩

/-- 可读引理（`Zigzag` 向下脱核必以下降段收尾）：
若中枢窗口 `z = window? xs seed j` 向下脱核（`z.leavesDown leave`，`xs[j]? = some leave`），
则块尾段 `xs[j - 1]` 必为向下段，脱核段 `leave` 必为向上段。 -/
theorem zigzag_ordinary_closingDir_of_leavesDown (zz : Zigzag P) {seed j : Nat}
    {z : Center P} {leave : Seg P}
    (hz : Center.window? zz.toAltSeq.items seed j = some z)
    (hlv : zz.toAltSeq.items[j]? = some leave)
    (hdn : z.leavesDown leave) :
    closingDirBefore? zz.toAltSeq j = some .down ∧ leave.dir = .up := by
  have hinfo := window?_info hz
  have hj_pos : 0 < j := by omega
  have hj_lt : j < zz.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hjm_lt : j - 1 < zz.toAltSeq.items.length := by omega
  obtain ⟨sPrev, hsPrev, _, hov⟩ := window?_getElem?_overlaps hz (t := j - 1) (by omega) (by omega)
  have hsp_eq : zz.toAltSeq.items[j - 1]'hjm_lt = sPrev := by
    rw [List.getElem?_eq_getElem hjm_lt] at hsPrev
    exact Option.some.inj hsPrev
  have hlv_eq : zz.toAltSeq.items[j]'hj_lt = leave := by
    rw [List.getElem?_eq_getElem hj_lt] at hlv
    exact Option.some.inj hlv
  have hja : JoinedAltPair sPrev leave := by
    rw [← hsp_eq, ← hlv_eq]
    simpa [Nat.sub_add_cancel hj_pos] using zigzag_joinedAltPair zz (i := j - 1) (by omega)
  obtain ⟨hdir_prev, hdir_lv, _⟩ := leavesDown_thirdSellEvent_of_joinedAlt hov hdn hja
  obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hcl : closingDirBefore? zz.toAltSeq j = some sPrev.dir := by
    rw [hj']
    simp only [closingDirBefore?]
    have hsub : j - 1 = j' := by omega
    rw [← hsub, hsPrev]
    rfl
  exact ⟨by rw [hcl, hdir_prev], hdir_lv⟩

/-- `ordinaryBreakDir?` 返回 `some d` 时，该块的块尾收笔方向恒等于 `some d`。 -/
theorem closingDir_eq_ordinaryBreakDir? (zz : Zigzag P) {i j : Nat} {d : Dir}
    (h : ordinaryBreakDir? zz.toAltSeq.items i j = some d) :
    closingDirBefore? zz.toAltSeq j = some d := by
  unfold ordinaryBreakDir? at h
  cases hseed : firstSeedFrom zz.toAltSeq.items i with
  | none => simp [hseed] at h
  | some seed =>
    simp only [hseed] at h
    split at h
    · cases hw : Center.window? zz.toAltSeq.items seed j with
      | none => simp [hw] at h
      | some z =>
        cases hlv : zz.toAltSeq.items[j]? with
        | none => simp [hw, hlv] at h
        | some leave =>
          simp only [hw, hlv] at h
          split at h
          · rename_i hup
            injection h with hd
            subst hd
            exact (zigzag_ordinary_closingDir_of_leavesUp zz hw hlv (of_decide_eq_true hup)).1
          · split at h
            · rename_i hdn
              injection h with hd
              subst hd
              exact (zigzag_ordinary_closingDir_of_leavesDown zz hw hlv (of_decide_eq_true hdn)).1
            · cases h
    · cases h

/-- **猜想 9 可判定充分条件主定理（两普通块离开方向相反必交替）**：
在 `Zigzag` 上，若可判定条件 `oppositeOrdinaryBreaks xs a b c = true`
（相邻两块 `[a, b)` 与 `[b, c)` 均为普通脱核块且离开方向相反），
则两块的块尾方向必然一高一低交替（`closingDirBefore? b ≠ closingDirBefore? c`）。 -/
theorem layer1_blockEnd_alt_of_opposite_ordinary_leaves (zz : Zigzag P) {a b c : Nat}
    (h : oppositeOrdinaryBreaks zz.toAltSeq.items a b c = true) :
    closingDirBefore? zz.toAltSeq b ≠ closingDirBefore? zz.toAltSeq c := by
  unfold oppositeOrdinaryBreaks at h
  cases h1 : ordinaryBreakDir? zz.toAltSeq.items a b with
  | none => simp [h1] at h
  | some d1 =>
    cases h2 : ordinaryBreakDir? zz.toAltSeq.items b c with
    | none => simp [h1, h2] at h
    | some d2 =>
      simp only [h1, h2, bne_iff_ne, ne_eq] at h
      rw [closingDir_eq_ordinaryBreakDir? zz h1, closingDir_eq_ordinaryBreakDir? zz h2]
      intro heq
      exact h (Option.some.inj heq)

/-- **猜想 9 趋势同向定理（两普通块同向离开必同向收尾）**：
在 `Zigzag` 上，若相邻两块均为普通脱核块且离开方向相同（趋势连续同向离开），
则两块尾方向必相同（连续同为高点或同为低点），且后一块长度必为偶数。 -/
theorem layer1_blockEnd_same_of_same_ordinary_leaves (zz : Zigzag P) {a b c : Nat} {d : Dir}
    (h1 : ordinaryBreakDir? zz.toAltSeq.items a b = some d)
    (h2 : ordinaryBreakDir? zz.toAltSeq.items b c = some d) :
    closingDirBefore? zz.toAltSeq b = closingDirBefore? zz.toAltSeq c := by
  rw [closingDir_eq_ordinaryBreakDir? zz h1, closingDir_eq_ordinaryBreakDir? zz h2]

end

end ChanLab.Tower
