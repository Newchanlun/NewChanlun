module

public import ChanLab.Proved.Signal.SignalGapBound
public import ChanLab.Proved.Tower.RewriteDynamics
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import ChanLab.Proved.Tower.LiveTail

/-!
# S3：单个中枢生存期内确认版震荡买卖点次数的最小上界（#2634 猜想第三批己）

在默认九段规则 `R := carryNineRule CarryNineParams.default` 与 `.maxExt` 中枢口径下，
对任意线性序价格空间 `[LinearOrder P]` 与任意共端交替段列 `zz : Zigzag P`，本模块证明：

1. **一般性无相邻计数引理**：对任意分解 `d`（无需 `AltSeq` 或 `EndAtExtremes`），
   `isConfirmedOscillationBuy d`（以及 `isConfirmedOscillationSell d`）不可能在相邻两个切点
   `c` 与 `c + 1` 同时为真，且同一切点处买点与卖点互斥；因此任意长度为 `m` 的连续切点区间内，
   确认版震荡买点与卖点各自至多出现 `(m + 1) / 2` 次，合计至多 `m` 次。
2. **中枢覆盖生存期 `[z.start + 1, z.stop]` 内归属该中枢的最小上界 = 4**：
   由 `carry_maxExt_center_len_le_nine` 知每个已登记中枢满足 `z.stop ≤ z.start + 9`，
   而仅 `c ≥ z.start + 3` 时才可能归属 `z`，故有效切点落在至多 7 个连续位置 `[z.start + 3, z.stop]` 内：
   - 确认版震荡买点至多 **4** 次（`carry_maxExt_oscBuyCountInCover_le_four`）；
   - 确认版震荡卖点至多 **4** 次（`carry_maxExt_oscSellCountInCover_le_four`）；
   - 买卖合计至多 **7** 次（`carry_maxExt_oscTotalCountInCover_le_seven`）。
3. **中枢完整归属生存期 `{c | d.recent 0 c = some z}` 的最小上界 = 5**：
   在 `z.stop` 之后、下个中枢成核前，由 `zigzag_seed_within_one` 知只要 `z.stop + 4 ≤ xs.length`，
   必在 `z.stop` 或 `z.stop + 1` 处登记下一个中枢 `z'`，从而 `c ≥ z.stop + 4` 时 `d.recent 0 c ≠ some z`。
   故归属 `z` 的全部确认版震荡买点（及卖点）落在至多 10 个连续位置 `[z.start + 3, z.stop + 3]` 内：
   - 买点至多 **5** 次（`carry_maxExt_oscBuyCountAttributed_le_five`）；
   - 卖点至多 **5** 次（`carry_maxExt_oscSellCountAttributed_le_five`）。
4. **紧界可达见证（内核判例）**：
   - 10 段折线 `oscBuyFourWitness10 = [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]` 在覆盖生存期内达到买 4、卖 3、合计 7；
   - 10 段镜像 `oscSellFourWitness10 = [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]` 达到卖 4、买 3、合计 7；
   - 12 段折线 `oscBuyFiveAttrWitness12` / `oscSellFiveAttrWitness12` 在归属生存期内分别达到买 5 与卖 5。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Path Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws
open ChanLab.Tower

universe u

@[expose] public section

/-- 中枢覆盖生存期内（`z.start + 3 ≤ c ≤ z.stop`）确认版震荡买点的出现次数。 -/
def oscBuyCountInCover {P : Type u} [LinearOrder P] (d : Decomposition P) (z : Center P) : Nat :=
  ((List.range (z.stop + 1)).filter
    (fun c => decide (z.start + 3 ≤ c) && isConfirmedOscillationBuy d c)).length

/-- 中枢覆盖生存期内（`z.start + 3 ≤ c ≤ z.stop`）确认版震荡卖点的出现次数。 -/
def oscSellCountInCover {P : Type u} [LinearOrder P] (d : Decomposition P) (z : Center P) : Nat :=
  ((List.range (z.stop + 1)).filter
    (fun c => decide (z.start + 3 ≤ c) && isConfirmedOscillationSell d c)).length

/-- 中枢完整归属生存期内（`d.recent d.origin c = some z`）确认版震荡买点的出现次数。 -/
def oscBuyCountAttributed {P : Type u} [LinearOrder P] (d : Decomposition P) (z : Center P) : Nat :=
  ((List.range (d.steps.length + 1)).filter
    (fun c => decide (d.recent d.origin c = some z) && isConfirmedOscillationBuy d c)).length

/-- 中枢完整归属生存期内（`d.recent d.origin c = some z`）确认版震荡卖点的出现次数。 -/
def oscSellCountAttributed {P : Type u} [LinearOrder P] (d : Decomposition P) (z : Center P) : Nat :=
  ((List.range (d.steps.length + 1)).filter
    (fun c => decide (d.recent d.origin c = some z) && isConfirmedOscillationSell d c)).length

/-- 10 段达到覆盖生存期买点上界 4（买 4、卖 3、合计 7）的内核见证折线。 -/
def oscBuyFourWitness10 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], by decide +kernel⟩, by decide +kernel⟩

/-- 10 段达到覆盖生存期卖点上界 4（卖 4、买 3、合计 7）的内核见证折线。 -/
def oscSellFourWitness10 : Zigzag Nat :=
  ⟨⟨prices [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], by decide +kernel⟩, by decide +kernel⟩

/-- 12 段达到归属生存期买点上界 5 的内核见证折线。 -/
def oscBuyFiveAttrWitness12 : Zigzag Nat :=
  ⟨⟨prices [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1], by decide +kernel⟩, by decide +kernel⟩

/-- 12 段达到归属生存期卖点上界 5 的内核见证折线。 -/
def oscSellFiveAttrWitness12 : Zigzag Nat :=
  ⟨⟨prices [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], by decide +kernel⟩, by decide +kernel⟩

end

public section

variable {P : Type u} [LinearOrder P]

/-! ## 一、一般性无相邻与互斥计数引理 -/

/-- 相邻两个切点不可能同时触发确认版震荡买点（无需 `AltSeq`，直接由 `d.steps[c]` 方向矛盾推出）。 -/
theorem confirmedOscBuy_no_adjacent (d : Decomposition P) (c : Nat)
    (h1 : isConfirmedOscillationBuy d c = true) :
    isConfirmedOscillationBuy d (c + 1) = false := by
  cases h2 : isConfirmedOscillationBuy d (c + 1) with
  | false => rfl
  | true =>
    exfalso
    unfold isConfirmedOscillationBuy isOscillationBuy oscillationPoint at h1 h2
    simp only [Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at h1 h2
    obtain ⟨_, s1, hs1, hup⟩ := h1
    obtain ⟨⟨_, hmatch2⟩, _⟩ := h2
    simp only [Nat.add_sub_cancel] at hmatch2
    cases hrec : d.recent d.origin (c + 1) with
    | none => rw [hrec] at hmatch2; cases hmatch2
    | some z =>
      rw [hrec, hs1] at hmatch2
      cases hp : d.prices? c with
      | none => rw [hp] at hmatch2; cases hmatch2
      | some pr =>
        rw [hp] at hmatch2
        simp only [Bool.and_eq_true, Dir.flip] at hmatch2
        have hdir := (of_decide_eq_true hmatch2.1).1
        rw [hup] at hdir
        cases hdir

/-- 相邻两个切点不可能同时触发确认版震荡卖点（无需 `AltSeq`）。 -/
theorem confirmedOscSell_no_adjacent (d : Decomposition P) (c : Nat)
    (h1 : isConfirmedOscillationSell d c = true) :
    isConfirmedOscillationSell d (c + 1) = false := by
  cases h2 : isConfirmedOscillationSell d (c + 1) with
  | false => rfl
  | true =>
    exfalso
    unfold isConfirmedOscillationSell isOscillationSell oscillationPoint at h1 h2
    simp only [Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at h1 h2
    obtain ⟨_, s1, hs1, hdn⟩ := h1
    obtain ⟨⟨_, hmatch2⟩, _⟩ := h2
    simp only [Nat.add_sub_cancel] at hmatch2
    cases hrec : d.recent d.origin (c + 1) with
    | none => rw [hrec] at hmatch2; cases hmatch2
    | some z =>
      rw [hrec, hs1] at hmatch2
      cases hp : d.prices? c with
      | none => rw [hp] at hmatch2; cases hmatch2
      | some pr =>
        rw [hp] at hmatch2
        simp only [Bool.and_eq_true, Dir.flip] at hmatch2
        have hdir := (of_decide_eq_true hmatch2.1).1
        rw [hdn] at hdir
        cases hdir

/-- 同一切点不可能同时为确认版震荡买点与卖点。 -/
theorem confirmedOscBuy_sell_disjoint (d : Decomposition P) (c : Nat)
    (hb : isConfirmedOscillationBuy d c = true) :
    isConfirmedOscillationSell d c = false := by
  cases hs : isConfirmedOscillationSell d c with
  | false => rfl
  | true =>
    exfalso
    unfold isConfirmedOscillationBuy at hb
    unfold isConfirmedOscillationSell at hs
    simp only [Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at hb hs
    obtain ⟨_, s1, hget1, hup⟩ := hb
    obtain ⟨_, s2, hget2, hdn⟩ := hs
    rw [hget1] at hget2
    injection hget2 with heq
    rw [heq, hdn] at hup
    cases hup

theorem range_map_add_two (a : Nat) :
    ∀ m : Nat, (List.range (m + 2)).map (a + ·) =
      a :: (a + 1) :: ((List.range m).map (a + 2 + ·))
  | 0 => by simp [List.range_succ]
  | m + 1 => by
    rw [List.range_succ, List.map_append, range_map_add_two a m]
    rw [List.range_succ, List.map_append]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.cons.injEq, true_and]
    congr 2
    omega

/-- 辅助引理：若布尔谓词 `p : Nat → Bool` 不在任意相邻两数同时为真，
则其在长度为 `m` 的连续自然数区间 `[a, a + m)` 上至多成立 `(m + 1) / 2` 次。 -/
theorem no_adj_filter_range_le (p : Nat → Bool)
    (hnoadj : ∀ c, p c = true → p (c + 1) = false) :
    ∀ (m a : Nat), (((List.range m).map (a + ·)).filter p).length ≤ (m + 1) / 2
  | 0, _ => by simp
  | 1, a => by
    have h1 : (List.range 1).map (a + ·) = [a] := by simp
    rw [h1]
    cases hpa : p a <;> simp [hpa]
  | m + 2, a => by
    rw [range_map_add_two a m]
    have ih := no_adj_filter_range_le p hnoadj m (a + 2)
    cases hpa : p a with
    | false =>
      cases hpa1 : p (a + 1) with
      | false =>
        simp only [List.filter_cons, hpa, hpa1, Bool.false_eq_true, ↓reduceIte]
        omega
      | true =>
        simp only [List.filter_cons, hpa, hpa1, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
    | true =>
      have hpa1 := hnoadj a hpa
      simp only [List.filter_cons, hpa, hpa1, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega

/-- 辅助引理：`range hi` 上满足 `lo ≤ c` 的元素列表恰为 `[lo, hi)` 的映射。 -/
theorem filter_range_ge_eq (lo hi : Nat) :
    (List.range hi).filter (fun c => decide (lo ≤ c)) =
      (List.range (hi - lo)).map (lo + ·) := by
  induction hi with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hle : lo ≤ k
    · have hsub : k + 1 - lo = (k - lo) + 1 := by omega
      rw [hsub, List.range_succ, List.map_append, ← ih]
      simp [hle, show lo + (k - lo) = k by omega]
    · have hsub1 : k + 1 - lo = 0 := by omega
      have hsub2 : k - lo = 0 := by omega
      rw [hsub1, List.range_zero, List.map_nil]
      rw [hsub2, List.range_zero, List.map_nil] at ih
      rw [ih]
      simp [hle]

/-- 辅助引理：`range hi` 上同时满足 `lo ≤ c` 与 `p c` 的元素个数等于 `[lo, hi)` 上 `p` 的计数。 -/
theorem filter_range_ge_eq_map (p : Nat → Bool) (lo hi : Nat) :
    ((List.range hi).filter (fun c => decide (lo ≤ c) && p c)).length =
      (((List.range (hi - lo)).map (lo + ·)).filter p).length := by
  have h1 : (List.range hi).filter (fun c => decide (lo ≤ c) && p c) =
      ((List.range hi).filter (fun c => decide (lo ≤ c))).filter p := by
    rw [List.filter_filter]
    congr 1; funext c; rw [Bool.and_comm]
  rw [h1, filter_range_ge_eq]

/-- 辅助引理：若互斥谓词 `p q` 满足 `p c = true → q c = false`，则两者过滤长度之和不超过原表长。 -/
theorem filter_disjoint_sum_le {α : Type _} (l : List α) (p q : α → Bool)
    (hdisj : ∀ x, p x = true → q x = false) :
    (l.filter p).length + (l.filter q).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hpa : p a with
    | true =>
      have hqa := hdisj a hpa
      simp only [List.filter_cons, hpa, hqa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    | false =>
      cases hqa : q a with
      | true =>
        simp only [List.filter_cons, hpa, hqa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      | false =>
        simp only [List.filter_cons, hpa, hqa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega

/-- 辅助引理：单调过滤计数（`range n1` 下满足 `p` 者均落入 `range n2` 且满足 `q`）。 -/
theorem filter_range_subset_length_le (n1 n2 : Nat) (p q : Nat → Bool)
    (h : ∀ c, c < n1 → p c = true → c < n2 ∧ q c = true) :
    ((List.range n1).filter p).length ≤ ((List.range n2).filter q).length := by
  have hpoint : ∀ (m : Nat) (f g : Nat → Bool),
      (∀ c, c < m → f c = true → g c = true) →
      ((List.range m).filter f).length ≤ ((List.range m).filter g).length := by
    intro m
    induction m with
    | zero => intro _ _ _; simp
    | succ k ih =>
      intro f g hfg
      rw [List.range_succ, List.filter_append, List.filter_append,
        List.length_append, List.length_append]
      have hrec := ih f g (fun c hc hf => hfg c (by omega) hf)
      cases hfk : f k with
      | false => simp [List.filter_cons, hfk]; omega
      | true =>
        have hgk := hfg k (by omega) hfk
        simp [hfk, hgk]; omega
  have hpad : ∀ (n m : Nat) (f : Nat → Bool), n ≤ m →
      ((List.range n).filter f).length =
        ((List.range m).filter (fun c => decide (c < n) && f c)).length := by
    intro n m f hnm
    induction m with
    | zero =>
      have hn0 : n = 0 := by omega
      subst hn0; simp
    | succ k ih =>
      by_cases hnk : n ≤ k
      · rw [List.range_succ, List.filter_append, List.length_append, ← ih hnk]
        have hnot : ¬ (k < n) := by omega
        simp [hnot]
      · have heq : n = k + 1 := by omega
        subst heq
        have hcong : (List.range (k + 1)).filter f =
            (List.range (k + 1)).filter (fun c => decide (c < k + 1) && f c) := by
          apply List.filter_congr
          intro x hx
          rw [List.mem_range] at hx
          simp [hx]
        rw [hcong]
  set M := max n1 n2
  rw [hpad n1 M p (Nat.le_max_left _ _), hpad n2 M q (Nat.le_max_right _ _)]
  apply hpoint M
  intro c _ hpc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpc ⊢
  exact h c hpc.1 hpc.2

/-! ## 二、S3 主定理：覆盖生存期上界 4（买）、4（卖）、7（合计） -/

/-- **S3 主定理（覆盖生存期买点上界 = 4）**：
在默认九段规则 `R`、`.maxExt` 口径、任意 `Zigzag P` 与任意观察起点 `origin` 下，
账本中任意中枢 `z` 的覆盖生存期 `[z.start + 3, z.stop]` 内确认版震荡买点至多出现 **4** 次。 -/
theorem carry_maxExt_oscBuyCountInCover_le_four (zz : Zigzag P) (origin : Nat)
    (d : Decomposition P)
    (hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) origin zz.toAltSeq.items = some d)
    (z : Center P) (hz : z ∈ d.ledger.centers) :
    oscBuyCountInCover d z ≤ 4 := by
  have hlen9 := carry_maxExt_center_len_le_nine zz origin d hd z hz
  unfold oscBuyCountInCover
  rw [filter_range_ge_eq_map]
  have hcnt := no_adj_filter_range_le (isConfirmedOscillationBuy d)
    (confirmedOscBuy_no_adjacent d) (z.stop + 1 - (z.start + 3)) (z.start + 3)
  have hm : z.stop + 1 - (z.start + 3) ≤ 7 := by omega
  omega

/-- **S3 主定理（覆盖生存期卖点上界 = 4）**：
同上条件下，中枢覆盖生存期内确认版震荡卖点至多出现 **4** 次。 -/
theorem carry_maxExt_oscSellCountInCover_le_four (zz : Zigzag P) (origin : Nat)
    (d : Decomposition P)
    (hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) origin zz.toAltSeq.items = some d)
    (z : Center P) (hz : z ∈ d.ledger.centers) :
    oscSellCountInCover d z ≤ 4 := by
  have hlen9 := carry_maxExt_center_len_le_nine zz origin d hd z hz
  unfold oscSellCountInCover
  rw [filter_range_ge_eq_map]
  have hcnt := no_adj_filter_range_le (isConfirmedOscillationSell d)
    (confirmedOscSell_no_adjacent d) (z.stop + 1 - (z.start + 3)) (z.start + 3)
  have hm : z.stop + 1 - (z.start + 3) ≤ 7 := by omega
  omega

/-- **S3 主定理（覆盖生存期买卖合计上界 = 7）**：
同上条件下，中枢覆盖生存期内确认版震荡买点与卖点合计至多出现 **7** 次。 -/
theorem carry_maxExt_oscTotalCountInCover_le_seven (zz : Zigzag P) (origin : Nat)
    (d : Decomposition P)
    (hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) origin zz.toAltSeq.items = some d)
    (z : Center P) (hz : z ∈ d.ledger.centers) :
    oscBuyCountInCover d z + oscSellCountInCover d z ≤ 7 := by
  have hlen9 := carry_maxExt_center_len_le_nine zz origin d hd z hz
  unfold oscBuyCountInCover oscSellCountInCover
  rw [filter_range_ge_eq_map, filter_range_ge_eq_map]
  have hsum := filter_disjoint_sum_le
    ((List.range (z.stop + 1 - (z.start + 3))).map (z.start + 3 + ·))
    (isConfirmedOscillationBuy d) (isConfirmedOscillationSell d)
    (confirmedOscBuy_sell_disjoint d)
  simp only [List.length_map, List.length_range] at hsum
  omega

/-! ## 三、S3 延伸定理：归属生存期上界 5（买）、5（卖） -/

/-- 辅助引理：若 `c` 是 `d.recent origin c = some z` 的切点，则 `z.start + 3 ≤ c`。 -/
theorem recent_ge_start_add_three (d : Decomposition P) (origin c : Nat) (z : Center P)
    (hrec : d.recent origin c = some z) :
    origin ≤ z.start ∧ z.start + 3 ≤ c := by
  unfold Decomposition.recent at hrec
  have hmem := List.mem_of_getLast? hrec
  rw [List.mem_filter] at hmem
  simpa using hmem.2

/-- 辅助引理：若存在账本中枢 `z'` 严格晚于 `z`（`z.stop ≤ z'.start`）且满足 `z'.start + 3 ≤ c`，
则 `d.recent 0 c ≠ some z`。 -/
theorem recent_ne_of_later_center (d : Decomposition P) (c : Nat) {z z' : Center P}
    (hz' : z' ∈ d.ledger.centers) (hord : z.stop ≤ z'.start) (hc : z'.start + 3 ≤ c) :
    d.recent 0 c ≠ some z := by
  intro hrec
  have hpair := d.ledger.chronological
  have hfilt : (d.ledger.centers.filter (fun w => decide (0 ≤ w.start ∧ w.start + 3 ≤ c))).Pairwise
      (fun a b => a.stop ≤ b.start) := hpair.filter _
  have hmem_z' : z' ∈ d.ledger.centers.filter (fun w => decide (0 ≤ w.start ∧ w.start + 3 ≤ c)) := by
    rw [List.mem_filter]
    exact ⟨hz', by simp [hc]⟩
  unfold Decomposition.recent at hrec
  obtain ⟨init, hinit⟩ := List.getLast?_eq_some_iff.mp hrec
  rw [hinit] at hfilt hmem_z'
  have hmem_cases := List.mem_append.mp hmem_z'
  rcases hmem_cases with hin | hlast
  · have hrel := (List.pairwise_append.mp hfilt).2.2 z' hin z (List.mem_singleton_self z)
    have hst : z.start + 3 ≤ z.stop := by simp [Center.stop, Center.cover]
    have hst' : z'.start + 3 ≤ z'.stop := by simp [Center.stop, Center.cover]
    omega
  · have heq := List.mem_singleton.mp hlast
    subst heq
    have hst' : z'.start + 3 ≤ z'.stop := by simp [Center.stop, Center.cover]
    omega

theorem greedyCenters_eq_cons {xs : List (Seg P)} {pos hi s : Nat} {z0 : Center P}
    (hf : firstSeedIn xs pos hi = some s)
    (hw : Center.window? xs s (centerStop .maxExt xs s hi) = some z0)
    (hlt : pos < centerStop .maxExt xs s hi) :
    greedyCenters .maxExt xs pos hi =
      z0 :: greedyCenters .maxExt xs (centerStop .maxExt xs s hi) hi := by
  rw [greedyCenters]
  split
  · rename_i hnone; rw [hf] at hnone; cases hnone
  · rename_i s' hs'
    rw [hf] at hs'; injection hs' with hs_eq; subst hs_eq
    dsimp only
    split
    · rename_i hwn; rw [hw] at hwn; cases hwn
    · rename_i z0' hz0'
      rw [hw] at hz0'; injection hz0' with hz_eq; subst hz_eq
      simp only [hlt, ↓reduceDIte]

/-- 辅助引理：若区间 `[pos, hi)` 内存在最早可成核点 `s`，则 `greedyCenters .maxExt xs pos hi` 的首枢起点恰为 `s`。 -/
theorem greedyCenters_head_start_of_firstSeedIn {xs : List (Seg P)} {pos hi s : Nat}
    (hhi : hi ≤ xs.length) (hf : firstSeedIn xs pos hi = some s) :
    ∃ z' ∈ greedyCenters .maxExt xs pos hi, z'.start = s := by
  have hinfo := firstSeedIn_some_info hf
  have h3 : s + 3 ≤ min hi (s + extRun xs s) := by
    have he3 : 3 ≤ extRun xs s := by
      have hw3 := (canSeedCenter_iff_window3 xs s).mp hinfo.2.2.1
      exact (extRun_ge_iff_window?_isSome (xs := xs) (s := s) (k := 3) (le_refl 3)).mpr hw3
    omega
  have hw := window?_of_extRun_range hinfo.2.2.1 h3 (Nat.min_le_right _ _)
    (Nat.le_trans (Nat.min_le_left _ _) hhi)
  obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.mp hw
  have hstart : z'.start = s := (window?_info hz').1
  have hcs_eq : centerStop .maxExt xs s hi = min hi (s + extRun xs s) := rfl
  have hlt : pos < centerStop .maxExt xs s hi := by rw [hcs_eq]; omega
  have heq := greedyCenters_eq_cons hf (by rw [hcs_eq]; exact hz') hlt
  exact ⟨z', by rw [heq]; exact List.mem_cons_self, hstart⟩

/-- 辅助引理：若 `pos + 3 ≤ hi ≤ xs.length` 且 `s ∈ [pos, hi - 3]` 可成核，
则 `greedyCenters .maxExt xs pos hi` 含一个起点 `≤ s` 且 `≥ pos` 的中枢。 -/
theorem greedyCenters_exists_start_le {xs : List (Seg P)} {pos hi s : Nat}
    (hhi : hi ≤ xs.length) (hlo : pos ≤ s) (hs3 : s + 3 ≤ hi) (hcs : CanSeedCenter xs s = true) :
    ∃ z' ∈ greedyCenters .maxExt xs pos hi, pos ≤ z'.start ∧ z'.start ≤ s := by
  have hf_isSome : (firstSeedIn xs pos hi).isSome = true := by
    unfold firstSeedIn
    have hle : pos + 3 ≤ hi := by omega
    simp only [hle, ↓reduceIte, List.find?_isSome, List.mem_map, List.mem_range]
    exact ⟨s, ⟨s - pos, by omega, by omega⟩, hcs⟩
  obtain ⟨s0, hs0⟩ := Option.isSome_iff_exists.mp hf_isSome
  have hinfo := firstSeedIn_some_info hs0
  obtain ⟨z', hz'_mem, hz'_st⟩ := greedyCenters_head_start_of_firstSeedIn hhi hs0
  refine ⟨z', hz'_mem, by omega, ?_⟩
  by_contra hgt
  have hlt : s < s0 := by omega
  have hf := hinfo.2.2.2 s hlo hlt
  rw [hcs] at hf
  cases hf

/-- 辅助引理：`greedyCenters .maxExt` 产出的中枢若在 `[pos, hi)` 内早停，
则紧随其后的尾部正是 `greedyCenters .maxExt xs z.stop hi`。 -/
theorem greedyCenters_suffix_from_stop {xs : List (Seg P)} :
    ∀ (pos hi : Nat) (z : Center P),
      z ∈ greedyCenters .maxExt xs pos hi →
      ∀ z' ∈ greedyCenters .maxExt xs z.stop hi, z' ∈ greedyCenters .maxExt xs pos hi := by
  intro pos hi
  induction hfuel : hi - pos using Nat.strong_induction_on generalizing pos with
  | ind d ih =>
    intro z hz z' hz'
    cases hf : firstSeedIn xs pos hi with
    | none =>
      rw [greedyCenters] at hz
      split at hz
      · cases hz
      · rename_i s hs; rw [hf] at hs; cases hs
    | some s =>
      cases hw : Center.window? xs s (centerStop .maxExt xs s hi) with
      | none =>
        rw [greedyCenters] at hz
        split at hz
        · cases hz
        · rename_i s' hs'
          rw [hf] at hs'; injection hs' with hs_eq; subst hs_eq
          dsimp only at hz
          split at hz
          · cases hz
          · rename_i z0 hz0; rw [hw] at hz0; cases hz0
      | some z0 =>
        by_cases hlt : pos < centerStop .maxExt xs s hi
        · have heq := greedyCenters_eq_cons hf hw hlt
          rw [heq] at hz ⊢
          rcases List.mem_cons.mp hz with rfl | hz_tail
          · have hst0 : z.stop = centerStop .maxExt xs s hi := (window?_info hw).2.1
            rw [hst0] at hz'
            exact List.mem_cons_of_mem z hz'
          · have hle_hi : centerStop .maxExt xs s hi ≤ hi := Nat.min_le_left _ _
            have hlt_fuel : hi - centerStop .maxExt xs s hi < d := by omega
            exact List.mem_cons_of_mem z0 (ih (hi - centerStop .maxExt xs s hi) hlt_fuel
              (centerStop .maxExt xs s hi) rfl z hz_tail z' hz')
        · rw [greedyCenters] at hz
          split at hz
          · cases hz
          · rename_i s' hs'
            rw [hf] at hs'; injection hs' with hs_eq; subst hs_eq
            dsimp only at hz
            split at hz
            · cases hz
            · rename_i z0' hz0'
              rw [hw] at hz0'; injection hz0' with hz_eq; subst hz_eq
              simp only [hlt, ↓reduceDIte] at hz
              cases hz

theorem firstSeedIn_of_firstSeedFrom {xs : List (Seg P)} {pos hi seed : Nat}
    (hf : firstSeedFrom xs pos = some seed) (h3 : seed + 3 ≤ hi) :
    firstSeedIn xs pos hi = some seed := by
  have hp := firstSeedFrom_props hf
  have hcs : CanSeedCenter xs seed = true := (canSeedCenter_iff_window3 xs seed).mpr hp.2.2.1
  cases h : firstSeedIn xs pos hi with
  | none =>
    have hno := firstSeedIn_none_iff xs pos hi h seed hp.1 h3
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

theorem destroyed_break_seg {xs : List (Seg P)} {z : Center P}
    (hdes : z.destroyed xs = true) :
    ∃ lv, xs[z.stop]? = some lv ∧ ¬ z.extendsWith lv := by
  unfold Center.destroyed at hdes
  simp only [Bool.or_eq_true, Option.isSome_iff_exists] at hdes
  rcases hdes with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hth := (departureIndex?_eq_some_iff z .up xs k).mp hk
    have hsh := ((thirdAt_iff z .up xs k).mp hth).2.1
    obtain ⟨_, lv, bk, hlv, hbk, hpos, hev⟩ := (thirdShapeAt_up_iff z xs k).mp hsh
    rcases hpos with h1 | ⟨h2, hup⟩
    · exact ⟨bk, by rw [← h1]; exact hbk, (not_extendsWith_iff_leaves z bk).mpr (Or.inl hev.2.2)⟩
    · exact ⟨lv, by rw [← h2]; exact hlv, (not_extendsWith_iff_leaves z lv).mpr (Or.inl hup)⟩
  · have hth := (departureIndex?_eq_some_iff z .down xs k).mp hk
    have hsh := ((thirdAt_iff z .down xs k).mp hth).2.1
    obtain ⟨_, lv, bk, hlv, hbk, hpos, hev⟩ := (thirdShapeAt_down_iff z xs k).mp hsh
    rcases hpos with h1 | ⟨h2, hdn⟩
    · exact ⟨bk, by rw [← h1]; exact hbk, (not_extendsWith_iff_leaves z bk).mpr (Or.inr hev.2.2)⟩
    · exact ⟨lv, by rw [← h2]; exact hlv, (not_extendsWith_iff_leaves z lv).mpr (Or.inr hdn)⟩

/-- 辅助引理：在 `decompAtDepth0? .maxExt R 0 zz.toAltSeq.items = some d` 下，
若 `z ∈ d.ledger.centers` 且 `z.stop + 4 ≤ d.steps.length`，
则账本中必存在后继中枢 `z' ∈ d.ledger.centers` 满足 `z.stop ≤ z'.start ∧ z'.start ≤ z.stop + 1`。 -/
theorem carry_maxExt_exists_next_center_within_one (zz : Zigzag P)
    (d : Decomposition P)
    (hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items = some d)
    (z : Center P) (hz : z ∈ d.ledger.centers) (hlen : z.stop + 4 ≤ d.steps.length) :
    ∃ z' ∈ d.ledger.centers, z.stop ≤ z'.start ∧ z'.start ≤ z.stop + 1 := by
  unfold decompAtDepth0? at hd
  dsimp only at hd
  cases hcert : certifyStage .maxExt (carryNineRule CarryNineParams.default) 0 0 zz.toAltSeq.items
      (0 :: walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0) with
  | none => rw [hcert] at hd; cases hd
  | some L =>
    rw [hcert] at hd
    simp only [Option.some.injEq] at hd
    subst hd
    unfold certifyStage at hcert
    split at hcert
    · split at hcert
      · rename_i hValid
        split at hcert
        · rename_i hLegal
          simp only [Option.some.injEq] at hcert
          subst hcert
          set xs := zz.toAltSeq.items
          set marks := 0 :: walkRow (carryNineRule CarryNineParams.default) 0 xs [] 0
          have hlen_xs : z.stop + 4 ≤ xs.length := hlen
          obtain ⟨s, hs_seed, hs_cases⟩ := zigzag_seed_within_one zz hlen_xs
          have hs_can : CanSeedCenter xs s = true := by
            have hw3 := (firstSeedFrom_props hs_seed).2.2.1
            exact (canSeedCenter_iff_window3 xs s).mpr hw3
          have hs_le : s ≤ z.stop + 1 := by rcases hs_cases with rfl | rfl <;> omega
          have hs_ge : z.stop ≤ s := by rcases hs_cases with rfl | rfl <;> omega
          have hmem_fin : ∀ (ps : List (Nat × Nat))
              (hps : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 ≤ xs.length)
              (x : Finished xs),
              x ∈ mkFinishedList .maxExt xs ps hps →
              (x.first, x.stop) ∈ ps ∧ x.centers = greedyCenters .maxExt xs x.first x.stop := by
            intro ps
            induction ps with
            | nil => intro _ x hx; simp [mkFinishedList] at hx
            | cons p rest ih =>
              intro hps x hx
              rcases p with ⟨pa, pb⟩
              simp only [mkFinishedList, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact ⟨List.mem_cons_self, rfl⟩
              · obtain ⟨hm, hc⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) x hx'
                exact ⟨List.mem_cons_of_mem _ hm, hc⟩
          have hfin_of_pair : ∀ (ps : List (Nat × Nat))
              (hps : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 ≤ xs.length)
              (p : Nat × Nat),
              p ∈ ps →
              ∃ x ∈ mkFinishedList .maxExt xs ps hps,
                x.first = p.1 ∧ x.stop = p.2 ∧ x.centers = greedyCenters .maxExt xs p.1 p.2 := by
            intro ps
            induction ps with
            | nil => intro _ _ hp; cases hp
            | cons q rest ih =>
              intro hps p hp
              rcases q with ⟨qa, qb⟩
              simp only [List.mem_cons] at hp
              rcases hp with rfl | hp'
              · exact ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩
              · obtain ⟨x, hx, h1, h2, h3⟩ := ih (fun r hr => hps r (List.mem_cons_of_mem _ hr)) p hp'
                exact ⟨x, List.mem_cons_of_mem _ hx, h1, h2, h3⟩
          dsimp only at hz ⊢
          rw [List.mem_append] at hz
          rcases hz with hcomp | htail
          · rw [List.mem_flatMap] at hcomp
            obtain ⟨b, hb_mem, hz_b⟩ := hcomp
            obtain ⟨hpair, hcs_eq⟩ := hmem_fin _ _ b hb_mem
            rw [hcs_eq] at hz_b
            have hz_le_b : z.stop ≤ b.stop :=
              ((greedyCenters_spec .maxExt xs b.first b.stop b.bounded.2).1 z hz_b).2.1
            by_cases heq_stop : z.stop = b.stop
            · have hpair' : (b.first, b.stop) ∈ marks.zip marks.tail := hpair
              obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hpair'
              have hlen_zip : (marks.zip marks.tail).length = marks.length - 1 := by
                simp [List.length_zip, List.length_tail]
              have hk_marks : k + 1 < marks.length := by omega
              have hb_stop_eq : marks[k + 1]'hk_marks = b.stop := by
                have h1 := congrArg Prod.snd hget
                simpa [List.getElem_zip, List.getElem_tail] using h1
              by_cases hlast : k + 2 < marks.length
              · set nextCut := marks[k + 2]'hlast
                have hnext_pair : (b.stop, nextCut) ∈ marks.zip marks.tail := by
                  have hlt_z : k + 1 < (marks.zip marks.tail).length := by omega
                  have hmem := List.getElem_mem hlt_z
                  have hval : (marks.zip marks.tail)[k + 1]'hlt_z = (b.stop, nextCut) := by
                    simp [List.getElem_zip, List.getElem_tail, hb_stop_eq, nextCut]
                  rwa [hval] at hmem
                obtain ⟨b2, hb2_mem, _, _, hb2_c⟩ := hfin_of_pair _ _ (b.stop, nextCut) hnext_pair
                have hleg2 := hLegal (((marks.zip marks.tail).zipIdx)[k + 1]'(by rw [List.length_zipIdx]; omega))
                  (List.getElem_mem _)
                simp only [List.getElem_zipIdx] at hleg2
                have hval2 : (marks.zip marks.tail)[k + 1]'(by omega) = (b.stop, nextCut) := by
                  simp [List.getElem_zip, List.getElem_tail, hb_stop_eq, nextCut]
                rw [hval2] at hleg2
                have hrank2 : (carryScore CarryNineParams.default xs (marks.take (k + 1)).reverse b.stop nextCut).isSome = true :=
                  hleg2
                have hs3_next : s + 3 ≤ nextCut := by
                  rw [carryScore_past_indep CarryNineParams.default xs (marks.take (k + 1)).reverse [] b.stop nextCut] at hrank2
                  unfold carryScore at hrank2
                  cases hcls2 : carryClass CarryNineParams.default xs [] b.stop nextCut with
                  | none => rw [hcls2] at hrank2; cases hrank2
                  | some v =>
                    unfold carryClass at hcls2
                    have hcs_b : carrySeed? CarryNineParams.default xs (carryStart CarryNineParams.default b.stop) =
                        firstSeedFrom xs b.stop := by simp [carryStart, CarryNineParams.default, carrySeed?]
                    rw [hcs_b, ← heq_stop, hs_seed] at hcls2
                    simp only [bind, Option.bind] at hcls2
                    by_contra hlt3
                    have hbad : (decide (nextCut > xs.length) || decide (nextCut < s + 3)) = true := by
                      simp [show nextCut < s + 3 by omega]
                    rw [hbad] at hcls2
                    cases hcls2
                have hnext_le : nextCut ≤ xs.length := hValid.2.2 nextCut (List.getElem_mem hlast)
                obtain ⟨z', hz'_g, hz'_ge, hz'_le⟩ := greedyCenters_exists_start_le
                  hnext_le (pos := b.stop) (by omega) hs3_next hs_can
                refine ⟨z', List.mem_append_left _ (List.mem_flatMap.mpr ⟨b2, hb2_mem, by rw [hb2_c]; exact hz'_g⟩),
                  by omega, by omega⟩
              · have hgetlast : marks.getLast (List.cons_ne_nil _ _) = b.stop := by
                  rw [List.getLast_eq_getElem]
                  have heq_idx : marks.length - 1 = k + 1 := by omega
                  simp only [heq_idx, hb_stop_eq]
                obtain ⟨z', hz'_g, hz'_ge, hz'_le⟩ := greedyCenters_exists_start_le
                  (le_refl xs.length) (pos := b.stop) (by omega) (by omega) hs_can
                rw [← hgetlast] at hz'_g
                exact ⟨z', List.mem_append_right _ hz'_g, by omega, by omega⟩
            · have hlt_stop : z.stop < b.stop := by omega
              have hs3_b : s + 3 ≤ b.stop := by
                have hpair' : (b.first, b.stop) ∈ marks.zip marks.tail := hpair
                obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hpair'
                have hleg := hLegal (((marks.zip marks.tail).zipIdx)[k]'(by rw [List.length_zipIdx]; exact hk))
                  (List.getElem_mem _)
                simp only [List.getElem_zipIdx] at hleg
                rw [hget] at hleg
                by_contra hlt_s3
                have hno_seed_after : ∀ t, z.stop ≤ t → t + 3 ≤ b.stop → CanSeedCenter xs t = false := by
                  intro t ht1 ht2
                  have hts : t < s := by omega
                  have hw_none := (firstSeedFrom_props hs_seed).2.2.2 t ht1 hts
                  cases hc : CanSeedCenter xs t with
                  | false => rfl
                  | true =>
                    have hsome := (canSeedCenter_iff_window3 xs t).mp hc
                    rw [hw_none] at hsome; cases hsome
                have hrank : (carryScore CarryNineParams.default xs (marks.take k).reverse b.first b.stop).isSome = true :=
                  hleg
                rw [carryScore_past_indep CarryNineParams.default xs (marks.take k).reverse [] b.first b.stop] at hrank
                have hcls_some : ∃ cls, carryClass CarryNineParams.default xs [] b.first b.stop = some cls := by
                  unfold carryScore at hrank
                  cases hc : carryClass CarryNineParams.default xs [] b.first b.stop with
                  | none => rw [hc] at hrank; cases hrank
                  | some v => exact ⟨v, rfl⟩
                obtain ⟨cls, hcls⟩ := hcls_some
                have hseed_b : ∃ seed, firstSeedFrom xs b.first = some seed ∧ seed + 3 ≤ b.stop := by
                  unfold carryClass at hcls
                  have hcs_bf : carrySeed? CarryNineParams.default xs (carryStart CarryNineParams.default b.first) =
                      firstSeedFrom xs b.first := by simp [carryStart, CarryNineParams.default, carrySeed?]
                  rw [hcs_bf] at hcls
                  simp only [bind, Option.bind] at hcls
                  cases hf : firstSeedFrom xs b.first with
                  | none => rw [hf] at hcls; cases hcls
                  | some sd =>
                    rw [hf] at hcls; dsimp only at hcls
                    by_cases hbad : b.stop > xs.length ∨ b.stop < sd + 3
                    · have : (decide (b.stop > xs.length) || decide (b.stop < sd + 3)) = true := by
                        rcases hbad with h1 | h2
                        · simp [h1]
                        · simp [h2]
                      rw [this] at hcls; cases hcls
                    · exact ⟨sd, rfl, by omega⟩
                obtain ⟨seed, hseed, hseed3⟩ := hseed_b
                have hfsi : firstSeedIn xs b.first b.stop = some seed :=
                  firstSeedIn_of_firstSeedFrom hseed hseed3
                by_cases hext_ge : b.stop ≤ seed + extRun xs seed
                · have hcs_sd := (canSeedCenter_iff_window3 xs seed).mpr (firstSeedFrom_props hseed).2.2.1
                  have hw := window?_of_extRun_range hcs_sd hseed3 hext_ge b.bounded.2
                  obtain ⟨z0, hz0⟩ := Option.isSome_iff_exists.mp hw
                  have hmin : centerStop .maxExt xs seed b.stop = b.stop := Nat.min_eq_left hext_ge
                  have hlt_bf : b.first < centerStop .maxExt xs seed b.stop := by rw [hmin]; exact b.bounded.1
                  have heq_g := greedyCenters_eq_cons hfsi (by rw [hmin]; exact hz0) hlt_bf
                  rw [heq_g, hmin] at hz_b
                  rcases List.mem_cons.mp hz_b with rfl | htail_b
                  · have hst0 := (window?_info hz0).2.1
                    omega
                  · rw [greedyCenters] at htail_b
                    split at htail_b
                    · cases htail_b
                    · rename_i s' hs'
                      have hs'_i := firstSeedIn_some_info hs'
                      omega
                · have hex_lt : seed + extRun xs seed < b.stop := by omega
                  have hetp : earlyTimingPullback xs seed b.stop = true := by
                    unfold carryClass at hcls
                    have hcs_bf : carrySeed? CarryNineParams.default xs (carryStart CarryNineParams.default b.first) =
                        firstSeedFrom xs b.first := by simp [carryStart, CarryNineParams.default, carrySeed?]
                    rw [hcs_bf, hseed] at hcls
                    simp only [bind, Option.bind] at hcls
                    have hok : (decide (b.stop > xs.length) || decide (b.stop < seed + 3)) = false := by
                      have := b.bounded.2; simp; omega
                    rw [hok] at hcls
                    simp only [Bool.false_eq_true, ↓reduceIte] at hcls
                    have hnot9 : (decide (seed + 9 ≤ b.stop) && (Center.window? xs seed (seed + 9)).isSome) = false := by
                      cases h9 : (Center.window? xs seed (seed + 9)).isSome with
                      | false => simp
                      | true =>
                        by_cases hle9 : seed + 9 ≤ b.stop
                        · have he9 : 9 ≤ extRun xs seed :=
                            (extRun_ge_iff_window?_isSome (xs := xs) (s := seed) (k := 9) (by omega)).mpr h9
                          have hne9 : (b.stop != seed + 9) = true := by simp; omega
                          simp only [hle9, h9, decide_true, Bool.and_self, ↓reduceIte, hne9] at hcls
                          cases hcls
                        · simp [hle9]
                    rw [hnot9] at hcls
                    simp only [Bool.false_eq_true, ↓reduceIte] at hcls
                    cases he : earlyTimingPullback xs seed b.stop with
                    | true => rfl
                    | false =>
                      rw [he] at hcls
                      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hcls
                      by_cases hle9 : seed + 9 ≤ b.stop
                      · simp [hle9] at hcls
                      · simp only [hle9, ↓reduceIte, CarryNineParams.default] at hcls
                        have hwn : Center.window? xs seed b.stop = none := by
                          cases hw : Center.window? xs seed b.stop with
                          | none => rfl
                          | some zw =>
                            have he_ge : b.stop - seed ≤ extRun xs seed :=
                              (extRun_ge_iff_window?_isSome (xs := xs) (s := seed) (k := b.stop - seed) (by omega)).mpr
                                (by rw [show seed + (b.stop - seed) = b.stop by omega, hw]; rfl)
                            omega
                        rw [hwn] at hcls
                        cases hcls
                  unfold earlyTimingPullback at hetp
                  simp only [List.any_eq_true, List.mem_range] at hetp
                  obtain ⟨extra, _, hextra⟩ := hetp
                  cases hw1 : Center.window? (xs.take b.stop) seed (seed + 3 + extra) with
                  | none => rw [hw1] at hextra; cases hextra
                  | some z1 =>
                    rw [hw1] at hextra
                    dsimp only at hextra
                    cases hdep : (z1.departureIndex? .up (xs.take b.stop) <|>
                        z1.departureIndex? .down (xs.take b.stop)) with
                    | none => rw [hdep] at hextra; simp [Option.bind] at hextra
                    | some kd =>
                      rw [hdep] at hextra
                      simp only [Option.bind] at hextra
                      cases hn : firstSeedFrom (xs.take b.stop) (kd + 1) with
                      | none => rw [hn] at hextra; cases hextra
                      | some n =>
                        rw [hn] at hextra
                        simp only [Option.any_some] at hextra
                        cases hnxt : Center.window? (xs.take b.stop) n b.stop with
                        | none => rw [hnxt] at hextra; cases hextra
                        | some nxt =>
                          have hn_info := window?_info hnxt
                          have hnb3 : n + 3 ≤ b.stop := by
                            have : nxt.start + 3 ≤ nxt.stop := by simp [Center.stop, Center.cover]
                            omega
                          have htk_pre : xs.take b.stop <+: xs := List.take_prefix _ _
                          have hcs_n : CanSeedCenter xs n = true := by
                            have hw3_tk := (firstSeedFrom_props hn).2.2.1
                            have hw3_xs : (Center.window? xs n (n + 3)).isSome = true := by
                              have hle_tk : n + 3 ≤ (xs.take b.stop).length := by
                                rw [List.length_take]; have := b.bounded.2; omega
                              rw [window?_prefix htk_pre hle_tk]; exact hw3_tk
                            exact (canSeedCenter_iff_window3 xs n).mpr hw3_xs
                          by_cases hzn : z.stop ≤ n
                          · have hf := hno_seed_after n hzn hnb3
                            rw [hcs_n] at hf; cases hf
                          · have hz1_des : z1.destroyed (xs.take b.stop) = true := by
                              unfold Center.destroyed
                              cases hu : z1.departureIndex? .up (xs.take b.stop) with
                              | some ku => simp
                              | none =>
                                rw [hu] at hdep
                                simp only [Option.orElse_eq_orElse, Option.orElse] at hdep
                                simp [hdep]
                            obtain ⟨lv, hlv, hnot_ext⟩ := destroyed_break_seg hz1_des
                            have hlv_xs : xs[z1.stop]? = some lv := by
                              have hlt_lv := (List.getElem?_eq_some_iff.mp hlv).1
                              have hle_tk : (xs.take b.stop).length ≤ xs.length := htk_pre.length_le
                              rw [List.getElem?_eq_getElem (by omega), ← htk_pre.getElem hlt_lv,
                                ← List.getElem?_eq_getElem hlt_lv, hlv]
                            have hw1_xs : Center.window? xs seed z1.stop = some z1 := by
                              have hle_tk := (window?_info hw1).2.2.2.1
                              have hst1 := (window?_info hw1).2.1
                              rw [← hst1] at hw1 hle_tk
                              rw [window?_prefix htk_pre hle_tk, hw1]
                            have hex_eq := (extRun_eq_of_not_extendsWith (List.prefix_refl xs) hw1_xs hlv_xs hnot_ext).2
                            have hst1_eq : z1.stop = seed + extRun xs seed := by
                              have := (window?_info hw1).2.1; omega
                            obtain ⟨zb, hzb⟩ := zigzag_take zz b.stop
                            have hkd_eq : kd = z1.stop - 1 := by
                              cases hu : z1.departureIndex? .up (xs.take b.stop) with
                              | some ku =>
                                rw [hu] at hdep
                                simp only [Option.orElse_eq_orElse, Option.orElse] at hdep
                                injection hdep with hku
                                subst hku
                                have hw1' : Center.window? zb.toAltSeq.items seed (seed + 3 + extra) = some z1 := by
                                  rw [hzb]; exact hw1
                                have hu' : z1.departureIndex? .up zb.toAltSeq.items = some ku := by
                                  rw [hzb]; exact hu
                                exact (zigzag_departureIndex?_eq_stop_sub_one zb hw1' hu').1
                              | none =>
                                rw [hu] at hdep
                                simp only [Option.orElse_eq_orElse, Option.orElse] at hdep
                                have hw1' : Center.window? zb.toAltSeq.items seed (seed + 3 + extra) = some z1 := by
                                  rw [hzb]; exact hw1
                                have hd' : z1.departureIndex? .down zb.toAltSeq.items = some kd := by
                                  rw [hzb]; exact hdep
                                exact (zigzag_departureIndex?_eq_stop_sub_one zb hw1' hd').1
                            have hkd1_eq : kd + 1 = seed + extRun xs seed := by
                              have := (window?_info hw1).2.1; omega
                            have hcs_sd := (canSeedCenter_iff_window3 xs seed).mpr (firstSeedFrom_props hseed).2.2.1
                            have hex3 : 3 ≤ extRun xs seed :=
                              (extRun_ge_iff_window?_isSome (xs := xs) (s := seed) (k := 3) (le_refl 3)).mpr
                                (firstSeedFrom_props hseed).2.2.1
                            have hw0 := window?_of_extRun_range hcs_sd (by omega) (le_refl _)
                              (by have := b.bounded.2; omega)
                            obtain ⟨z0, hz0⟩ := Option.isSome_iff_exists.mp hw0
                            have hmin0 : centerStop .maxExt xs seed b.stop = seed + extRun xs seed :=
                              Nat.min_eq_right (Nat.le_of_lt hex_lt)
                            have hlt0 : b.first < centerStop .maxExt xs seed b.stop := by
                              rw [hmin0]; have := (firstSeedFrom_props hseed).1; omega
                            have heq_g0 := greedyCenters_eq_cons hfsi (by rw [hmin0]; exact hz0) hlt0
                            rw [heq_g0, hmin0] at hz_b
                            rcases List.mem_cons.mp hz_b with rfl | hz_b2
                            · have hst0 := (window?_info hz0).2.1
                              have hkd_le_n := (firstSeedFrom_props hn).1
                              omega
                            · rw [hkd1_eq] at hn
                              have hn_xs : firstSeedFrom xs (seed + extRun xs seed) = some n :=
                                firstSeedFrom_prefix htk_pre hn
                              have hfsi2 : firstSeedIn xs (seed + extRun xs seed) b.stop = some n :=
                                firstSeedIn_of_firstSeedFrom hn_xs hnb3
                              have hnxt_xs : Center.window? xs n b.stop = some nxt := by
                                have hle_tk := (window?_info hnxt).2.2.2.1
                                rw [window?_prefix htk_pre hle_tk, hnxt]
                              have hext_n : b.stop ≤ n + extRun xs n := by
                                have hge := (extRun_ge_iff_window?_isSome (xs := xs) (s := n) (k := b.stop - n) (by omega)).mpr
                                  (by rw [show n + (b.stop - n) = b.stop by omega, hnxt_xs]; rfl)
                                omega
                              have hmin2 : centerStop .maxExt xs n b.stop = b.stop := Nat.min_eq_left hext_n
                              have hlt2 : seed + extRun xs seed < centerStop .maxExt xs n b.stop := by
                                rw [hmin2]; exact hex_lt
                              have heq_g2 := greedyCenters_eq_cons hfsi2 (by rw [hmin2]; exact hnxt_xs) hlt2
                              rw [heq_g2, hmin2] at hz_b2
                              rcases List.mem_cons.mp hz_b2 with rfl | hz_b3
                              · have := (window?_info hnxt_xs).2.1; omega
                              · rw [greedyCenters] at hz_b3
                                split at hz_b3
                                · cases hz_b3
                                · rename_i s' hs'
                                  have hs'_i := firstSeedIn_some_info hs'
                                  omega
              obtain ⟨z', hz'_g, hz'_ge, hz'_le⟩ := greedyCenters_exists_start_le
                b.bounded.2 hs_ge hs3_b hs_can
              have hz'_in_b : z' ∈ greedyCenters .maxExt xs b.first b.stop :=
                greedyCenters_suffix_from_stop b.first b.stop z hz_b z' hz'_g
              exact ⟨z', List.mem_append_left _ (List.mem_flatMap.mpr ⟨b, hb_mem, by rw [hcs_eq]; exact hz'_in_b⟩),
                hz'_ge, by omega⟩
          · obtain ⟨z', hz'_g, hz'_ge, hz'_le⟩ := greedyCenters_exists_start_le
              (le_refl xs.length) hs_ge (by omega) hs_can
            have hz'_in_tail : z' ∈ greedyCenters .maxExt xs (marks.getLast (List.cons_ne_nil _ _)) xs.length :=
              greedyCenters_suffix_from_stop (marks.getLast (List.cons_ne_nil _ _)) xs.length z htail z' hz'_g
            exact ⟨z', List.mem_append_right _ hz'_in_tail, hz'_ge, by omega⟩
        · cases hcert
      · cases hcert
    · cases hcert

/-- **S3 延伸主定理（完整归属生存期买点上界 = 5）**：
在默认九段规则 `R`、`.maxExt` 口径（`origin = 0`）与任意 `Zigzag P` 下，
账本中任意中枢 `z` 在其完整归属生存期 `{c | d.recent 0 c = some z}` 内，
确认版震荡买点至多出现 **5** 次。 -/
theorem carry_maxExt_oscBuyCountAttributed_le_five (zz : Zigzag P)
    (d : Decomposition P)
    (hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items = some d)
    (z : Center P) (hz : z ∈ d.ledger.centers) :
    oscBuyCountAttributed d z ≤ 5 := by
  have hlen9 := carry_maxExt_center_len_le_nine zz 0 d hd z hz
  have horg0 : d.origin = 0 := by
    unfold decompAtDepth0? at hd; dsimp only at hd
    cases hcert : certifyStage .maxExt (carryNineRule CarryNineParams.default) 0 0 zz.toAltSeq.items
        (0 :: walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0) with
    | none => rw [hcert] at hd; cases hd
    | some L =>
      rw [hcert] at hd; simp only [Option.some.injEq] at hd; subst hd
      unfold certifyStage at hcert
      split at hcert
      · split at hcert
        · split at hcert
          · simp only [Option.some.injEq] at hcert; subst hcert; rfl
          · cases hcert
        · cases hcert
      · cases hcert
  have hbound : ∀ c, (decide (d.recent d.origin c = some z) && isConfirmedOscillationBuy d c) = true →
      z.start + 3 ≤ c ∧ c ≤ z.stop + 3 := by
    intro c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, horg0] at hc
    obtain ⟨hrec, hbuy⟩ := hc
    have hge3 := (recent_ge_start_add_three d 0 c z hrec).2
    refine ⟨hge3, ?_⟩
    by_contra hgt
    have hlt_len : c < d.steps.length := by
      unfold isConfirmedOscillationBuy at hbuy
      simp only [Bool.and_eq_true, Option.any_eq_true] at hbuy
      obtain ⟨_, s, hget, _⟩ := hbuy
      exact (List.getElem?_eq_some_iff.mp hget).1
    obtain ⟨z', hz', hord, hle1⟩ :=
      carry_maxExt_exists_next_center_within_one zz d hd z hz (by omega)
    exact recent_ne_of_later_center d c hz' hord (by omega) hrec
  unfold oscBuyCountAttributed
  have hsub := filter_range_subset_length_le (d.steps.length + 1) (z.stop + 4)
    (fun c => decide (d.recent d.origin c = some z) && isConfirmedOscillationBuy d c)
    (fun c => decide (z.start + 3 ≤ c) && isConfirmedOscillationBuy d c)
    (fun c _ hpc => by
      have hb := hbound c hpc
      have hbuy : isConfirmedOscillationBuy d c = true := ((Bool.and_eq_true _ _).mp hpc).2
      exact ⟨by omega, by simp [hb.1, hbuy]⟩)
  rw [filter_range_ge_eq_map] at hsub
  have hcnt := no_adj_filter_range_le (isConfirmedOscillationBuy d)
    (confirmedOscBuy_no_adjacent d) (z.stop + 4 - (z.start + 3)) (z.start + 3)
  have hm : z.stop + 4 - (z.start + 3) ≤ 10 := by omega
  omega

/-- **S3 延伸主定理（完整归属生存期卖点上界 = 5）**：
同上条件下，账本中任意中枢 `z` 在其完整归属生存期内，确认版震荡卖点至多出现 **5** 次。 -/
theorem carry_maxExt_oscSellCountAttributed_le_five (zz : Zigzag P)
    (d : Decomposition P)
    (hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items = some d)
    (z : Center P) (hz : z ∈ d.ledger.centers) :
    oscSellCountAttributed d z ≤ 5 := by
  have hlen9 := carry_maxExt_center_len_le_nine zz 0 d hd z hz
  have horg0 : d.origin = 0 := by
    unfold decompAtDepth0? at hd; dsimp only at hd
    cases hcert : certifyStage .maxExt (carryNineRule CarryNineParams.default) 0 0 zz.toAltSeq.items
        (0 :: walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0) with
    | none => rw [hcert] at hd; cases hd
    | some L =>
      rw [hcert] at hd; simp only [Option.some.injEq] at hd; subst hd
      unfold certifyStage at hcert
      split at hcert
      · split at hcert
        · split at hcert
          · simp only [Option.some.injEq] at hcert; subst hcert; rfl
          · cases hcert
        · cases hcert
      · cases hcert
  have hbound : ∀ c, (decide (d.recent d.origin c = some z) && isConfirmedOscillationSell d c) = true →
      z.start + 3 ≤ c ∧ c ≤ z.stop + 3 := by
    intro c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, horg0] at hc
    obtain ⟨hrec, hsell⟩ := hc
    have hge3 := (recent_ge_start_add_three d 0 c z hrec).2
    refine ⟨hge3, ?_⟩
    by_contra hgt
    have hlt_len : c < d.steps.length := by
      unfold isConfirmedOscillationSell at hsell
      simp only [Bool.and_eq_true, Option.any_eq_true] at hsell
      obtain ⟨_, s, hget, _⟩ := hsell
      exact (List.getElem?_eq_some_iff.mp hget).1
    obtain ⟨z', hz', hord, hle1⟩ :=
      carry_maxExt_exists_next_center_within_one zz d hd z hz (by omega)
    exact recent_ne_of_later_center d c hz' hord (by omega) hrec
  unfold oscSellCountAttributed
  have hsub := filter_range_subset_length_le (d.steps.length + 1) (z.stop + 4)
    (fun c => decide (d.recent d.origin c = some z) && isConfirmedOscillationSell d c)
    (fun c => decide (z.start + 3 ≤ c) && isConfirmedOscillationSell d c)
    (fun c _ hpc => by
      have hb := hbound c hpc
      have hsell : isConfirmedOscillationSell d c = true := ((Bool.and_eq_true _ _).mp hpc).2
      exact ⟨by omega, by simp [hb.1, hsell]⟩)
  rw [filter_range_ge_eq_map] at hsub
  have hcnt := no_adj_filter_range_le (isConfirmedOscillationSell d)
    (confirmedOscSell_no_adjacent d) (z.stop + 4 - (z.start + 3)) (z.start + 3)
  have hm : z.stop + 4 - (z.start + 3) ≤ 10 := by omega
  omega

/-! ## 四、达到最小上界的内核判例 -/

/-- 内核判例：10 段折线 `oscBuyFourWitness10` 存在已登记中枢 `z = [0, 9)`，
在覆盖生存期内达到买点 **4** 次、卖点 **3** 次、合计 **7** 次，证明上界 4 与 7 不可再降。 -/
theorem carry_maxExt_oscBuyCountInCover_four_attained :
    ∃ (d : Decomposition Nat) (z : Center Nat),
      decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        oscBuyFourWitness10.toAltSeq.items = some d ∧
      z ∈ d.ledger.centers ∧
      oscBuyCountInCover d z = 4 ∧
      oscSellCountInCover d z = 3 := by
  have hdec : (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        oscBuyFourWitness10.toAltSeq.items with
      | some d => d.ledger.centers.any (fun z => oscBuyCountInCover d z == 4 && oscSellCountInCover d z == 3)
      | none => false) = true := by decide +kernel
  cases hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
      oscBuyFourWitness10.toAltSeq.items with
  | none => rw [hd] at hdec; cases hdec
  | some d =>
    rw [hd] at hdec
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hdec
    obtain ⟨z, hz, hb, hs⟩ := hdec
    exact ⟨d, z, rfl, hz, hb, hs⟩

/-- 内核判例：10 段镜像折线 `oscSellFourWitness10` 在覆盖生存期内达到卖点 **4** 次、买点 **3** 次、合计 **7** 次。 -/
theorem carry_maxExt_oscSellCountInCover_four_attained :
    ∃ (d : Decomposition Nat) (z : Center Nat),
      decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        oscSellFourWitness10.toAltSeq.items = some d ∧
      z ∈ d.ledger.centers ∧
      oscSellCountInCover d z = 4 ∧
      oscBuyCountInCover d z = 3 := by
  have hdec : (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        oscSellFourWitness10.toAltSeq.items with
      | some d => d.ledger.centers.any (fun z => oscSellCountInCover d z == 4 && oscBuyCountInCover d z == 3)
      | none => false) = true := by decide +kernel
  cases hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
      oscSellFourWitness10.toAltSeq.items with
  | none => rw [hd] at hdec; cases hdec
  | some d =>
    rw [hd] at hdec
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hdec
    obtain ⟨z, hz, hs, hb⟩ := hdec
    exact ⟨d, z, rfl, hz, hs, hb⟩

/-- 内核判例：12 段折线 `oscBuyFiveAttrWitness12` 存在已登记中枢 `z = [0, 9)`，
在完整归属生存期内达到确认版震荡买点 **5** 次，证明归属口径上界 5 不可再降。 -/
theorem carry_maxExt_oscBuyCountAttributed_five_attained :
    ∃ (d : Decomposition Nat) (z : Center Nat),
      decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        oscBuyFiveAttrWitness12.toAltSeq.items = some d ∧
      z ∈ d.ledger.centers ∧
      oscBuyCountAttributed d z = 5 := by
  have hdec : (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        oscBuyFiveAttrWitness12.toAltSeq.items with
      | some d => d.ledger.centers.any (fun z => oscBuyCountAttributed d z == 5)
      | none => false) = true := by decide +kernel
  cases hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
      oscBuyFiveAttrWitness12.toAltSeq.items with
  | none => rw [hd] at hdec; cases hdec
  | some d =>
    rw [hd] at hdec
    simp only [List.any_eq_true, beq_iff_eq] at hdec
    obtain ⟨z, hz, hb⟩ := hdec
    exact ⟨d, z, rfl, hz, hb⟩

/-- 内核判例：12 段镜像折线 `oscSellFiveAttrWitness12` 在完整归属生存期内达到确认版震荡卖点 **5** 次。 -/
theorem carry_maxExt_oscSellCountAttributed_five_attained :
    ∃ (d : Decomposition Nat) (z : Center Nat),
      decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        oscSellFiveAttrWitness12.toAltSeq.items = some d ∧
      z ∈ d.ledger.centers ∧
      oscSellCountAttributed d z = 5 := by
  have hdec : (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
        oscSellFiveAttrWitness12.toAltSeq.items with
      | some d => d.ledger.centers.any (fun z => oscSellCountAttributed d z == 5)
      | none => false) = true := by decide +kernel
  cases hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0
      oscSellFiveAttrWitness12.toAltSeq.items with
  | none => rw [hd] at hdec; cases hdec
  | some d =>
    rw [hd] at hdec
    simp only [List.any_eq_true, beq_iff_eq] at hdec
    obtain ⟨z, hz, hs⟩ := hdec
    exact ⟨d, z, rfl, hz, hs⟩

end

end ChanLab.Signal
