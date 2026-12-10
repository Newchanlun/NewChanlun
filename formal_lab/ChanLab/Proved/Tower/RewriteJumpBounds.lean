module

public import ChanLab.Proved.Tower.RewriteDynamics

/-!
# 失效后切点最远挪动上界（#2634 猜想第二批甲，猜想 5）

本模块针对默认九段规则 `R := carryNineRule CarryNineParams.default`，
对任意价格线性序 `P : Type u`、任意共端交替段列 `xs ys : Zigzag P`（`xs.toAltSeq.items <+: ys.toAltSeq.items`）、
任意层深 `k`、任意起点 `i` 与任意既往切点表 `past`，证明：
1. **单步首块尾版**：若 `(walkRow R k xs.toAltSeq.items past i).head? = some j`
   且 `(walkRow R k ys.toAltSeq.items past i).head? = some j'` 且 `j ≠ j'`，
   则 `j < j'` 且 `j' - j ≤ 10`；
2. **整行版**：若规范行中任一下标 `idx` 上 `(walkRow R k xs.toAltSeq.items past i)[idx]? = some j`
   且 `(walkRow R k ys.toAltSeq.items past i)[idx]? ≠ some j`，
   则 `idx` 必为短序列行的最后一个切点（`idx + 1 = (walkRow ...).length`），
   且在 `ys` 上该位置存在唯一新切点 `j'` 满足 `j < j'` 且 `j' - j ≤ 10`；
   相应地，若 `r1[idx]? = some j`、`r2[idx]? = some j'` 且 `j ≠ j'`，则 `j < j'` 且 `j' - j ≤ 10`。

结合已否证条目 `ChanLab.Tower.RewriteJumpLeNine`（14 段最小见证 `delayNineWitness14` 实现 `4 → 14`，
跳距 `14 - 4 = 10`），精确最小常数 `D = 10`。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower

universe u

public section

variable {P : Type u} [LinearOrder P]

/-- 辅助引理：`walkRow ... head? = some j` 推出 `winners = [j]`。 -/
theorem winners_of_walkRow_head?_some {r : BlockRule.{u}} {k i j : Nat}
    {xs : List (Seg P)} {past : List Nat}
    (h : (walkRow r k xs past i).head? = some j) :
    winners r k xs past i = [j] := by
  rw [walkRow.eq_1] at h
  split at h
  · simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    assumption
  · simp at h

/-- 猜想 5（单步 `walkRow.head?` 版，任意起点 `i`、层深 `k`、`past`）：
`Zigzag` 前缀延长下，若首块尾从 `j` 改写为 `j' ≠ j`，则 `j < j'` 且 `j' - j ≤ 10`。 -/
theorem rewrite_head_jump_le_ten_zigzag {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items) {k i j j' : Nat} {past : List Nat}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).head? = some j)
    (hy : (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i).head? = some j')
    (hne : j' ≠ j) :
    j < j' ∧ j' - j ≤ 10 := by
  have hwx := winners_of_walkRow_head?_some hx
  have hwy := winners_of_walkRow_head?_some hy
  obtain ⟨j2, hj2, hle⟩ := rewrite_head_mono hpre hx
  rw [hy] at hj2; injection hj2 with heq; subst heq
  have hle10 := rewrite_jump_le_ten_zigzag hpre hwx hwy hne
  exact ⟨by omega, by omega⟩

/-- 猜想 5（整行强版本，任意起点 `i`、层深 `k`、`past` 与任意切点下标 `idx`）：
在两条 `Zigzag` `xs <+: ys` 上，规范行中任一被改写的切点（`r1[idx]? = some j` 且 `r2[idx]? ≠ some j`）
必是短序列行的最后一个切点，且在长序列该下标上存在新切点 `j'` 满足 `j < j'` 与 `j' - j ≤ 10`。 -/
theorem walkRow_idx_rewrite_jump_le_ten_zigzag {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items) {k i idx j : Nat} {past : List Nat}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i)[idx]? = some j)
    (hne : (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i)[idx]? ≠ some j) :
    idx + 1 = (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).length ∧
      ∃ j', (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i)[idx]? = some j' ∧
        j < j' ∧ j' - j ≤ 10 := by
  have hdl := walkRow_dropLast_prefix_zigzag hpre k past i
  have hlen_x := (List.getElem?_eq_some_iff.mp hx).1
  have hidx_last : idx + 1 =
      (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).length := by
    by_contra hne_last
    have hlt_dl : idx <
        (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).dropLast.length := by
      simp; omega
    have h1 := getElem?_of_prefix hdl hlt_dl
    have h2 : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).dropLast[idx]? =
        (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i)[idx]? := by
      rw [List.dropLast_eq_take, List.getElem?_take_of_lt (by omega)]
    rw [h2, hx] at h1
    exact hne h1.symm
  have hdl_eq : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).dropLast =
      (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).take idx := by
    rw [List.dropLast_eq_take]; congr 1; omega
  rw [hdl_eq] at hdl
  have htake : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).take idx =
      (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i).take idx := by
    obtain ⟨t, ht⟩ := hdl
    rw [← ht, List.take_append_of_le_length (by simp; omega)]
    simp [List.take_take]
  have hlen_y : idx ≤ (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i).length := by
    have := hdl.length_le
    simp only [List.length_take] at this
    omega
  obtain ⟨px, ix, hrx, hpx, hix⟩ := walkRow_drop_eq (r := carryNineRule CarryNineParams.default)
    (k := k) (xs := xs.toAltSeq.items) (m := idx) past i (by omega)
  obtain ⟨py, iy, hry, hpy, hiy⟩ := walkRow_drop_eq (r := carryNineRule CarryNineParams.default)
    (k := k) (xs := ys.toAltSeq.items) (m := idx) past i hlen_y
  have hpeq : py = px := by rw [hpy, ← htake, ← hpx]
  have hieq : iy = ix := by rw [hiy, ← htake, ← hix]
  rw [hpeq, hieq] at hry
  have hhead_x : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items px ix).head? = some j := by
    have h1 : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i)[idx]? =
        (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items px ix)[0]? := by
      conv_lhs => rw [hrx]
      rw [List.getElem?_append_right (by simp)]
      have hmin : min idx (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).length = idx :=
        Nat.min_eq_left (by omega)
      rw [List.length_take, hmin, Nat.sub_self]
    rw [hx] at h1
    simpa [List.head?_eq_getElem?] using h1.symm
  have hwx := winners_of_walkRow_head?_some hhead_x
  obtain ⟨j', hwy, _⟩ := rewrite_dichotomy hpre hwx
  have hhead_y : (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items px ix).head? = some j' := by
    rw [walkRow.eq_1, hwy]
    simp
  have hj'y : (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i)[idx]? = some j' := by
    conv_lhs => rw [hry]
    rw [List.getElem?_append_right (by simp)]
    have hmin : min idx (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i).length = idx :=
      Nat.min_eq_left hlen_y
    rw [List.length_take, hmin, Nat.sub_self]
    simpa [List.head?_eq_getElem?] using hhead_y
  have hne' : j' ≠ j := fun heq => hne (by rw [hj'y, heq])
  obtain ⟨hlt, hle10⟩ := rewrite_head_jump_le_ten_zigzag hpre hhead_x hhead_y hne'
  exact ⟨hidx_last, j', hj'y, hlt, hle10⟩

/-- 猜想 5（整行直接推论）：若 `r1[idx]? = some j`、`r2[idx]? = some j'` 且 `j ≠ j'`，
则 `j < j'` 且 `j' - j ≤ 10`。 -/
theorem walkRow_idx_jump_le_ten_zigzag {xs ys : Zigzag P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items) {k i idx j j' : Nat} {past : List Nat}
    (hx : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i)[idx]? = some j)
    (hy : (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i)[idx]? = some j')
    (hne : j ≠ j') :
    j < j' ∧ j' - j ≤ 10 := by
  have hne_opt : (walkRow (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i)[idx]? ≠ some j := by
    rw [hy]; intro h; exact hne (Option.some.inj h.symm)
  obtain ⟨_, j2, hj2, hlt, hle10⟩ := walkRow_idx_rewrite_jump_le_ten_zigzag hpre hx hne_opt
  rw [hy] at hj2
  injection hj2 with heq
  subst heq
  exact ⟨hlt, hle10⟩

end

end ChanLab.Tower
