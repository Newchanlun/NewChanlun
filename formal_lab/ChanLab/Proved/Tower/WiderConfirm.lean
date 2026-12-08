module

public import ChanLab.Proved.Tower.Prefix
public import Chan.Defs.Alt.Zigzag
public import Chan.Proofs.InterfaceLaws
public import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals

/-!
# 默认九段规则的 3 段脱核稳定与更宽确认条件（#2634）

本模块围绕默认九段规则 `carryNineRule CarryNineParams.default` 证明两部分内容：

1. **一般 3 段脱核稳定定理（极小前提）**：
   设位置 `i` 满足局部两段共端交替前提 `LocalJoinAltAt xs i`（即存在第 4 段时，仅要求第 3、4 段
   `xs[i + 2]` 与 `xs[i + 3]` 方向相反且定向共端 `zigEnd = zigStart`，**完全不要求第 5 段及之后
   的任何段共端或方向交替**；主线 `Zigzag` 自动满足它）。
   若 4 段前缀 `xs.take (i + 4)` 上默认九段规则从 `i` 起的第一块是 `i + 3`（成因等价于首三段成核、
   第 4 段即脱核），则在任意更长的延长 `ys`（`xs <+: ys`）、任意层深 `k'` 与任意既往切点表
   `past'` 下：
   - 第 4 段脱核使所有 `j ≥ i + 4` 的同核窗口均不存在，九段封顶恒不成立；
   - `earlyTimingPullback` 中，所有 `extra ≥ 1` 的窗口不存在，而 `extra = 0` 的 3 段中枢在
     `i + 2` 处被时序门 `z.start + 3 ≤ k` 拦截，在 `i + 3` 处因第 3、4 段共端交替必先在
     `i + 2` 触发 `thirdShapeAt` 而被 `firstShapeIndex?`（第一次原则）拦截，故途径二恒为 `false`；
   - 因而 `carryClass` 与 `carryScore` 仅在 `j = i + 3` 返回 `some 0`，唯一占优块尾恒为 `i + 3`。
   `WiderConfirmCases.lean` 另给出两个内核反例，证明去掉共端或去掉方向交替均会被途径二改写。

2. **更宽确认条件、更宽行走与更宽已确认塔**：
   定义可判定、可求值的 `widerConfirmed`：原有 `confirmed`，或满足 `isShortThreeBreak`
   （`j = i + 3`、首三段成核、第 4 段脱核，且第 3、4 段方向交替并共端）。
   - 在主线 `Zigzag` 上，`isShortThreeBreak` 与「`j = i + 3` 且在 `xs.take (i + 4)` 上首块为 `i + 3`」
     完全等价；
   - 因 `isShortThreeBreak` 自带局部共端交替核验，更宽行走 `widerConfirmedWalk`、`widerConfirmedRow`
     与整座更宽已确认塔 `widerConfirmedCuts` 对**任意**段列前缀延长 `xs <+: ys`（含全部高层）
     均无条件单调稳定，且始终以原 `confirmedRow`、`confirmedCuts` 为前缀。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws
open Chan.Proofs.OrderIntervals

universe u

@[expose] public section

/-- 位置 `i` 处的极小局部共端交替前提：若存在第 4 段（`i + 3 < xs.length`），
则第 3、4 段方向相反且定向共端（`s2.zigEnd = s3.zigStart`）。
不要求第 5 段及之后的任何延拓段共端或方向交替；由 `WiderConfirmCases` 的两则反例可知，
这两条原子条件缺一不可。 -/
def LocalJoinAltAt {P : Type u} [LinearOrder P] (xs : List (Seg P)) (i : Nat) : Prop :=
  ∀ (h3 : i + 3 < xs.length),
    let s2 := xs[i + 2]'(by omega)
    let s3 := xs[i + 3]'h3
    s2.dir ≠ s3.dir ∧ s2.zigEnd = s3.zigStart

/-- 首三段成核、第 4 段即脱核，且第 3、4 段方向相反并共端的 3 段极短脱核块条件（可判定、可求值）。 -/
def isShortThreeBreak {P : Type u} [LinearOrder P] (xs : List (Seg P)) (i j : Nat) : Bool :=
  j == i + 3 &&
    match Center.window? xs i (i + 3), xs[i + 2]?, xs[i + 3]? with
    | some z, some s2, some leave =>
      decide (¬ z.extendsWith leave) && decide (s2.dir ≠ leave.dir) &&
        decide (s2.zigEnd = leave.zigStart)
    | _, _, _ => false

/-- 默认九段规则的更宽确认条件：原 `confirmed`，或满足 `isShortThreeBreak`。 -/
def widerConfirmed {P : Type u} [LinearOrder P] (k : Nat)
    (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Bool :=
  (carryNineRule CarryNineParams.default).confirmed k xs past i j ||
    isShortThreeBreak xs i j

/-- 默认九段规则的更宽已确认行走：沿 `walkRow` 轨迹推进，遇到第一个不满足 `widerConfirmed` 的占优块即停。 -/
def widerConfirmedWalk {P : Type u} [LinearOrder P] (k : Nat)
    (xs : List (Seg P)) (past : List Nat) (i : Nat) : List Nat :=
  match _h : winners (carryNineRule CarryNineParams.default) k xs past i with
  | [j] => if widerConfirmed k xs past i j then j :: widerConfirmedWalk k xs (i :: past) j else []
  | _ => []
termination_by xs.length - i
decreasing_by
  obtain ⟨_, hm⟩ := winner_mem _ k xs _h
  obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
  omega

/-- 层深 `k` 上从起点 0、空历史出发的更宽已确认切点行（不含起点 0）。 -/
def widerConfirmedRow {P : Type u} [LinearOrder P] (k : Nat)
    (xs : List (Seg P)) : List Nat :=
  widerConfirmedWalk k xs [] 0

/-- 带层深燃料的更宽已确认塔：每层取 `widerConfirmedRow`，映射回底层原始坐标后经 `Stage.ascend`
粗化上升。写法与 `confirmedCutsGo` 逐项平行。 -/
def widerConfirmedCutsGo {P : Type u} [LinearOrder P] (dir : CoarseDirPolicy)
    (k : Nat) (s : Stage P) : Nat → List (List Nat)
  | 0 => []
  | fuel + 1 =>
    match widerConfirmedRow k s.items with
    | [] => []
    | j :: js =>
      let raw := (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0)
      match s.ascend dir raw with
      | some (_, up) => raw :: widerConfirmedCutsGo dir (k + 1) up fuel
      | none => []

/-- 整座更宽已确认塔的切点：从 `Stage.bottom base`、层深 0 起算，层深燃料取 `base.items.length`。 -/
def widerConfirmedCuts {P : Type u} [LinearOrder P] (dir : CoarseDirPolicy)
    (base : AltSeq P) : List (List Nat) :=
  widerConfirmedCutsGo dir 0 (Stage.bottom base) base.items.length

end

public section

variable {P : Type u} [LinearOrder P]

/-! ## 一、九段规则对既往切点表与层深的独立性 -/

/-- 九段规则的 `carryClass` 不读取既往切点表 `past`。 -/
theorem carryClass_past_indep (p : CarryNineParams) (xs : List (Seg P))
    (past₁ past₂ : List Nat) (i j : Nat) :
    carryClass p xs past₁ i j = carryClass p xs past₂ i j := by
  rfl

/-- 九段规则的 `carryScore` 不读取既往切点表 `past`。 -/
theorem carryScore_past_indep (p : CarryNineParams) (xs : List (Seg P))
    (past₁ past₂ : List Nat) (i j : Nat) :
    carryScore p xs past₁ i j = carryScore p xs past₂ i j := by
  rfl

/-- 九段规则的唯一占优块尾集合不依赖层深 `k` 与既往切点表 `past`。 -/
theorem carryNineRule_winners_indep (p : CarryNineParams) (k₁ k₂ : Nat)
    (xs : List (Seg P)) (past₁ past₂ : List Nat) (i : Nat) :
    winners (carryNineRule p) k₁ xs past₁ i = winners (carryNineRule p) k₂ xs past₂ i := by
  rfl

/-! ## 二、主线 `Zigzag` 蕴含极小局部前提 `LocalJoinAltAt` -/

/-- 主线 `Zigzag` 在每个起始位置 `i` 都满足 `LocalJoinAltAt`。 -/
theorem zigzag_localJoinAltAt (z : Zigzag P) (i : Nat) :
    LocalJoinAltAt z.toAltSeq.items i := by
  intro h3
  dsimp only [Zigzag.toAltSeq] at h3 ⊢
  have halt := List.isChain_iff_getElem.mp z.val.alternating
  have hd23 : (z.val.items[i + 2]'(by omega)).dir ≠ (z.val.items[i + 3]'h3).dir :=
    halt (i + 2) (by omega)
  have hzip_len : i + 2 < (z.val.items.zip z.val.items.tail).length := by
    simp only [List.length_zip, List.length_tail]
    omega
  have hmem : (z.val.items.zip z.val.items.tail)[i + 2]'hzip_len ∈
      z.val.items.zip z.val.items.tail := List.getElem_mem hzip_len
  have hpair : (z.val.items.zip z.val.items.tail)[i + 2]'hzip_len =
      (z.val.items[i + 2]'(by omega), z.val.items[i + 3]'h3) := by
    simp only [List.getElem_zip, List.getElem_tail]
  rw [hpair] at hmem
  exact ⟨hd23, z.property _ hmem⟩

/-- `LocalJoinAltAt` 在列表前缀上保持（由长到短，以及只要短表长于 `i + 3` 则由短到长）。 -/
theorem localJoinAltAt_of_prefix_long {xs ys : List (Seg P)} (hpre : xs <+: ys) {i : Nat}
    (h3 : i + 3 < xs.length) (hloc : LocalJoinAltAt xs i) :
    LocalJoinAltAt ys i := by
  intro _
  obtain ⟨hd, hj⟩ := hloc h3
  have h2 : ys[i + 2]'(by have := hpre.length_le; omega) = xs[i + 2]'(by omega) := by
    have := getElem?_of_prefix hpre (show i + 2 < xs.length by omega)
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by have := hpre.length_le; omega)] at this
    exact Option.some.inj this.symm
  have h3' : ys[i + 3]'(by have := hpre.length_le; omega) = xs[i + 3]'h3 := by
    have := getElem?_of_prefix hpre h3
    rw [List.getElem?_eq_getElem h3, List.getElem?_eq_getElem (by have := hpre.length_le; omega)] at this
    exact Option.some.inj this.symm
  simpa only [h2, h3'] using And.intro hd hj

/-! ## 三、块尾 `i + 3` 的几何成因与途径二封死引理 -/

/-- 辅助引理：从 `i` 起首三段成核时，`firstSeedFrom xs i = some i`。 -/
theorem firstSeedFrom_eq_self_of_window3 {xs : List (Seg P)} {i : Nat} {z0 : Center P}
    (hz : Center.window? xs i (i + 3) = some z0) :
    firstSeedFrom xs i = some i := by
  have hbound := window?_le_len hz
  obtain ⟨d, hd⟩ : ∃ d, xs.length - i = d + 1 := ⟨xs.length - i - 1, by omega⟩
  unfold firstSeedFrom
  rw [hd, List.range_succ_eq_map, List.map_cons, Nat.add_zero]
  simp [hz]

/-- 辅助引理：首三段成核且第 4 段不触核时，从 `i` 起的任何 `j ≥ i + 4` 窗口均不能成中枢
（特别地，九段封顶窗口 `Center.window? xs i (i + 9) = none`）。 -/
theorem window?_none_of_not_extendsWith_fourth {xs : List (Seg P)} {i : Nat}
    {z0 : Center P} {leave : Seg P}
    (hz : Center.window? xs i (i + 3) = some z0)
    (hlv : xs[i + 3]? = some leave)
    (hnot : ¬ z0.extendsWith leave)
    {j : Nat} (hj : i + 4 ≤ j) :
    Center.window? xs i j = none := by
  cases h : Center.window? xs i j with
  | none => rfl
  | some z =>
    exfalso
    have hcov0 := (window?_cover hz).2
    have hcov := (window?_cover h).2
    have ha : z.a = z0.a := by
      have h1 := congrArg (·[0]?) hcov
      have h2 := congrArg (·[0]?) hcov0
      simp only [Center.cover, List.getElem?_cons_zero] at h1 h2
      have h0 : (xs.extract i j)[0]? = (xs.extract i (i + 3))[0]? := by
        simp [List.extract, List.getElem?_drop, show 0 < j - i by omega]
      exact Option.some.inj (h1.trans (h0.trans h2.symm))
    have hb : z.b = z0.b := by
      have h1 := congrArg (·[1]?) hcov
      have h2 := congrArg (·[1]?) hcov0
      simp only [Center.cover, List.getElem?_cons_succ, List.getElem?_cons_zero] at h1 h2
      have h0 : (xs.extract i j)[1]? = (xs.extract i (i + 3))[1]? := by
        simp [List.extract, List.getElem?_drop, show 1 < j - i by omega]
      exact Option.some.inj (h1.trans (h0.trans h2.symm))
    have hc : z.c = z0.c := by
      have h1 := congrArg (·[2]?) hcov
      have h2 := congrArg (·[2]?) hcov0
      simp only [Center.cover, List.getElem?_cons_succ, List.getElem?_cons_zero] at h1 h2
      have h0 : (xs.extract i j)[2]? = (xs.extract i (i + 3))[2]? := by
        simp [List.extract, List.getElem?_drop, show 2 < j - i by omega]
      exact Option.some.inj (h1.trans (h0.trans h2.symm))
    have hcore : z.core = z0.core := by
      apply bar_ext <;> simp [Center.core, Center.seedBounds, ha, hb, hc]
    have h3 : z.more[0]? = some leave := by
      have h1 := congrArg (·[3]?) hcov
      simp only [Center.cover, List.getElem?_cons_succ] at h1
      rw [h1]
      simp only [List.extract, List.getElem?_take, List.getElem?_drop,
        show 3 < j - i by omega, ↓reduceIte]
      exact hlv
    have hmem : leave ∈ z.more := List.mem_of_getElem? h3
    have hext : z.extendsWith leave := z.extension leave hmem
    rw [Center.extendsWith, hcore] at hext
    exact hnot hext

/-- 可读引理（几何与第一次原则门）：在位置 `i` 满足 `LocalJoinAltAt` 时，首三段成核中枢 `z0`
在其右边界 `z0.stop = i + 3` 处不可能成立 `thirdAt`。
成因：若第 4 段严格越核离开，则与其共端且反向的第 3 段 `z0.c` 必已越过同一侧核沿且第 4 段
方向恰为回试方向，因而 `thirdShapeAt` 必已在 `i + 2` 处抢先成立，被 `firstShapeIndex?` 截断。 -/
theorem not_thirdAt_stop_of_localJoinAltAt {ys : List (Seg P)} {i m : Nat}
    {z0 : Center P} (hz : Center.window? ys i (i + 3) = some z0)
    (hloc : LocalJoinAltAt ys i) (d : Dir) :
    z0.thirdAt d (ys.take m) (i + 3) = false := by
  have hcov := window?_cover hz
  have hlen_y := (window?_le_len hz).2
  have hstop : z0.stop = i + 3 := by
    have hcl : z0.cover.length = 3 := by
      rw [hcov.2]; simp [List.extract]; omega
    simp only [Center.stop, hcov.1, hcl]
  cases ht : z0.thirdAt d (ys.take m) (i + 3) with
  | false => rfl
  | true =>
    exfalso
    have hsh := thirdAt_imp_thirdShapeAt ht
    have hfirst := thirdAt_imp_first ht (i + 2) (by omega)
    have hc_mem : z0.c ∈ z0.cover := by simp [Center.cover]
    have hc_eq : z0.c = ys[i + 2]'(by omega) := by
      have h2 := congrArg (·[2]?) hcov.2
      simp only [Center.cover, List.getElem?_cons_succ, List.getElem?_cons_zero,
        List.extract, List.getElem?_take, List.getElem?_drop,
        show 2 < i + 3 - i by omega, ↓reduceIte] at h2
      rw [List.getElem?_eq_getElem (by omega)] at h2
      exact Option.some.inj h2
    have hov := (overlaps_iff_lo_le_hi _ _).mp (cover_overlaps_core z0 z0.c hc_mem)
    rw [hc_eq] at hov
    cases d with
    | up =>
      obtain ⟨hext, leave, back, hlv, _, hpos, _, _, _⟩ :=
        (thirdShapeAt_up_iff z0 (ys.take m) (i + 3)).mp hsh
      rcases hpos with h1 | ⟨_, hlvup⟩
      · omega
      · have hlt3 : i + 3 < (ys.take m).length := (List.getElem?_eq_some_iff.mp hlv).1
        have h3 : i + 3 < ys.length := by simp only [List.length_take] at hlt3; omega
        have hlv_eq : leave = ys[i + 3]'h3 := by
          have h := List.getElem?_eq_some_iff.mp hlv
          simpa [List.getElem_take] using h.2.symm
        subst hlv_eq
        obtain ⟨hd23, hjoin⟩ := hloc h3
        have hs2dir : (ys[i + 2]'(by omega)).dir = .up := by
          cases h2 : (ys[i + 2]'(by omega)).dir with
          | up => rfl
          | down =>
            have hlo_eq : (ys[i + 2]'(by omega)).range.lo = (ys[i + 3]'h3).zigStart := by
              simpa [Seg.zigEnd, h2] using hjoin
            have hle_zig : (ys[i + 3]'h3).range.lo ≤ (ys[i + 3]'h3).zigStart := by
              cases h3d : (ys[i + 3]'h3).dir with
              | up => simp [Seg.zigStart, h3d]
              | down => simp [Seg.zigStart, h3d, (ys[i + 3]'h3).range.ordered]
            have hbad : (ys[i + 3]'h3).range.lo ≤ z0.core.hi :=
              le_trans hle_zig (hlo_eq ▸ hov.2)
            exact False.elim (not_lt_of_ge hbad hlvup)
        have hs3dir : (ys[i + 3]'h3).dir = .down := by
          cases h3d : (ys[i + 3]'h3).dir with
          | down => rfl
          | up => exact False.elim (hd23 (hs2dir.trans h3d.symm))
        have hs2hi : z0.core.hi < (ys[i + 2]'(by omega)).range.hi := by
          have hhi_eq : (ys[i + 2]'(by omega)).range.hi = (ys[i + 3]'h3).range.hi := by
            simpa [Seg.zigEnd, Seg.zigStart, hs2dir, hs3dir] using hjoin
          rw [hhi_eq]
          exact lt_of_lt_of_le hlvup (ys[i + 3]'h3).range.ordered
        have hs2get : (ys.take m)[i + 2]? = some (ys[i + 2]'(by omega)) := by
          rw [List.getElem?_eq_getElem (by omega), List.getElem_take]
        have hsh2 : z0.thirdShapeAt .up (ys.take m) (i + 2) = true :=
          (thirdShapeAt_up_iff z0 (ys.take m) (i + 2)).mpr
            ⟨hext, ys[i + 2]'(by omega), ys[i + 3]'h3, hs2get, hlv,
              Or.inl (by omega), ⟨hs2hi, hs3dir, hlvup⟩⟩
        rw [hfirst] at hsh2
        cases hsh2
    | down =>
      obtain ⟨hext, leave, back, hlv, _, hpos, _, _, _⟩ :=
        (thirdShapeAt_down_iff z0 (ys.take m) (i + 3)).mp hsh
      rcases hpos with h1 | ⟨_, hlvdown⟩
      · omega
      · have hlt3 : i + 3 < (ys.take m).length := (List.getElem?_eq_some_iff.mp hlv).1
        have h3 : i + 3 < ys.length := by simp only [List.length_take] at hlt3; omega
        have hlv_eq : leave = ys[i + 3]'h3 := by
          have h := List.getElem?_eq_some_iff.mp hlv
          simpa [List.getElem_take] using h.2.symm
        subst hlv_eq
        obtain ⟨hd23, hjoin⟩ := hloc h3
        have hs2dir : (ys[i + 2]'(by omega)).dir = .down := by
          cases h2 : (ys[i + 2]'(by omega)).dir with
          | down => rfl
          | up =>
            have hhi_eq : (ys[i + 2]'(by omega)).range.hi = (ys[i + 3]'h3).zigStart := by
              simpa [Seg.zigEnd, h2] using hjoin
            have hzig_le : (ys[i + 3]'h3).zigStart ≤ (ys[i + 3]'h3).range.hi := by
              cases h3d : (ys[i + 3]'h3).dir with
              | up => simp [Seg.zigStart, h3d, (ys[i + 3]'h3).range.ordered]
              | down => simp [Seg.zigStart, h3d]
            have hbad : z0.core.lo ≤ (ys[i + 3]'h3).range.hi :=
              le_trans (hhi_eq ▸ hov.1) hzig_le
            exact False.elim (not_lt_of_ge hbad hlvdown)
        have hs3dir : (ys[i + 3]'h3).dir = .up := by
          cases h3d : (ys[i + 3]'h3).dir with
          | up => rfl
          | down => exact False.elim (hd23 (hs2dir.trans h3d.symm))
        have hs2lo : (ys[i + 2]'(by omega)).range.lo < z0.core.lo := by
          have hlo_eq : (ys[i + 2]'(by omega)).range.lo = (ys[i + 3]'h3).range.lo := by
            simpa [Seg.zigEnd, Seg.zigStart, hs2dir, hs3dir] using hjoin
          rw [hlo_eq]
          exact lt_of_le_of_lt (ys[i + 3]'h3).range.ordered hlvdown
        have hs2get : (ys.take m)[i + 2]? = some (ys[i + 2]'(by omega)) := by
          rw [List.getElem?_eq_getElem (by omega), List.getElem_take]
        have hsh2 : z0.thirdShapeAt .down (ys.take m) (i + 2) = true :=
          (thirdShapeAt_down_iff z0 (ys.take m) (i + 2)).mpr
            ⟨hext, ys[i + 2]'(by omega), ys[i + 3]'h3, hs2get, hlv,
              Or.inl (by omega), ⟨hs2lo, hs3dir, hlvdown⟩⟩
        rw [hfirst] at hsh2
        cases hsh2

/-- 可读引理（途径二封死）：首三段成核、第 4 段即脱核，且位置 `i` 满足 `LocalJoinAltAt` 时，
对任意目标块尾 `j`，途径二 `earlyTimingPullback ys i j` 恒为 `false`。 -/
theorem earlyTimingPullback_false_of_short3 {ys : List (Seg P)} {i : Nat}
    {z0 : Center P} {leave : Seg P}
    (hz : Center.window? ys i (i + 3) = some z0)
    (hlv : ys[i + 3]? = some leave)
    (hnot : ¬ z0.extendsWith leave)
    (hloc : LocalJoinAltAt ys i) (j : Nat) :
    earlyTimingPullback ys i j = false := by
  unfold earlyTimingPullback
  apply List.any_eq_false.mpr
  intro extra _
  cases extra with
  | zero =>
    simp only [Nat.add_zero]
    cases hw : Center.window? (ys.take j) i (i + 3) with
    | none => simp
    | some z =>
      have hlen := (window?_le_len hw).2
      have hwy : Center.window? ys i (i + 3) = some z := by
        rw [window?_prefix (List.take_prefix j ys) hlen, hw]
      rw [hz] at hwy
      cases hwy
      have hcov := window?_cover hz
      have hcl : z0.cover.length = 3 := by
        rw [hcov.2]; simp [List.extract]; have := (window?_le_len hz).2; omega
      have hstop : z0.stop = i + 3 := by simp [Center.stop, hcov.1, hcl]
      have hdep (d : Dir) : z0.departureIndex? d (ys.take j) = none := by
        unfold Center.departureIndex?
        rw [hstop]
        have h1 : z0.thirdAt d (ys.take j) (i + 2) = false := by
          cases ht : z0.thirdAt d (ys.take j) (i + 2) with
          | false => rfl
          | true =>
            have hge := thirdAt_imp_start_add_three_le ht
            rw [hcov.1] at hge
            omega
        have h2 := not_thirdAt_stop_of_localJoinAltAt (m := j) hz hloc d
        simp [h1, h2]
      simp [hdep .up, hdep .down]
  | succ e =>
    have hnone : Center.window? (ys.take j) i (i + 3 + (e + 1)) = none := by
      cases hw : Center.window? (ys.take j) i (i + 3 + (e + 1)) with
      | none => rfl
      | some z =>
        have hlen := (window?_le_len hw).2
        have hwy : Center.window? ys i (i + 3 + (e + 1)) = some z := by
          rw [window?_prefix (List.take_prefix j ys) hlen, hw]
        rw [window?_none_of_not_extendsWith_fourth hz hlv hnot (by omega)] at hwy
        cases hwy
    simp [hnone]

/-- 可读引理（分类唯一）：首三段成核、第 4 段即脱核且位置 `i` 满足 `LocalJoinAltAt` 时，
对任意既往切点表 `past`，`carryClass` 仅在 `j = i + 3` 处返回 `some 0`，对其余 `j` 皆返回 `none`。 -/
theorem carryClass_eq_of_short3 {ys : List (Seg P)} {i : Nat}
    {z0 : Center P} {leave : Seg P}
    (hz : Center.window? ys i (i + 3) = some z0)
    (hlv : ys[i + 3]? = some leave)
    (hnot : ¬ z0.extendsWith leave)
    (hloc : LocalJoinAltAt ys i) (past : List Nat) (j : Nat) :
    carryClass CarryNineParams.default ys past i j =
      if j = i + 3 then some 0 else none := by
  have hseed : carrySeed? CarryNineParams.default ys (carryStart CarryNineParams.default i) = some i := by
    simpa [carrySeed?, carryStart, CarryNineParams.default] using firstSeedFrom_eq_self_of_window3 hz
  have hcap : Center.window? ys i (i + 9) = none :=
    window?_none_of_not_extendsWith_fourth hz hlv hnot (by omega)
  have hpull : earlyTimingPullback ys i j = false :=
    earlyTimingPullback_false_of_short3 hz hlv hnot hloc j
  have hlen4 : i + 4 ≤ ys.length := by
    have := (List.getElem?_eq_some_iff.mp hlv).1; omega
  unfold carryClass
  rw [hseed]
  simp only [Option.bind_eq_bind, Option.bind_some, hcap, Option.isSome_none, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, hpull, Bool.false_and]
  by_cases hj : j = i + 3
  · subst hj
    have hcond : ((i + 3 > ys.length) || (i + 3 < i + 3)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hncap : ¬ (i + 9 ≤ i + 3) := by omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hncap, CarryNineParams.default,
      hz, hlv, decide_eq_true hnot]
  · simp only [hj, ↓reduceIte]
    by_cases hbad : j > ys.length ∨ j < i + 3
    · have hcond : (decide (j > ys.length) || decide (j < i + 3)) = true := by
        simp [hbad]
      simp [hcond]
    · have hcond : (decide (j > ys.length) || decide (j < i + 3)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      by_cases hge9 : i + 9 ≤ j
      · simp [hge9]
      · have hwj : Center.window? ys i j = none :=
          window?_none_of_not_extendsWith_fourth hz hlv hnot (by omega)
        simp [hge9, CarryNineParams.default, hwj]

/-- 推论（评分唯一）：同条件下，`carryScore` 仅在 `j = i + 3` 处返回 `some 0`，其余 `j` 皆返回 `none`。 -/
theorem carryScore_eq_of_short3 {ys : List (Seg P)} {i : Nat}
    {z0 : Center P} {leave : Seg P}
    (hz : Center.window? ys i (i + 3) = some z0)
    (hlv : ys[i + 3]? = some leave)
    (hnot : ¬ z0.extendsWith leave)
    (hloc : LocalJoinAltAt ys i) (past : List Nat) (j : Nat) :
    carryScore CarryNineParams.default ys past i j =
      if j = i + 3 then some 0 else none := by
  unfold carryScore
  rw [carryClass_eq_of_short3 hz hlv hnot hloc past j]
  by_cases hj : j = i + 3 <;> simp [hj]

/-- 推论（占优块尾唯一）：同条件下，任意层深 `k` 与任意既往切点表 `past` 下，
唯一占优块尾恒为 `[i + 3]`。 -/
theorem winners_eq_short3_of_causes {ys : List (Seg P)} {i : Nat}
    {z0 : Center P} {leave : Seg P}
    (hz : Center.window? ys i (i + 3) = some z0)
    (hlv : ys[i + 3]? = some leave)
    (hnot : ¬ z0.extendsWith leave)
    (hloc : LocalJoinAltAt ys i) (k : Nat) (past : List Nat) :
    winners (carryNineRule CarryNineParams.default) k ys past i = [i + 3] := by
  have hsc : ∀ t, carryScore CarryNineParams.default ys past i t =
      if t = i + 3 then some 0 else none :=
    carryScore_eq_of_short3 hz hlv hnot hloc past
  have hlen4 : i + 4 ≤ ys.length := by
    have := (List.getElem?_eq_some_iff.mp hlv).1; omega
  have hmem : (i + 3, 0) ∈ (carryNineRule CarryNineParams.default).ends k ys past i := by
    apply List.mem_filterMap.mpr
    refine ⟨i + 3, List.mem_range.mpr (by omega), ?_⟩
    simp [carryNineRule, hsc (i + 3)]
  have hpref : (carryNineRule CarryNineParams.default).preferred k ys past i (i + 3) = true := by
    unfold BlockRule.preferred
    simp only [carryNineRule, hsc (i + 3), ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro q hq
    obtain ⟨_, _, hr⟩ := mem_ends _ k ys hq
    change carryScore CarryNineParams.default ys past i q.1 = some q.2 at hr
    rw [hsc q.1] at hr
    split at hr
    · simp only [Option.some.injEq] at hr; omega
    · cases hr
  have hwin_mem : i + 3 ∈ winners (carryNineRule CarryNineParams.default) k ys past i :=
    List.mem_map.mpr ⟨(i + 3, 0), List.mem_filter.mpr ⟨hmem, hpref⟩, rfl⟩
  have hne : (carryNineRule CarryNineParams.default).ends k ys past i ≠ [] :=
    List.ne_nil_of_mem hmem
  have hlen1 : (winners (carryNineRule CarryNineParams.default) k ys past i).length = 1 := by
    simpa [winners] using carry_det k ys past i hne
  obtain ⟨j', hj'⟩ := List.length_eq_one_iff.mp hlen1
  rw [hj'] at hwin_mem ⊢
  simp only [List.mem_singleton] at hwin_mem
  subst hwin_mem
  rfl

/-- 推论：满足 `isShortThreeBreak ys i (i + 3)` 时，无需任何外部 `Zigzag` 前提，
任意层深 `k` 与任意既往切点表 `past` 下唯一占优块尾恒为 `[i + 3]`。 -/
theorem winners_eq_short3_of_isShortThreeBreak {ys : List (Seg P)} {i : Nat}
    (hb : isShortThreeBreak ys i (i + 3) = true) (k : Nat) (past : List Nat) :
    winners (carryNineRule CarryNineParams.default) k ys past i = [i + 3] := by
  unfold isShortThreeBreak at hb
  simp only [beq_self_eq_true, Bool.true_and] at hb
  cases hz : Center.window? ys i (i + 3) with
  | none => simp [hz] at hb
  | some z0 =>
    cases hs2 : ys[i + 2]? with
    | none => simp [hz, hs2] at hb
    | some s2 =>
      cases hlv : ys[i + 3]? with
      | none => simp [hz, hs2, hlv] at hb
      | some leave =>
        simp only [hz, hs2, hlv, Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨⟨hnot, hd23⟩, hjoin⟩ := hb
        have hloc : LocalJoinAltAt ys i := by
          intro h3
          have h2eq : ys[i + 2]'(by omega) = s2 := by
            rw [List.getElem?_eq_getElem (by omega)] at hs2
            exact Option.some.inj hs2
          have h3eq : ys[i + 3]'h3 = leave := by
            rw [List.getElem?_eq_getElem h3] at hlv
            exact Option.some.inj hlv
          simpa only [h2eq, h3eq] using And.intro hd23 hjoin
        exact winners_eq_short3_of_causes hz hlv hnot hloc k past

/-- `isShortThreeBreak` 对任意段列前缀延长无条件单调保持。 -/
theorem isShortThreeBreak_prefix {xs ys : List (Seg P)} (hpre : xs <+: ys) {i j : Nat}
    (hb : isShortThreeBreak xs i j = true) :
    isShortThreeBreak ys i j = true := by
  unfold isShortThreeBreak at hb ⊢
  simp only [Bool.and_eq_true, beq_iff_eq] at hb ⊢
  obtain ⟨rfl, hm⟩ := hb
  refine ⟨rfl, ?_⟩
  cases hz : Center.window? xs i (i + 3) with
  | none => simp [hz] at hm
  | some z0 =>
    cases hs2 : xs[i + 2]? with
    | none => simp [hz, hs2] at hm
    | some s2 =>
      cases hlv : xs[i + 3]? with
      | none => simp [hz, hs2, hlv] at hm
      | some leave =>
        have hlt : i + 3 < xs.length := (List.getElem?_eq_some_iff.mp hlv).1
        have hwy : Center.window? ys i (i + 3) = some z0 := by
          rw [window?_prefix hpre (by omega), hz]
        have hs2y : ys[i + 2]? = some s2 := by
          rw [← getElem?_of_prefix hpre (by omega), hs2]
        have hlvy : ys[i + 3]? = some leave := by
          rw [← getElem?_of_prefix hpre hlt, hlv]
        simp only [hz, hs2, hlv] at hm
        simp only [hwy, hs2y, hlvy]
        exact hm

/-- 辅助引理：在 `xs.take (i + 4)` 上，对任何 `t`，`earlyTimingPullback (xs.take (i + 4)) i t = false`。 -/
theorem earlyTimingPullback_take4_false (xs : List (Seg P)) (i t : Nat) :
    earlyTimingPullback (xs.take (i + 4)) i t = false := by
  unfold earlyTimingPullback
  apply List.any_eq_false.mpr
  intro extra _
  cases hw : Center.window? ((xs.take (i + 4)).take t) i (i + 3 + extra) with
  | none => simp
  | some z =>
    have hcov := window?_cover hw
    have hdep (d : Dir) : z.departureIndex? d ((xs.take (i + 4)).take t) = none := by
      unfold Center.departureIndex?
      cases hf : [z.stop - 1, z.stop].find? (z.thirdAt d ((xs.take (i + 4)).take t)) with
      | none => rfl
      | some k =>
        exfalso
        have ht := List.find?_some hf
        have hge : i + 3 ≤ k := by rw [← hcov.1]; exact thirdAt_imp_start_add_three_le ht
        have hsh := thirdAt_imp_thirdShapeAt ht
        have hk1 : k + 1 < ((xs.take (i + 4)).take t).length := by
          cases d with
          | up =>
            obtain ⟨_, _, _, _, hbk, _, _⟩ := (thirdShapeAt_up_iff z _ k).mp hsh
            exact (List.getElem?_eq_some_iff.mp hbk).1
          | down =>
            obtain ⟨_, _, _, _, hbk, _, _⟩ := (thirdShapeAt_down_iff z _ k).mp hsh
            exact (List.getElem?_eq_some_iff.mp hbk).1
        simp only [List.length_take] at hk1
        omega
    simp [hdep .up, hdep .down]

/-- 成因刻画（正向）：在 `xs.take (i + 4)` 上唯一占优块尾为 `[i + 3]` 时，
必满足首三段成核且第 4 段不触核（不依赖共端或交替前提）。 -/
theorem take4_winners_causes {xs : List (Seg P)} {k i : Nat} {past : List Nat}
    (hw : winners (carryNineRule CarryNineParams.default) k (xs.take (i + 4)) past i = [i + 3]) :
    ∃ (z0 : Center P) (leave : Seg P),
      Center.window? xs i (i + 3) = some z0 ∧ xs[i + 3]? = some leave ∧ ¬ z0.extendsWith leave := by
  obtain ⟨sc, hm⟩ := winner_mem _ k (xs.take (i + 4)) hw
  obtain ⟨_, _, hr⟩ := mem_ends _ k (xs.take (i + 4)) hm
  change carryScore CarryNineParams.default (xs.take (i + 4)) past i (i + 3) = some sc at hr
  unfold carryScore at hr
  cases hc : carryClass CarryNineParams.default (xs.take (i + 4)) past i (i + 3) with
  | none => simp [hc] at hr
  | some c =>
    unfold carryClass at hc
    cases hs : carrySeed? CarryNineParams.default (xs.take (i + 4)) (carryStart CarryNineParams.default i) with
    | none => simp [hs] at hc
    | some seed =>
      have hsinfo := carrySeed?_info hs
      have hge : i ≤ seed := by simpa [carryStart, CarryNineParams.default] using hsinfo.1
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at hc
      split at hc
      · cases hc
      · rename_i hok
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hok
        have hseed_eq : seed = i := by omega
        subst seed
        have hncap : ¬ (i + 9 ≤ i + 3) := by omega
        have hpull := earlyTimingPullback_take4_false xs i (i + 3)
        simp only [hncap, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hpull,
          CarryNineParams.default] at hc
        cases hwin : Center.window? (xs.take (i + 4)) i (i + 3) with
        | none => simp [hwin] at hc
        | some z0 =>
          cases hlv : (xs.take (i + 4))[i + 3]? with
          | none => simp [hwin, hlv] at hc
          | some leave =>
            simp only [hwin, hlv] at hc
            by_cases hnot : decide (¬ z0.extendsWith leave) = true
            · have hlt : i + 3 < (xs.take (i + 4)).length := (List.getElem?_eq_some_iff.mp hlv).1
              have hwy : Center.window? xs i (i + 3) = some z0 := by
                rw [window?_prefix (List.take_prefix (i + 4) xs) (by omega), hwin]
              have hlvy : xs[i + 3]? = some leave := by
                rw [← getElem?_of_prefix (List.take_prefix (i + 4) xs) hlt, hlv]
              exact ⟨z0, leave, hwy, hlvy, of_decide_eq_true hnot⟩
            · simp only [hnot] at hc
              cases hc

/-- 成因刻画（反向）：满足首三段成核且第 4 段即脱核时，在 `xs.take (i + 4)` 上
唯一占优块尾恒为 `[i + 3]`（无需共端或交替前提）。 -/
theorem winners_take4_of_causes {xs : List (Seg P)} {i : Nat}
    {z0 : Center P} {leave : Seg P}
    (hz : Center.window? xs i (i + 3) = some z0)
    (hlv : xs[i + 3]? = some leave)
    (hnot : ¬ z0.extendsWith leave) (k : Nat) (past : List Nat) :
    winners (carryNineRule CarryNineParams.default) k (xs.take (i + 4)) past i = [i + 3] := by
  have hlt : i + 3 < xs.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hlen4 : (xs.take (i + 4)).length = i + 4 := by simp; omega
  have hw4 : Center.window? (xs.take (i + 4)) i (i + 3) = some z0 := by
    rw [← window?_prefix (List.take_prefix (i + 4) xs) (by omega), hz]
  have hlv4 : (xs.take (i + 4))[i + 3]? = some leave := by
    rw [getElem?_of_prefix (List.take_prefix (i + 4) xs) (by omega), hlv]
  have hseed : carrySeed? CarryNineParams.default (xs.take (i + 4))
      (carryStart CarryNineParams.default i) = some i := by
    simpa [carrySeed?, carryStart, CarryNineParams.default] using firstSeedFrom_eq_self_of_window3 hw4
  have hcls : ∀ t, carryClass CarryNineParams.default (xs.take (i + 4)) past i t =
      if t = i + 3 then some 0 else none := by
    intro t
    have hcap : Center.window? (xs.take (i + 4)) i (i + 9) = none :=
      window?_none_of_not_extendsWith_fourth hw4 hlv4 hnot (by omega)
    have hpull := earlyTimingPullback_take4_false xs i t
    unfold carryClass
    rw [hseed]
    simp only [Option.bind_eq_bind, Option.bind_some, hcap, Option.isSome_none, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, hpull, Bool.false_and]
    by_cases ht : t = i + 3
    · subst ht
      have hcond : (decide (i + 3 > (xs.take (i + 4)).length) || decide (i + 3 < i + 3)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      have hncap : ¬ (i + 9 ≤ i + 3) := by omega
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, hncap, CarryNineParams.default,
        hw4, hlv4, decide_eq_true hnot]
    · simp only [ht, ↓reduceIte]
      by_cases hbad : t > (xs.take (i + 4)).length ∨ t < i + 3
      · have hcond : (decide (t > (xs.take (i + 4)).length) || decide (t < i + 3)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact hbad
        simp only [hcond, ↓reduceIte]
      · have hcond : (decide (t > (xs.take (i + 4)).length) || decide (t < i + 3)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        have hncap : ¬ (i + 9 ≤ t) := by omega
        have hwt : Center.window? (xs.take (i + 4)) i t = none :=
          window?_none_of_not_extendsWith_fourth hw4 hlv4 hnot (by omega)
        simp [hncap, CarryNineParams.default, hwt]
  have hsc : ∀ t, carryScore CarryNineParams.default (xs.take (i + 4)) past i t =
      if t = i + 3 then some 0 else none := by
    intro t
    unfold carryScore
    rw [hcls t]
    by_cases ht : t = i + 3 <;> simp [ht]
  have hmem : (i + 3, 0) ∈ (carryNineRule CarryNineParams.default).ends k (xs.take (i + 4)) past i := by
    apply List.mem_filterMap.mpr
    refine ⟨i + 3, List.mem_range.mpr (by omega), ?_⟩
    simp [carryNineRule, hsc (i + 3)]
  have hpref : (carryNineRule CarryNineParams.default).preferred k (xs.take (i + 4)) past i (i + 3) = true := by
    unfold BlockRule.preferred
    simp only [carryNineRule, hsc (i + 3), ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro q hq
    obtain ⟨_, _, hr⟩ := mem_ends _ k (xs.take (i + 4)) hq
    change carryScore CarryNineParams.default (xs.take (i + 4)) past i q.1 = some q.2 at hr
    rw [hsc q.1] at hr
    split at hr
    · simp only [Option.some.injEq] at hr; omega
    · cases hr
  have hwin_mem : i + 3 ∈ winners (carryNineRule CarryNineParams.default) k (xs.take (i + 4)) past i :=
    List.mem_map.mpr ⟨(i + 3, 0), List.mem_filter.mpr ⟨hmem, hpref⟩, rfl⟩
  have hne : (carryNineRule CarryNineParams.default).ends k (xs.take (i + 4)) past i ≠ [] :=
    List.ne_nil_of_mem hmem
  have hlen1 : (winners (carryNineRule CarryNineParams.default) k (xs.take (i + 4)) past i).length = 1 := by
    simpa [winners] using carry_det k (xs.take (i + 4)) past i hne
  obtain ⟨j', hj'⟩ := List.length_eq_one_iff.mp hlen1
  rw [hj'] at hwin_mem ⊢
  simp only [List.mem_singleton] at hwin_mem
  subst hwin_mem
  rfl

/-- 辅助引理：`walkRow` 的首元等于 `some j` 当且仅当 `winners` 等于 `[j]`。 -/
theorem walkRow_head?_eq_some_iff (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i j : Nat) :
    (walkRow r k xs past i).head? = some j ↔ winners r k xs past i = [j] := by
  constructor
  · intro h
    rw [walkRow] at h
    split at h
    · rename_i j' hw
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact hw
    · simp at h
  · intro hw
    rw [walkRow_cons r k xs hw]
    rfl

/-! ## 四、一般 3 段脱核稳定定理（极小前提版与主线 `Zigzag` 版） -/

/-- 核心定理（极小前提，任意位置 `i`、任意历史与层深，不要求延拓段共端或交替）：
若 `xs <+: ys`、`xs` 在位置 `i` 满足 `LocalJoinAltAt`（仅要求第 3、4 段共端且方向相反），
且 4 段前缀 `xs.take (i + 4)` 上默认九段规则从 `i` 起的首块为 `i + 3`，
则在任意延长 `ys` 上、任意层深 `k'` 与任意既往切点表 `past'` 下，唯一占优块尾恒为 `[i + 3]`，
`walkRow` 从 `i` 起的首块恒为 `i + 3`。 -/
theorem short3_stable_of_localJoinAltAt {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {i : Nat} (hloc : LocalJoinAltAt xs i) (k k' : Nat) (past past' : List Nat)
    (h4 : (walkRow (carryNineRule CarryNineParams.default) k (xs.take (i + 4)) past i).head? =
      some (i + 3)) :
    winners (carryNineRule CarryNineParams.default) k' ys past' i = [i + 3] ∧
      (walkRow (carryNineRule CarryNineParams.default) k' ys past' i).head? = some (i + 3) := by
  have hw4 := (walkRow_head?_eq_some_iff _ k (xs.take (i + 4)) past i (i + 3)).mp h4
  obtain ⟨z0, leave, hz, hlv, hnot⟩ := take4_winners_causes hw4
  have hlt : i + 3 < xs.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hwy : Center.window? ys i (i + 3) = some z0 := by
    rw [window?_prefix hpre (by omega), hz]
  have hlvy : ys[i + 3]? = some leave := by
    rw [← getElem?_of_prefix hpre hlt, hlv]
  have hlocy := localJoinAltAt_of_prefix_long hpre hlt hloc
  have hwy_win := winners_eq_short3_of_causes hwy hlvy hnot hlocy k' past'
  exact ⟨hwy_win, (walkRow_head?_eq_some_iff _ k' ys past' i (i + 3)).mpr hwy_win⟩

/-- 核心定理（主线 `Zigzag` 版，任意位置 `i`、任意历史与层深）：
对任意线性序上的共端交替段列 `xs : Zigzag P` 及其任意一般段列延长 `ys`（`xs.toAltSeq.items <+: ys`），
若 `xs.toAltSeq.items.take (i + 4)` 上默认九段规则从 `i` 起的首块为 `i + 3`，
则在 `ys` 上从 `i` 起、任意层深与任意既往切点表下的首块仍是 `i + 3`。 -/
theorem walkRow_head_short3_stable_zigzag {xs : Zigzag P} {ys : List (Seg P)}
    (hpre : xs.toAltSeq.items <+: ys) (i k k' : Nat) (past past' : List Nat)
    (h4 : (walkRow (carryNineRule CarryNineParams.default) k
      (xs.toAltSeq.items.take (i + 4)) past i).head? = some (i + 3)) :
    (walkRow (carryNineRule CarryNineParams.default) k' ys past' i).head? = some (i + 3) :=
  (short3_stable_of_localJoinAltAt hpre (zigzag_localJoinAltAt xs i) k k' past past' h4).2

/-- 推论（主线 `Zigzag` 任意 `4 ≤ n` 前缀形式）：
若 `ys : Zigzag P` 的 4 段前缀上默认九段规则从 0 起的第一块为 3，
则对任意 `4 ≤ n`（特别地对一切 `4 ≤ n ≤ ys.toAltSeq.items.length`），
`ys.toAltSeq.items.take n` 的第一块仍为 3。 -/
theorem walkRow_head_short3_take_stable (ys : Zigzag P)
    (h4 : (walkRow (carryNineRule CarryNineParams.default) 0
      (ys.toAltSeq.items.take 4) [] 0).head? = some 3)
    {n : Nat} (hn : 4 ≤ n) :
    (walkRow (carryNineRule CarryNineParams.default) 0
      (ys.toAltSeq.items.take n) [] 0).head? = some 3 := by
  have htake : (ys.toAltSeq.items.take n).take 4 = ys.toAltSeq.items.take 4 := by
    rw [List.take_take, Nat.min_eq_left hn]
  have hpre : ys.toAltSeq.items.take 4 <+: ys.toAltSeq.items.take n := by
    rw [← htake]
    exact List.take_prefix 4 (ys.toAltSeq.items.take n)
  have hloc : LocalJoinAltAt (ys.toAltSeq.items.take 4) 0 := by
    intro h3
    have h3' : 3 < ys.toAltSeq.items.length := by
      simp only [List.length_take] at h3; omega
    have h0 := zigzag_localJoinAltAt ys 0 h3'
    simpa [List.getElem_take] using h0
  have h4' : (walkRow (carryNineRule CarryNineParams.default) 0
      ((ys.toAltSeq.items.take 4).take 4) [] 0).head? = some 3 := by
    simpa [List.take_take] using h4
  exact (short3_stable_of_localJoinAltAt hpre hloc 0 0 [] [] h4').2

/-! ## 五、更宽确认条件、更宽行走与更宽已确认塔（任意段列无条件稳定） -/

/-- 在满足 `LocalJoinAltAt xs i`（特别地对任意 `Zigzag`）时，`widerConfirmed` 精确等价于：
原 `confirmed`，或块尾等于 `i + 3` 且在 `xs.take (i + 4)` 上 `walkRow` 首块已为 `i + 3`。 -/
theorem widerConfirmed_iff_take4_of_localJoinAltAt {xs : List (Seg P)} {i : Nat}
    (hloc : LocalJoinAltAt xs i) (k : Nat) (past : List Nat) (j : Nat) :
    widerConfirmed k xs past i j = true ↔
      (carryNineRule CarryNineParams.default).confirmed k xs past i j = true ∨
        (j = i + 3 ∧
          (walkRow (carryNineRule CarryNineParams.default) k (xs.take (i + 4)) past i).head? =
            some (i + 3)) := by
  unfold widerConfirmed
  simp only [Bool.or_eq_true]
  constructor
  · rintro (hc | hb)
    · exact Or.inl hc
    · unfold isShortThreeBreak at hb
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      obtain ⟨rfl, hm⟩ := hb
      cases hz : Center.window? xs i (i + 3) with
      | none => simp [hz] at hm
      | some z0 =>
        cases hs2 : xs[i + 2]? with
        | none => simp [hz, hs2] at hm
        | some s2 =>
          cases hlv : xs[i + 3]? with
          | none => simp [hz, hs2, hlv] at hm
          | some leave =>
            simp only [hz, hs2, hlv, Bool.and_eq_true, decide_eq_true_eq] at hm
            exact Or.inr ⟨rfl, (walkRow_head?_eq_some_iff _ k (xs.take (i + 4)) past i (i + 3)).mpr
              (winners_take4_of_causes hz hlv hm.1.1 k past)⟩
  · rintro (hc | ⟨rfl, h4⟩)
    · exact Or.inl hc
    · right
      obtain ⟨z0, leave, hz, hlv, hnot⟩ :=
        take4_winners_causes ((walkRow_head?_eq_some_iff _ k (xs.take (i + 4)) past i (i + 3)).mp h4)
      have h3 : i + 3 < xs.length := (List.getElem?_eq_some_iff.mp hlv).1
      obtain ⟨hd23, hjoin⟩ := hloc h3
      have hs2 : xs[i + 2]? = some (xs[i + 2]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have hlv_eq : leave = xs[i + 3]'h3 := by
        rw [List.getElem?_eq_getElem h3] at hlv
        exact Option.some.inj hlv.symm
      subst hlv_eq
      unfold isShortThreeBreak
      simp only [beq_self_eq_true, Bool.true_and, hz, hs2, hlv, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hnot, hd23⟩, hjoin⟩

/-- 主线 `Zigzag` 上 `widerConfirmed` 的窗口等价刻画。 -/
theorem widerConfirmed_iff_take4_zigzag (z : Zigzag P) (k : Nat) (past : List Nat) (i j : Nat) :
    widerConfirmed k z.toAltSeq.items past i j = true ↔
      (carryNineRule CarryNineParams.default).confirmed k z.toAltSeq.items past i j = true ∨
        (j = i + 3 ∧
          (walkRow (carryNineRule CarryNineParams.default) k
            (z.toAltSeq.items.take (i + 4)) past i).head? = some (i + 3)) :=
  widerConfirmed_iff_take4_of_localJoinAltAt (zigzag_localJoinAltAt z i) k past j

/-- 原确认条件蕴含更宽确认条件。 -/
theorem widerConfirmed_of_confirmed {k : Nat} {xs : List (Seg P)} {past : List Nat} {i j : Nat}
    (hc : (carryNineRule CarryNineParams.default).confirmed k xs past i j = true) :
    widerConfirmed k xs past i j = true := by
  simp [widerConfirmed, hc]

/-- 辅助引理：`widerConfirmedWalk` 要么为空，要么是唯一占优且满足 `widerConfirmed` 的一步接着递归。 -/
theorem widerConfirmedWalk_cases (k : Nat) (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    widerConfirmedWalk k xs past i = [] ∨
      ∃ j, winners (carryNineRule CarryNineParams.default) k xs past i = [j] ∧
        widerConfirmed k xs past i j = true ∧
        widerConfirmedWalk k xs past i = j :: widerConfirmedWalk k xs (i :: past) j := by
  rw [widerConfirmedWalk]
  split
  · rename_i j hw
    by_cases hc : widerConfirmed k xs past i j = true
    · refine Or.inr ⟨j, hw, hc, ?_⟩
      simp only [hc, ↓reduceIte]
    · left
      simp [hc]
  · exact Or.inl rfl

/-- 同一段列上，`widerConfirmedWalk` 是 `walkRow` 的前缀。 -/
theorem widerConfirmedWalk_prefix_walkRow (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) :
    widerConfirmedWalk k xs past i <+:
      walkRow (carryNineRule CarryNineParams.default) k xs past i := by
  rcases widerConfirmedWalk_cases k xs past i with h | ⟨j, hw, _, h⟩
  · rw [h]; exact List.nil_prefix
  · obtain ⟨_, hm⟩ := winner_mem _ k xs hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
    rw [h, walkRow_cons _ k xs hw]
    exact List.cons_prefix_cons.mpr ⟨rfl, widerConfirmedWalk_prefix_walkRow k xs (i :: past) j⟩
termination_by xs.length - i

/-- 同一段列上，原 `confirmedWalk` 始终是 `widerConfirmedWalk` 的前缀。 -/
theorem confirmedWalk_prefix_widerConfirmedWalk (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) :
    confirmedWalk (carryNineRule CarryNineParams.default) k xs past i <+:
      widerConfirmedWalk k xs past i := by
  rcases confirmedWalk_cases (carryNineRule CarryNineParams.default) k xs past i with
      h | ⟨j, hw, hc, h⟩
  · rw [h]; exact List.nil_prefix
  · obtain ⟨_, hm⟩ := winner_mem _ k xs hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
    have hwc : widerConfirmed k xs past i j = true := widerConfirmed_of_confirmed hc
    have hstep : widerConfirmedWalk k xs past i = j :: widerConfirmedWalk k xs (i :: past) j := by
      rcases widerConfirmedWalk_cases k xs past i with hw0 | ⟨j', hw', _, h'⟩
      · rw [widerConfirmedWalk] at hw0
        split at hw0
        · rename_i j'' h''
          rw [hw] at h''
          simp only [List.cons.injEq, and_true] at h''
          subst h''
          simp [hwc] at hw0
        · rename_i hne
          exact False.elim (hne j hw)
      · rw [hw] at hw'
        simp only [List.cons.injEq, and_true] at hw'
        subst hw'
        exact h'
    rw [h, hstep]
    exact List.cons_prefix_cons.mpr ⟨rfl, confirmedWalk_prefix_widerConfirmedWalk k xs (i :: past) j⟩
termination_by xs.length - i

/-- 同一段列上，原 `confirmedRow` 始终是 `widerConfirmedRow` 的前缀。 -/
theorem confirmedRow_prefix_widerConfirmedRow (k : Nat) (xs : List (Seg P)) :
    confirmedRow (carryNineRule CarryNineParams.default) k xs <+: widerConfirmedRow k xs :=
  confirmedWalk_prefix_widerConfirmedWalk k xs [] 0

/-- 辅助引理：`widerConfirmedWalk` 从 `i ≤ xs.length` 出发严格递增且不越界。 -/
theorem widerConfirmedWalk_geometry (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) (hi : i ≤ xs.length) :
    (i :: widerConfirmedWalk k xs past i).IsChain (· < ·) ∧
      ∀ a ∈ i :: widerConfirmedWalk k xs past i, a ≤ xs.length := by
  rcases widerConfirmedWalk_cases k xs past i with h | ⟨j, hw, _, h⟩
  · rw [h]; exact ⟨.singleton _, by simpa⟩
  · obtain ⟨_, hm⟩ := winner_mem _ k xs hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
    obtain ⟨ch, bd⟩ := widerConfirmedWalk_geometry k xs (i :: past) j hjlen
    rw [h]
    exact ⟨.cons_cons hij ch, by simpa using And.intro hi bd⟩
termination_by xs.length - i

/-- 单步稳定（无须 `Zigzag` 前提）：对任意段列 `xs <+: ys`，`xs` 上满足 `widerConfirmed`
的唯一占优块尾 `j` 在 `ys` 上仍是唯一占优块尾，且仍满足 `widerConfirmed`。 -/
theorem widerConfirmed_winners_stable (k : Nat) {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {past : List Nat} {i j : Nat}
    (hw : winners (carryNineRule CarryNineParams.default) k xs past i = [j])
    (hc : widerConfirmed k xs past i j = true) :
    winners (carryNineRule CarryNineParams.default) k ys past i = [j] ∧
      widerConfirmed k ys past i j = true := by
  unfold widerConfirmed at hc
  rcases Bool.or_eq_true_iff.mp hc with horig | hshort
  · obtain ⟨hwy, hcy⟩ := winners_stable (carryNine_interfaceLaws _) carry_det k hpre hw horig
    exact ⟨hwy, widerConfirmed_of_confirmed hcy⟩
  · have hj : j = i + 3 := by
      unfold isShortThreeBreak at hshort
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hshort).1
    subst hj
    have hshort_y := isShortThreeBreak_prefix hpre hshort
    have hwy := winners_eq_short3_of_isShortThreeBreak hshort_y k past
    exact ⟨hwy, by simp [widerConfirmed, hshort_y]⟩

/-- 行走稳定（任意段列）：`xs <+: ys` 时，`xs` 上的 `widerConfirmedWalk` 同时是
`ys` 上 `walkRow` 与 `widerConfirmedWalk` 的前缀。 -/
theorem widerConfirmedWalk_stable (k : Nat) {xs ys : List (Seg P)} (hpre : xs <+: ys)
    (past : List Nat) (i : Nat) :
    widerConfirmedWalk k xs past i <+:
        walkRow (carryNineRule CarryNineParams.default) k ys past i ∧
      widerConfirmedWalk k xs past i <+: widerConfirmedWalk k ys past i := by
  rcases widerConfirmedWalk_cases k xs past i with h | ⟨j, hw, hc, h⟩
  · rw [h]; exact ⟨List.nil_prefix, List.nil_prefix⟩
  · obtain ⟨_, hm⟩ := winner_mem _ k xs hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
    obtain ⟨hwy, hcy⟩ := widerConfirmed_winners_stable k hpre hw hc
    obtain ⟨ih1, ih2⟩ := widerConfirmedWalk_stable k hpre (i :: past) j
    have hy_step : widerConfirmedWalk k ys past i = j :: widerConfirmedWalk k ys (i :: past) j := by
      rcases widerConfirmedWalk_cases k ys past i with hy | ⟨j', hw', _, hy⟩
      · rw [widerConfirmedWalk] at hy
        split at hy
        · rename_i j'' h''
          rw [hwy] at h''
          simp only [List.cons.injEq, and_true] at h''
          subst h''
          simp [hcy] at hy
        · rename_i hne
          exact False.elim (hne j hwy)
      · rw [hwy] at hw'
        simp only [List.cons.injEq, and_true] at hw'
        subst hw'
        exact hy
    rw [h, hy_step, walkRow_cons _ k ys hwy]
    exact ⟨List.cons_prefix_cons.mpr ⟨rfl, ih1⟩, List.cons_prefix_cons.mpr ⟨rfl, ih2⟩⟩
termination_by xs.length - i

/-- 单行稳定（任意段列）：`xs <+: ys` 时，`widerConfirmedRow k xs` 同时是
`walkRow (carryNineRule CarryNineParams.default) k ys [] 0` 与 `widerConfirmedRow k ys` 的前缀。 -/
theorem widerConfirmedRow_stable (k : Nat) {xs ys : List (Seg P)} (hpre : xs <+: ys) :
    widerConfirmedRow k xs <+:
        walkRow (carryNineRule CarryNineParams.default) k ys [] 0 ∧
      widerConfirmedRow k xs <+: widerConfirmedRow k ys :=
  widerConfirmedWalk_stable k hpre [] 0

/-- 高层逐层稳定（阶段形式，任意段列）：两良构阶段的段列与原始边界分别成前缀、
燃料不多于对方时，`widerConfirmedCutsGo` 每一行都是对方规范塔与对方更宽已确认塔对应行的前缀。 -/
theorem widerConfirmedCutsGo_stable {dir : CoarseDirPolicy} :
    ∀ (fuel fuel' k : Nat) {n n' : Nat} (s s' : Stage P), Good n s → Good n' s' →
      s.items <+: s'.items → s.raw <+: s'.raw → fuel ≤ fuel' →
      ∀ (m : Nat) (row : List Nat), (widerConfirmedCutsGo dir k s fuel)[m]? = some row →
        (∃ row', (canonicalCutsGo (carryNineRule CarryNineParams.default) dir k s' fuel')[m]? =
            some row' ∧ row <+: row') ∧
        (∃ row', (widerConfirmedCutsGo dir k s' fuel')[m]? = some row' ∧ row <+: row')
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [widerConfirmedCutsGo] at h
  | f + 1, fuel', k, n, n', s, s', g, g', hi, hr, hf, m, row, h => by
    obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
    cases hwc : widerConfirmedRow k s.items with
    | nil => simp [widerConfirmedCutsGo, hwc] at h
    | cons j js =>
      have geo := widerConfirmedWalk_geometry k s.items [] 0 (Nat.zero_le _)
      change (0 :: widerConfirmedRow k s.items).IsChain _ ∧
        ∀ a ∈ 0 :: widerConfirmedRow k s.items, _ at geo
      rw [hwc] at geo
      have hstab := widerConfirmedRow_stable k hi
      have hpw := hstab.1
      rw [hwc] at hpw
      obtain ⟨tw, hw⟩ := hpw
      have geoW := walkRow_geometry carry_det k s'.items dir (past := []) (Nat.zero_le _)
      rw [← hw] at geoW
      have hpc := hstab.2
      rw [hwc] at hpc
      obtain ⟨tc, hcc⟩ := hpc
      have geoC := widerConfirmedWalk_geometry k s'.items [] 0 (Nat.zero_le _)
      change (0 :: widerConfirmedRow k s'.items).IsChain _ ∧
        ∀ a ∈ 0 :: widerConfirmedRow k s'.items, _ at geoC
      rw [← hcc] at geoC
      obtain ⟨bs, bsW, asc, ascW, good, goodW, pbW, prW⟩ :=
        ascend_prefix dir g g' hi hr (List.prefix_append js tw) geo.1 geo.2 geoW.1 geoW.2
      obtain ⟨bs2, bsC, asc2, ascC, _, goodC, pbC, prC⟩ :=
        ascend_prefix dir g g' hi hr (List.prefix_append js tc) geo.1 geo.2 geoC.1 geoC.2
      rw [asc] at asc2
      simp only [Option.some.injEq, Prod.mk.injEq, Stage.mk.injEq, true_and, and_true] at asc2
      subst asc2
      have hL : widerConfirmedCutsGo dir k s (f + 1) =
          (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0) ::
            widerConfirmedCutsGo dir (k + 1)
              ⟨bs, (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0)⟩ f := by
        simp only [widerConfirmedCutsGo, hwc, asc]
      have hW : canonicalCutsGo (carryNineRule CarryNineParams.default) dir k s' (f' + 1) =
          (0 :: j :: (js ++ tw)).map (fun idx => s'.raw[idx]?.getD 0) ::
            canonicalCutsGo (carryNineRule CarryNineParams.default) dir (k + 1)
              ⟨bsW, (0 :: j :: (js ++ tw)).map (fun idx => s'.raw[idx]?.getD 0)⟩ f' := by
        simp only [canonicalCutsGo, ← hw, List.cons_append, ascW]
      have hC : widerConfirmedCutsGo dir k s' (f' + 1) =
          (0 :: j :: (js ++ tc)).map (fun idx => s'.raw[idx]?.getD 0) ::
            widerConfirmedCutsGo dir (k + 1)
              ⟨bsC, (0 :: j :: (js ++ tc)).map (fun idx => s'.raw[idx]?.getD 0)⟩ f' := by
        simp only [widerConfirmedCutsGo, ← hcc, List.cons_append, ascC]
      rw [hL] at h
      rw [hW, hC]
      cases m with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨⟨_, rfl, prW⟩, ⟨_, rfl, prC⟩⟩
      | succ m =>
        simp only [List.getElem?_cons_succ] at h ⊢
        exact ⟨(widerConfirmedCutsGo_stable f f' (k + 1) _ _ good goodW pbW prW (by omega) m row h).1,
          (widerConfirmedCutsGo_stable f f' (k + 1) _ _ good goodC pbC prC (by omega) m row h).2⟩

/-- 整塔稳定（更宽已确认塔）：底层段列 `base.items <+: base'.items` 时，
`widerConfirmedCuts dir base` 的每一行都是延拓后规范塔 `canonicalCuts` 与
更宽已确认塔 `widerConfirmedCuts` 对应行的前缀。 -/
theorem widerConfirmedCuts_stable {dir : CoarseDirPolicy} {base base' : AltSeq P}
    (hp : base.items <+: base'.items) (m : Nat) {row : List Nat}
    (h : (widerConfirmedCuts dir base)[m]? = some row) :
    (∃ row', (canonicalCuts (carryNineRule CarryNineParams.default) dir base')[m]? =
        some row' ∧ row <+: row') ∧
      (∃ row', (widerConfirmedCuts dir base')[m]? = some row' ∧ row <+: row') :=
  widerConfirmedCutsGo_stable _ _ 0 _ _ (good_bottom base) (good_bottom base') hp
    (bottom_raw_prefix hp) hp.length_le m row h

/-- 阶段包含：同一良构阶段上，原 `confirmedCutsGo` 的每一行都是 `widerConfirmedCutsGo` 对应行的前缀。 -/
theorem confirmedCutsGo_prefix_widerConfirmedCutsGo {dir : CoarseDirPolicy} :
    ∀ (fuel k : Nat) {n : Nat} (s s' : Stage P), Good n s → Good n s' →
      s.items <+: s'.items → s.raw <+: s'.raw →
      ∀ (m : Nat) (row : List Nat),
        (confirmedCutsGo (carryNineRule CarryNineParams.default) dir k s fuel)[m]? = some row →
        ∃ row', (widerConfirmedCutsGo dir k s' fuel)[m]? = some row' ∧ row <+: row'
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [confirmedCutsGo] at h
  | f + 1, k, n, s, s', g, g', hi, hr, m, row, h => by
    cases hc : confirmedRow (carryNineRule CarryNineParams.default) k s.items with
    | nil => simp [confirmedCutsGo, hc] at h
    | cons j js =>
      have geo := confirmedWalk_geometry (carryNineRule CarryNineParams.default) k
        s.items [] 0 (Nat.zero_le _)
      change (0 :: confirmedRow (carryNineRule CarryNineParams.default) k s.items).IsChain _ ∧
        ∀ a ∈ 0 :: confirmedRow (carryNineRule CarryNineParams.default) k s.items, _ at geo
      rw [hc] at geo
      have hpw : confirmedRow (carryNineRule CarryNineParams.default) k s.items <+:
          widerConfirmedRow k s'.items :=
        List.IsPrefix.trans (confirmedRow_prefix_widerConfirmedRow k s.items)
          (widerConfirmedRow_stable k hi).2
      rw [hc] at hpw
      obtain ⟨tw, hw⟩ := hpw
      have geoW := widerConfirmedWalk_geometry k s'.items [] 0 (Nat.zero_le _)
      change (0 :: widerConfirmedRow k s'.items).IsChain _ ∧
        ∀ a ∈ 0 :: widerConfirmedRow k s'.items, _ at geoW
      rw [← hw] at geoW
      obtain ⟨bs, bsW, asc, ascW, good, goodW, pbW, prW⟩ :=
        ascend_prefix dir g g' hi hr (List.prefix_append js tw) geo.1 geo.2 geoW.1 geoW.2
      have hL : confirmedCutsGo (carryNineRule CarryNineParams.default) dir k s (f + 1) =
          (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0) ::
            confirmedCutsGo (carryNineRule CarryNineParams.default) dir (k + 1)
              ⟨bs, (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0)⟩ f := by
        simp only [confirmedCutsGo, hc, asc]
      have hW : widerConfirmedCutsGo dir k s' (f + 1) =
          (0 :: j :: (js ++ tw)).map (fun idx => s'.raw[idx]?.getD 0) ::
            widerConfirmedCutsGo dir (k + 1)
              ⟨bsW, (0 :: j :: (js ++ tw)).map (fun idx => s'.raw[idx]?.getD 0)⟩ f := by
        simp only [widerConfirmedCutsGo, ← hw, List.cons_append, ascW]
      rw [hL] at h
      rw [hW]
      cases m with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨_, rfl, prW⟩
      | succ m =>
        simp only [List.getElem?_cons_succ] at h ⊢
        exact confirmedCutsGo_prefix_widerConfirmedCutsGo f (k + 1) _ _ good goodW pbW prW m row h

/-- 整塔包含（宽于原已确认塔）：对任意底层 `AltSeq`，原 `confirmedCuts` 的每一行都是
`widerConfirmedCuts` 对应行的前缀。 -/
theorem confirmedCuts_prefix_widerConfirmedCuts {dir : CoarseDirPolicy} (base : AltSeq P)
    (m : Nat) {row : List Nat}
    (h : (confirmedCuts (carryNineRule CarryNineParams.default) dir base)[m]? = some row) :
    ∃ row', (widerConfirmedCuts dir base)[m]? = some row' ∧ row <+: row' :=
  confirmedCutsGo_prefix_widerConfirmedCutsGo _ 0 _ _ (good_bottom base) (good_bottom base)
    (List.prefix_refl _) (List.prefix_refl _) m row h

end

end ChanLab.Tower
