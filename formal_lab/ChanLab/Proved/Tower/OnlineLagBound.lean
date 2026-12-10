module

public import ChanLab.Proved.Tower.MinConfirmDelay
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws

/-!
# 现行在线取法的延迟上界 `G = 11` 与改进在线确认候选（#2634 猜想 7）

围绕默认九段规则 `R := carryNineRule CarryNineParams.default`，设现行在线取法为
`onlineRow xs`：取 `(walkRow R 0 xs.dropLast [] 0).dropLast` 与 `liveConfirmedRow 0 xs`
中较长的一条。本模块证明：

1. **现行在线取法安全性汇总**（`zigzag_onlineRow_stable_of_extendsLastSeg`）：
   在 `Zigzag` 上对任意末段延伸 `ExtendsLastSeg xs xs'` 与任意前缀延长 `xs' <+: ys`，
   `onlineRow xs` 恒为 `walkRow R 0 ys [] 0` 的前缀；
2. **十段内必出下一切点引理**（`zigzag_next_winner_within_ten`）：
   在 `Zigzag` 上对任意起点 `c`、层深 `k` 与历史 `past`，只要 `c + 10 ≤ zz.items.length`，
   必存在唯一占优块尾 `j2` 使 `winners R k zz.items past c = [j2]`；
3. **现行在线取法精确上界 `G = 11`**（`onlineRow_contains_of_add_eleven`）：
   在 `Zigzag` 上，若切点 `c` 在前缀长度 `tFinal`（`c ≤ tFinal`）上已定（从而对一切不短于
   `tFinal` 的前缀 `c ∈ walkRow R 0 pref [] 0`），则只要前缀长满足 `c + 11 ≤ zz.items.length`，
   `(walkRow R 0 zz.items.dropLast [] 0).dropLast` 必包含 `c`，从而 `onlineRow zz.items` 必包含 `c`。
   由此得出首次包含时刻 `tOnline(c) ≤ c + 11 ≤ tFinal(c) + 11`，即 `tOnline(c) - tFinal(c) ≤ 11`
   （紧性见 `OnlineLagCases.lean` 的 22 段见证，精确达到差值 11）；
4. **改进在线取法候选的安全性定理**（`zigzagLiveConfirmedRow_stable_of_extendsLastSeg`）：
   把最常见的两类落后情形（有前导段的 3 段脱核块 `isLeadingShortThreeBreak` 与块内 10 段延伸封死
   `isExtBlocked10`）加入 `xs.dropLast` 的确认行 `zigzagSettledRow`，再结合末段 `isLiveSafeExtra`
   得到 `zigzagLiveConfirmedRow`，证明它在 `Zigzag` 上对任意末段延伸与任意前缀延长仍是最终
   `walkRow` 的前缀，且总是包含现行 `liveConfirmedRow`（不改任何已有文件）。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws

universe u

@[expose] public section

/-- 现行在线取法（任务书口径）：取 `(walkRow R 0 xs.dropLast [] 0).dropLast` 与
`liveConfirmedRow 0 xs` 中较长的一条。 -/
def onlineRow {P : Type u} [LinearOrder P] (xs : List (Seg P)) : List Nat :=
  let a := (walkRow (carryNineRule CarryNineParams.default) 0 xs.dropLast [] 0).dropLast
  let b := liveConfirmedRow 0 xs
  if b.length ≤ a.length then a else b

/-- 可判定条件（含前导段的 3 段脱核普通块）：从 `i` 起首成核于 `seed`，恰在 `j = seed + 3`
处由 `xs[j]` 脱核。在 `Zigzag` 上无需限制 `seed = i`。 -/
def isLeadingShortThreeBreak {P : Type u} [LinearOrder P] (xs : List (Seg P)) (i j : Nat) : Bool :=
  match firstSeedFrom xs i with
  | none => false
  | some seed =>
    decide (j = seed + 3) &&
      match Center.window? xs seed j, xs[j]? with
      | some z, some leave => decide (¬ z.extendsWith leave)
      | _, _ => false

/-- 改进确认条件（`Zigzag` 专用，适用于已完成前缀 `xs.dropLast`）：
在 `settledConfirmed` 基础上并上有前导段的 3 段脱核块 `isLeadingShortThreeBreak` 与
块内 10 段延伸封死 `isExtBlocked10`。 -/
def zigzagSettledConfirmed {P : Type u} [LinearOrder P] (k : Nat)
    (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Bool :=
  settledConfirmed k xs past i j || isLeadingShortThreeBreak xs i j || isExtBlocked10 xs i

/-- 改进的 `Zigzag` 已确认行走：沿 `walkRow` 推进，遇首个不满足 `zigzagSettledConfirmed` 的块即停。 -/
def zigzagSettledWalk {P : Type u} [LinearOrder P] (k : Nat)
    (xs : List (Seg P)) (past : List Nat) (i : Nat) : List Nat :=
  match _h : winners (carryNineRule CarryNineParams.default) k xs past i with
  | [j] =>
    if zigzagSettledConfirmed k xs past i j then
      j :: zigzagSettledWalk k xs (i :: past) j
    else []
  | _ => []
termination_by xs.length - i
decreasing_by
  obtain ⟨_, hm⟩ := winner_mem _ k xs _h
  obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
  omega

/-- 层深 `k` 上从 0 起步的改进已确认行（不含 0）。 -/
def zigzagSettledRow {P : Type u} [LinearOrder P] (k : Nat) (xs : List (Seg P)) : List Nat :=
  zigzagSettledWalk k xs [] 0

/-- 改进在线取法候选（未改任何已有定义）：先对已完成前缀 `xs.dropLast` 取 `zigzagSettledRow`，
尾部若满足 `isLiveSafeExtra` 再安全追加 `xs.length`。 -/
def zigzagLiveConfirmedRow {P : Type u} [LinearOrder P] (k : Nat) (xs : List (Seg P)) : List Nat :=
  let base := zigzagSettledRow k xs.dropLast
  let lastStart := base.getLastD 0
  if isLiveSafeExtra xs lastStart xs.length then base ++ [xs.length] else base

end

public section

variable {P : Type u} [LinearOrder P]

/-! ## 一、现行在线取法安全性与 `G = 11` 精确上界 -/

/-- `Zigzag` 去掉末段后仍是 `Zigzag`。 -/
theorem zigzag_dropLast_eq_take (zz : Zigzag P) :
    (zigzagTake zz (zz.toAltSeq.items.length - 1)).toAltSeq.items = zz.toAltSeq.items.dropLast := by
  simp [zigzagTake, Zigzag.toAltSeq, List.dropLast_eq_take]

/-- **现行在线取法安全性**：对任意 `Zigzag` 段列 `xs`、末段延伸 `ExtendsLastSeg xs xs'` 与
任意前缀延长 `xs' <+: ys`，`onlineRow xs` 恒为 `walkRow R 0 ys [] 0` 的前缀。 -/
theorem zigzag_onlineRow_stable_of_extendsLastSeg (zz : Zigzag P) {xs' ys : List (Seg P)}
    (hext : ExtendsLastSeg zz.toAltSeq.items xs') (hpre : xs' <+: ys) :
    onlineRow zz.toAltSeq.items <+:
      walkRow (carryNineRule CarryNineParams.default) 0 ys [] 0 := by
  unfold onlineRow
  dsimp only
  split
  · have hdrop_pre : zz.toAltSeq.items.dropLast <+: ys :=
      (extendsLastSeg_dropLast_prefix hext).trans hpre
    have hdl := walkRow_dropLast_prefix_zigzag (xs := zigzagTake zz (zz.toAltSeq.items.length - 1))
      (ys := ys) (by rw [zigzag_dropLast_eq_take]; exact hdrop_pre) 0 [] 0
    rwa [zigzag_dropLast_eq_take] at hdl
  · exact (zigzag_liveConfirmedRow_stable_of_extendsLastSeg zz hext hpre 0).1

/-- **核心引理（十段内必出下一切点）**：在 `Zigzag` 上，只要 `c + 10 ≤ zz.items.length`，
对任意层深 `k` 与既往切点表 `past`，默认九段规则从 `c` 起必存在唯一占优块尾 `j2`。 -/
theorem zigzag_next_winner_within_ten (zz : Zigzag P) {k c : Nat} {past : List Nat}
    (h10 : c + 10 ≤ zz.toAltSeq.items.length) :
    ∃ j2, winners (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past c = [j2] := by
  obtain ⟨seed, hseed, hseed_cases⟩ := zigzag_seed_within_one zz (m := c) (by omega)
  have hge : c ≤ seed := by omega
  have hle1 : seed ≤ c + 1 := by omega
  have h9le : seed + 9 ≤ zz.toAltSeq.items.length := by omega
  have hex_cls : ∃ j, c < j ∧ j ≤ zz.toAltSeq.items.length ∧
      (carryClass CarryNineParams.default zz.toAltSeq.items past c j).isSome = true := by
    by_cases hw9 : (Center.window? zz.toAltSeq.items seed (seed + 9)).isSome = true
    · refine ⟨seed + 9, by omega, h9le, ?_⟩
      unfold carryClass
      rw [carrySeed?_default, hseed]
      have hnr : (decide (seed + 9 > zz.toAltSeq.items.length) || decide (seed + 9 < seed + 3)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [Option.bind_eq_bind, Option.bind_some, hnr, Bool.false_eq_true, ↓reduceIte,
        le_refl, decide_true, hw9, Bool.and_self, bne_self_eq_false]
      split
      · rfl
      · simp [CarryNineParams.default]
    · -- `window? seed (seed + 9) = none`，故最大延伸 `m = seed + extRun` 必满足 `seed + 3 ≤ m < seed + 9`
      have h3 : 3 ≤ extRun zz.toAltSeq.items seed :=
        (extRun_ge_iff_window?_isSome (k := 3) le_rfl).mpr (firstSeedFrom_props hseed).2.2.1
      have hlt9 : extRun zz.toAltSeq.items seed < 9 := by
        by_contra hge9
        have h9 : 9 ≤ extRun zz.toAltSeq.items seed := by omega
        exact hw9 ((extRun_ge_iff_window?_isSome (k := 9) (by omega)).mp h9)
      set m := seed + extRun zz.toAltSeq.items seed
      have hwm_some : (Center.window? zz.toAltSeq.items seed m).isSome = true :=
        (extRun_ge_iff_window?_isSome (k := extRun zz.toAltSeq.items seed) h3).mp le_rfl
      obtain ⟨zm, hzm⟩ := Option.isSome_iff_exists.mp hwm_some
      have hmlt : m < zz.toAltSeq.items.length := by omega
      set lv := zz.toAltSeq.items[m]'hmlt
      have hlv : zz.toAltSeq.items[m]? = some lv := List.getElem?_eq_getElem hmlt
      have hnot : ¬ zm.extendsWith lv := by
        intro hext
        -- 若 `zm.extendsWith lv`，则 `window? seed (m + 1)` 非空，矛盾于 `extRun` 极大性
        have hcov := (window?_info hzm).2.2.2.2
        have hm1_le : m + 1 ≤ zz.toAltSeq.items.length := by omega
        have hext_m1 : zz.toAltSeq.items.extract seed (m + 1) =
            zm.a :: zm.b :: zm.c :: (zm.more ++ [lv]) := by
          have h1 : zz.toAltSeq.items.extract seed (m + 1) =
              zz.toAltSeq.items.extract seed m ++ [lv] := by
            rw [List.extract_eq_take_drop, List.extract_eq_take_drop]
            apply List.ext_getElem
            · simp [List.length_take, List.length_drop]; omega
            · intro idx hi1 hi2
              simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton] at hi1 hi2
              simp only [List.getElem_take, List.getElem_drop]
              by_cases hlt : idx < m - seed
              · rw [List.getElem_append_left (by simp; omega)]
                simp [List.getElem_take, List.getElem_drop]
              · have heq : idx = m - seed := by omega
                subst heq
                rw [List.getElem_append_right (by simp)]
                have hmin : min (m - seed) (zz.toAltSeq.items.length - seed) = m - seed := by omega
                simp only [List.length_take, List.length_drop, hmin, Nat.sub_self, List.getElem_cons_zero]
                have hm_eq : seed + (m - seed) = m := by omega
                simp [hm_eq, lv]
          rw [h1, hcov]; rfl
        have hwm1 : (Center.window? zz.toAltSeq.items seed (m + 1)).isSome = true := by
          unfold Center.window?
          have hnot_gt : ¬ (m + 1 > zz.toAltSeq.items.length) := by omega
          simp only [hnot_gt, ↓reduceIte, hext_m1, zm.seed, ↓reduceDIte]
          have hall : ∀ u ∈ zm.more ++ [lv],
              overlaps ⟨(Center.seedBounds zm.a zm.b zm.c).1, (Center.seedBounds zm.a zm.b zm.c).2, zm.seed⟩ u.range := by
            intro u hu
            rw [List.mem_append, List.mem_singleton] at hu
            rcases hu with hmem | rfl
            · exact zm.extension u hmem
            · exact hext
          split
          · rfl
          · contradiction
        have hge_m1 := (extRun_ge_iff_window?_isSome (k := extRun zz.toAltSeq.items seed + 1) (by omega)).mpr
          (by simpa [m, Nat.add_assoc] using hwm1)
        omega
      refine ⟨m, by omega, by omega, ?_⟩
      unfold carryClass
      rw [carrySeed?_default, hseed]
      have hnr : (decide (m > zz.toAltSeq.items.length) || decide (m < seed + 3)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      have hncap : ¬ (seed + 9 ≤ m) := by omega
      simp only [Option.bind_eq_bind, Option.bind_some, hnr, Bool.false_eq_true, ↓reduceIte,
        hncap, decide_false, Bool.false_and]
      split
      · rfl
      · simp [CarryNineParams.default, hzm, hlv, hnot]
  obtain ⟨j0, hcj0, hj0le, hcls_some⟩ := hex_cls
  have hsc_some : ∃ sc, carryScore CarryNineParams.default zz.toAltSeq.items past c j0 = some sc := by
    unfold carryScore
    cases hc : carryClass CarryNineParams.default zz.toAltSeq.items past c j0 with
    | none => simp [hc] at hcls_some
    | some cls =>
      cases cls with
      | zero => exact ⟨0, rfl⟩
      | succ n =>
        cases n with
        | zero => exact ⟨_, rfl⟩
        | succ _ =>
          -- `carryClass` 只可能返回 `none`、`some 0` 或 `some 1`
          exfalso
          unfold carryClass at hc
          rw [carrySeed?_default, hseed] at hc
          simp only [Option.bind_eq_bind, Option.bind_some] at hc
          split at hc
          · cases hc
          · split at hc
            · split at hc
              · cases hc
              · split at hc
                · cases hc
                · split at hc <;> cases hc
            · split at hc
              · cases hc
              · split at hc
                · cases hc
                · dsimp only [CarryNineParams.default] at hc
                  split at hc
                  · split at hc <;> cases hc
                  · cases hc
  obtain ⟨sc, hsc⟩ := hsc_some
  have hmem : (j0, sc) ∈ (carryNineRule CarryNineParams.default).ends k zz.toAltSeq.items past c :=
    ranked_mem (carryNineRule CarryNineParams.default) hcj0 hj0le hsc
  have hlen1 : (winners (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past c).length = 1 := by
    simpa [winners] using carry_det k zz.toAltSeq.items past c (List.ne_nil_of_mem hmem)
  exact List.length_eq_one_iff.mp hlen1

/-- 辅助引理：在 `Zigzag` 上，若切点 `c ∈ walkRow R k zz.items past i` 且 `c + 10 ≤ zz.items.length`，
则 `c` 必不是最后一个切点，从而 `c ∈ (walkRow R k zz.items past i).dropLast`。 -/
theorem mem_walkRow_dropLast_of_add_ten (zz : Zigzag P) {k i c : Nat} {past : List Nat}
    (hmem : c ∈ walkRow (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past i)
    (h10 : c + 10 ≤ zz.toAltSeq.items.length) :
    c ∈ (walkRow (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past i).dropLast := by
  cases hx : walkRow (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past i with
  | nil => simp [hx] at hmem
  | cons j rest =>
    have hhead : (walkRow (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past i).head? = some j := by
      simp [hx]
    have hwx := (walkRow_head?_eq_some_iff _ k zz.toAltSeq.items past i j).mp hhead
    obtain ⟨_, hm⟩ := winner_mem _ k zz.toAltSeq.items hwx
    obtain ⟨hij, hjlen, _⟩ := mem_ends _ k zz.toAltSeq.items hm
    have hcons := walkRow_cons (carryNineRule CarryNineParams.default) k zz.toAltSeq.items hwx
    rw [hx] at hcons
    have hrest : rest = walkRow (carryNineRule CarryNineParams.default) k zz.toAltSeq.items (i :: past) j :=
      (List.cons.inj hcons).2
    rw [hx, List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · obtain ⟨j2, hw2⟩ := zigzag_next_winner_within_ten zz (k := k) (past := i :: past) h10
      have hrest_ne : rest ≠ [] := by
        rw [hrest, walkRow_cons _ k zz.toAltSeq.items hw2]
        exact List.cons_ne_nil _ _
      rw [List.dropLast_cons_of_ne_nil hrest_ne]
      exact List.mem_cons_self
    · have hrest_ne : rest ≠ [] := List.ne_nil_of_mem htail
      rw [List.dropLast_cons_of_ne_nil hrest_ne]
      apply List.mem_cons_of_mem
      rw [hrest] at htail ⊢
      exact mem_walkRow_dropLast_of_add_ten zz htail h10
termination_by zz.toAltSeq.items.length - i

/-- **猜想 7 主定理（现行在线取法滞后精确上界 `G = 11`）**：
对任意 `Zigzag` 段列 `zz`，若切点 `c` 已出现在去末段前缀 `zz.items.dropLast` 的规范行中，
且 `c + 11 ≤ zz.items.length`，则 `(walkRow R 0 zz.items.dropLast [] 0).dropLast` 必包含 `c`，
且现行在线取法 `onlineRow zz.items` 必包含 `c`。
由此，对任何在某前缀长 `tFinal ≥ c` 上已定的切点 `c`，最迟在 `t = c + 11 ≤ tFinal + 11`
时必已被 `onlineRow` 包含，故 `tOnline(c) - tFinal(c) ≤ 11`（紧性见证见 `OnlineLagCases.lean`）。 -/
theorem onlineRow_contains_of_add_eleven (zz : Zigzag P) {c : Nat}
    (hmem : c ∈ walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items.dropLast [] 0)
    (h11 : c + 11 ≤ zz.toAltSeq.items.length) :
    c ∈ (walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items.dropLast [] 0).dropLast ∧
      c ∈ onlineRow zz.toAltSeq.items := by
  let zzDrop := zigzagTake zz (zz.toAltSeq.items.length - 1)
  have hitems : zzDrop.toAltSeq.items = zz.toAltSeq.items.dropLast := zigzag_dropLast_eq_take zz
  have h10 : c + 10 ≤ zzDrop.toAltSeq.items.length := by
    rw [hitems, List.length_dropLast]; omega
  have hdl : c ∈ (walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items.dropLast [] 0).dropLast := by
    rw [← hitems] at hmem ⊢
    exact mem_walkRow_dropLast_of_add_ten zzDrop hmem h10
  refine ⟨hdl, ?_⟩
  unfold onlineRow
  dsimp only
  split
  · exact hdl
  · rename_i hlt
    -- 当 `liveConfirmedRow` 严格更长时，两条行皆为 `walkRow R 0 zz.items [] 0` 的前缀，
    -- 故较短的 `(walkRow R 0 zz.items.dropLast [] 0).dropLast` 必是较长的 `liveConfirmedRow` 的前缀！
    have hpre_a : (walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items.dropLast [] 0).dropLast <+:
        walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0 := by
      have h := walkRow_dropLast_prefix_zigzag (xs := zzDrop) (ys := zz.toAltSeq.items)
        (by rw [hitems]; exact List.dropLast_prefix _) 0 [] 0
      rwa [hitems] at h
    have hpre_b : liveConfirmedRow 0 zz.toAltSeq.items <+:
        walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0 :=
      (liveConfirmedRow_prefix_settledConfirmedRow 0 zz.toAltSeq.items).trans
        (settledConfirmedWalk_prefix_walkRow 0 zz.toAltSeq.items [] 0)
    have hsub : (walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items.dropLast [] 0).dropLast <+:
        liveConfirmedRow 0 zz.toAltSeq.items := by
      obtain ⟨ta, hta⟩ := hpre_a
      obtain ⟨tb, htb⟩ := hpre_b
      set a := (walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items.dropLast [] 0).dropLast
      set b := liveConfirmedRow 0 zz.toAltSeq.items
      have hlen_le : a.length ≤ b.length := by omega
      have htk : a = b.take a.length := by
        have h1 := congrArg (List.take a.length) (hta.trans htb.symm)
        rw [List.take_append_of_le_length le_rfl, List.take_length,
            List.take_append_of_le_length hlen_le] at h1
        exact h1
      rw [htk]
      exact List.take_prefix _ _
    obtain ⟨t, ht⟩ := hsub
    rw [← ht]
    exact List.mem_append_left t hdl

/-! ## 二、改进在线取法候选的安全性证明 -/

/-- 单步稳定：`Zigzag` 上满足 `zigzagSettledConfirmed` 的块尾在任意一般段列延长下保持不变。 -/
theorem zigzagSettledConfirmed_winners_stable {xs : Zigzag P} {ys : List (Seg P)}
    (hpre : xs.toAltSeq.items <+: ys) (k : Nat) {past : List Nat} {i j : Nat}
    (hw : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [j])
    (hzc : zigzagSettledConfirmed k xs.toAltSeq.items past i j = true) :
    winners (carryNineRule CarryNineParams.default) k ys past i = [j] := by
  unfold zigzagSettledConfirmed at hzc
  simp only [Bool.or_eq_true] at hzc
  rcases hzc with (hsc | hl3) | hblk
  · exact (settledConfirmed_winners_stable k hpre hw hsc).1
  · unfold isLeadingShortThreeBreak at hl3
    cases hseed : firstSeedFrom xs.toAltSeq.items i with
    | none => simp [hseed] at hl3
    | some seed =>
      simp only [hseed, Bool.and_eq_true, decide_eq_true_eq] at hl3
      obtain ⟨rfl, _⟩ := hl3
      exact leading_short3_stable_zigzag hpre hseed hw
  · exact blockExtBlocked10_stable hpre hw hblk

theorem zigzagSettledWalk_cases (k : Nat) (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    zigzagSettledWalk k xs past i = [] ∨
      ∃ j, winners (carryNineRule CarryNineParams.default) k xs past i = [j] ∧
        zigzagSettledConfirmed k xs past i j = true ∧
        zigzagSettledWalk k xs past i = j :: zigzagSettledWalk k xs (i :: past) j := by
  rw [zigzagSettledWalk]
  split
  · rename_i j hw
    by_cases hc : zigzagSettledConfirmed k xs past i j = true
    · exact Or.inr ⟨j, hw, hc, by simp [hc]⟩
    · exact Or.inl (by simp [hc])
  · exact Or.inl rfl

/-- 拼接引理：`Zigzag` 上沿 `zigzagSettledWalk` 走出的切点行，在任意一般段列延长 `ys` 上
是 `walkRow` 的前缀，并给出精确的接续历史 `pastEnd`。 -/
theorem zigzagSettledWalk_append_step {xs : Zigzag P} {ys : List (Seg P)}
    (hpre : xs.toAltSeq.items <+: ys) (k : Nat) (past : List Nat) (i : Nat) :
    ∃ pastEnd : List Nat,
      let row := zigzagSettledWalk k xs.toAltSeq.items past i
      let endPos := (i :: row).getLast (List.cons_ne_nil _ _)
      walkRow (carryNineRule CarryNineParams.default) k ys past i =
        row ++ walkRow (carryNineRule CarryNineParams.default) k ys pastEnd endPos := by
  rcases zigzagSettledWalk_cases k xs.toAltSeq.items past i with hnil | ⟨j, hw, hzc, hcons⟩
  · exact ⟨past, by simp [hnil]⟩
  · obtain ⟨_, hm⟩ := winner_mem _ k xs.toAltSeq.items hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs.toAltSeq.items hm
    have hwy := zigzagSettledConfirmed_winners_stable hpre k hw hzc
    obtain ⟨pastEnd, hw_tail⟩ := zigzagSettledWalk_append_step (xs := xs) hpre k (i :: past) j
    refine ⟨pastEnd, ?_⟩
    have hlast : (i :: zigzagSettledWalk k xs.toAltSeq.items past i).getLast (List.cons_ne_nil _ _) =
        (j :: zigzagSettledWalk k xs.toAltSeq.items (i :: past) j).getLast (List.cons_ne_nil _ _) := by
      rw [hcons]; simp [List.getLast_cons]
    have hw_step := walkRow_cons (carryNineRule CarryNineParams.default) k ys hwy
    dsimp only at hw_tail ⊢
    rw [hlast, hcons, hw_step, List.cons_append, hw_tail]
termination_by xs.toAltSeq.items.length - i

/-- **猜想 7 改进在线取法候选安全性主定理（`Zigzag`，任意层深）**：
对任意 `Zigzag` 段列 `xs`、末段延伸 `ExtendsLastSeg xs xs'` 与任意前缀延长 `xs' <+: ys`，
改进在线取法 `zigzagLiveConfirmedRow k xs` 恒为 `walkRow R k ys [] 0` 的前缀。 -/
theorem zigzagLiveConfirmedRow_stable_of_extendsLastSeg (zz : Zigzag P)
    {xs' ys : List (Seg P)}
    (hext : ExtendsLastSeg zz.toAltSeq.items xs') (hpre : xs' <+: ys) (k : Nat) :
    zigzagLiveConfirmedRow k zz.toAltSeq.items <+:
      walkRow (carryNineRule CarryNineParams.default) k ys [] 0 := by
  let zzDrop := zigzagTake zz (zz.toAltSeq.items.length - 1)
  have hitems : zzDrop.toAltSeq.items = zz.toAltSeq.items.dropLast := zigzag_dropLast_eq_take zz
  have hdrop_pre : zzDrop.toAltSeq.items <+: ys := by
    rw [hitems]; exact (extendsLastSeg_dropLast_prefix hext).trans hpre
  obtain ⟨pastEnd, hw_eq⟩ := zigzagSettledWalk_append_step (xs := zzDrop) hdrop_pre k [] 0
  rw [hitems] at hw_eq
  dsimp only [zigzagSettledRow] at hw_eq ⊢
  rw [getLast_cons_zero_eq_getLastD] at hw_eq
  unfold zigzagLiveConfirmedRow
  dsimp only [zigzagSettledRow]
  split
  · rename_i hsafe
    set base := zigzagSettledWalk k zz.toAltSeq.items.dropLast [] 0
    set lastStart := base.getLastD 0
    have hconf_xs' := zigzag_confirmed_preserved_of_isLiveSafeExtra zz hext hsafe
    have hwin_xs' := winners_eq_of_carryNine_confirmed hconf_xs'
    have hconf_xs'_k : (carryNineRule CarryNineParams.default).confirmed k xs' pastEnd lastStart
        zz.toAltSeq.items.length = true := by
      dsimp only [carryNineRule] at hconf_xs' ⊢
      rw [carryScore_past_indep CarryNineParams.default xs' pastEnd [] lastStart zz.toAltSeq.items.length]
      have hall_eq : (List.range zz.toAltSeq.items.length).any
            (fun t => carryClass CarryNineParams.default xs' pastEnd lastStart t == some 1) =
          (List.range zz.toAltSeq.items.length).any
            (fun t => carryClass CarryNineParams.default xs' [] lastStart t == some 1) :=
        congrArg (List.any (List.range zz.toAltSeq.items.length))
          (funext fun t => congrArg (· == some 1) (carryClass_past_indep CarryNineParams.default xs' pastEnd [] lastStart t))
      rw [hall_eq]
      exact hconf_xs'
    have hwin_xs'_k : winners (carryNineRule CarryNineParams.default) k xs' pastEnd lastStart =
        [zz.toAltSeq.items.length] := by
      rw [carryNineRule_winners_indep CarryNineParams.default k 0 xs' pastEnd [] lastStart]
      exact hwin_xs'
    have ⟨hwin_y, _⟩ := settledConfirmed_winners_stable k hpre hwin_xs'_k
      (settledConfirmed_of_confirmed hconf_xs'_k)
    have hw_step := walkRow_cons (carryNineRule CarryNineParams.default) k ys hwin_y
    rw [hw_eq, hw_step]
    exact ⟨walkRow (carryNineRule CarryNineParams.default) k ys (lastStart :: pastEnd)
      zz.toAltSeq.items.length, by simp⟩
  · rw [hw_eq]
    exact List.prefix_append _ _

/-- `settledConfirmedWalk` 恒为 `zigzagSettledWalk` 的前缀（改进取法不弱于原 `settledConfirmedRow`）。 -/
theorem settledConfirmedWalk_prefix_zigzagSettledWalk (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) :
    settledConfirmedWalk k xs past i <+: zigzagSettledWalk k xs past i := by
  rcases settledConfirmedWalk_cases k xs past i with hnil | ⟨j, hw, hsc, hcons⟩
  · rw [hnil]; exact List.nil_prefix
  · obtain ⟨_, hm⟩ := winner_mem _ k xs hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
    have hzc : zigzagSettledConfirmed k xs past i j = true := by
      simp [zigzagSettledConfirmed, hsc]
    have hstep : zigzagSettledWalk k xs past i = j :: zigzagSettledWalk k xs (i :: past) j := by
      rw [zigzagSettledWalk]
      split
      · rename_i j' h'
        rw [hw] at h'
        injection h' with heq
        subst heq
        simp [hzc]
      · rename_i hne
        exact False.elim (hne j hw)
    rw [hcons, hstep]
    exact List.cons_prefix_cons.mpr ⟨rfl, settledConfirmedWalk_prefix_zigzagSettledWalk k xs (i :: past) j⟩
termination_by xs.length - i

end

end ChanLab.Tower
