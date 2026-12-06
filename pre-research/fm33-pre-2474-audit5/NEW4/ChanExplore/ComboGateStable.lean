import ChanExplore.ComboGateWellFormed
import ChanExplore.ComboStable

namespace FM33.ComboGate.Stable

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33 (elem fits links geometry near far liftL rightTurn fracIdx scanFractal observeBreakFractal T2 fracIdx_spec)
open FM33.Absorb (Cut Row Win sizes cutAt reduce splice? openRow confirmedRows
  pen_sep dir_next other_dir fracIdx_append skips locate_all cut_located cutAt_exists)
open FM33.Absorb.B (sweep edit reduceB shift rowAt sweep_bound sweep_start
  edit_good edit_append_prefix sweep_dichotomy sweep_good_ext
  observeBreakFractal_kind segmentOfPens_endedBy short_obs_none cutAt_take_eq
  geometry_both_of_A2 open_emptyB frac_last)
open FM33.Combo (observeBreakFractal81 breakPure81 atTime81 winner81 walkB81 traceB81)
open FM33.Combo.WellFormed (PosInvBase PosInv)
open FM33.Combo.Stable (observeBreakFractal81_noGap_eq observeBreakFractal81_kind
  rewrite_tail_no_winner81)
open FM33.ComboGate
open FM33.Step4 (rawSlice)
variable {P : Type _} [LinearOrder P]

/-!
# 加门组合候选的延拓稳定定理（B.3）

对任意只依赖原始已见前缀的门 `g : RawGate P`（满足 `PrefixStableGate g`），
证明：只要完整原始笔列 `origPens` 满足共端链（`origPens.IsChain links`）与双向几何
（`∀ d, geometry d origPens`），不要求无并列，在末尾追加任意多笔后，
已确认线段列表保持前缀不变：
`confirmedRows (traceGate g (origPens.take k) start) <+: confirmedRows (traceGate g origPens start)`。

关键结构（复用 `ComboStable.lean` 的核心无赢家引理 `rewrite_tail_no_winner81`）：
1. 门的前缀不变性：`n + 3 ≤ pre.length ≤ xs.length` 与 `PosInvBase origX.length pos xs.length`
   蕴含 `pos n + 3 ≤ origX.length`，因此 `gateNext`、`gateCur`、`gateBoth` 在截断前缀 `origX`
   与完整笔列 `origY` 上给出完全相同的布尔值，绝不偷看未来；
2. 单步最小确认时刻不变性：门 `g origX pos n r` 不依赖前缀长度 `t`，故对最早确认时刻 `t`
   的反证（`t - 1` 时未确认）仍然成立，确认笔恰位于 `pre` 末笔；
3. 改写分支无赢家：当 `sweep` 被追加后缀改写时，`ComboStable.rewrite_tail_no_winner81`
   已证无门版 `winner81 0 0 qsX = none`，而加门只是收紧过滤，立即推出
   `winnerGate g origX pos' qsX = none`，不会引入新的改写路径。
-/

/-- 门的前缀稳定性：在合法坐标映射 `pos` 下，只要工作笔列切点 `n` 后已有至少 3 笔（`n + 3 ≤ xsLen`），
门对截断原始前缀 `origX` 与延拓原始笔列 `origY` 给出完全相同的结果。 -/
def PrefixStableGate (g : RawGate P) : Prop :=
  ∀ (origX origY : List (Pen P)) (pos : Nat → Nat) (xsLen n : Nat) (r : SegTermKind),
    origX <+: origY →
    PosInvBase origX.length pos xsLen →
    3 ≤ n → n + 3 ≤ xsLen →
    g origX pos n r = g origY pos n r

private theorem rawStartValid_prefix {origX origY : List (Pen P)} {i : Nat}
    (hp : origX <+: origY) (h3 : i + 3 ≤ origX.length) :
    rawStartValid origX i = rawStartValid origY i := by
  obtain ⟨z, rfl⟩ := hp
  have hdrop : (origX ++ z).drop i = origX.drop i ++ z :=
    List.drop_append_of_le_length (by omega)
  have hlen : 3 ≤ (origX.drop i).length := by simp [List.length_drop]; omega
  unfold rawStartValid
  rw [hdrop]
  cases hd : origX.drop i with
  | nil => rw [hd] at hlen; simp at hlen
  | cons a r1 =>
    cases r1 with
    | nil => rw [hd] at hlen; simp at hlen
    | cons b r2 =>
      cases r2 with
      | nil => rw [hd] at hlen; simp at hlen
      | cons c rest => simp [List.cons_append]

private theorem rawSliceValid_prefix {origX origY : List (Pen P)} {s e : Nat}
    {reason : Option SegTermKind}
    (hp : origX <+: origY) (hle : e ≤ origX.length) :
    rawSliceValid origX s e reason = rawSliceValid origY s e reason := by
  obtain ⟨z, rfl⟩ := hp
  have hle_y : e ≤ (origX ++ z).length := by simp; omega
  have hslice : rawSlice (origX ++ z) s e = rawSlice origX s e := by
    unfold rawSlice
    by_cases hse : s ≤ e
    · rw [List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by simp [List.length_drop]; omega)]
    · have h0 : e - s = 0 := by omega
      simp [h0]
  unfold rawSliceValid
  rw [hslice]
  simp only [hle, hle_y, and_true]

theorem prefixStable_gateNext : PrefixStableGate (gateNext (P := P)) := by
  intro origX origY pos xsLen n _ hp hpos _ hn3
  have hstep := hpos.step n (n + 3) (by omega) hn3
  have hbd := hpos.bound (n + 3) hn3
  exact rawStartValid_prefix hp (by omega)

theorem prefixStable_gateCur : PrefixStableGate (gateCur (P := P)) := by
  intro origX origY pos xsLen n r hp hpos _ hn3
  have hbd := hpos.bound n (by omega)
  exact rawSliceValid_prefix hp hbd

theorem prefixStable_gateBoth : PrefixStableGate (gateBoth (P := P)) := by
  intro origX origY pos xsLen n r hp hpos h3 hn3
  have h1 : rawStartValid origX (pos n) = rawStartValid origY (pos n) :=
    prefixStable_gateNext origX origY pos xsLen n r hp hpos h3 hn3
  have h2 : rawSliceValid origX (pos 0) (pos n) (some r) = rawSliceValid origY (pos 0) (pos n) (some r) :=
    prefixStable_gateCur origX origY pos xsLen n r hp hpos h3 hn3
  simp only [gateBoth, h1, h2]

private theorem findSome?_congr {α β : Type _} {xs : List α} {f g : α → Option β}
    (h : ∀ x ∈ xs, f x = g x) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons, h x List.mem_cons_self]
    cases g x with
    | none => exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    | some _ => rfl

private theorem atTimeGate_prefix_eq {g : RawGate P} (hg : PrefixStableGate g)
    {origX origY : List (Pen P)} {pos : Nat → Nat} {xsLen : Nat}
    (hp : origX <+: origY) (hpos : PosInvBase origX.length pos xsLen)
    {pre : List (Pen P)} (hpre_le : pre.length ≤ xsLen) :
    atTimeGate g origX pos pre = atTimeGate g origY pos pre := by
  unfold atTimeGate
  cases hhead : pre.head? with
  | none => rfl
  | some a =>
    simp only [Bind.bind, Option.bind]
    apply findSome?_congr
    intro n hn_mem
    simp only [sizes, List.mem_map, List.mem_range] at hn_mem
    obtain ⟨m, _, rfl⟩ := hn_mem
    cases hbrk : breakPure81 a.dir (pre.take (3 + 2 * m)) (pre.drop (3 + 2 * m)) with
    | none => rfl
    | some r =>
      dsimp only
      cases hseg : segmentOfPens 0 (some r) (pre.take (3 + 2 * m)) with
      | none => rfl
      | some s =>
        dsimp only
        have hafter3 : 3 ≤ (pre.drop (3 + 2 * m)).length := by
          unfold breakPure81 at hbrk
          cases hlast : (stdFeatureSeq a.dir (featureSeq a.dir (pre.take (3 + 2 * m)))).getLast? with
          | none => rw [hlast] at hbrk; simp at hbrk
          | some l =>
            rw [hlast] at hbrk
            cases hd : pre.drop (3 + 2 * m) with
            | nil => rw [hd] at hbrk; simp at hbrk
            | cons _ r1 =>
              cases r1 with
              | nil => rw [hd] at hbrk; simp at hbrk
              | cons _ r2 =>
                cases r2 with
                | nil => rw [hd] at hbrk; simp at hbrk
                | cons _ _ => simp
        simp only [List.length_drop] at hafter3
        rw [hg origX origY pos xsLen (3 + 2 * m) r hp hpos (by omega) (by omega)]

private theorem winnerGate_prefix_persists {g : RawGate P} (hg : PrefixStableGate g)
    {origX origY xs ys : List (Pen P)} {pos : Nat → Nat} {w : Win P}
    (hpO : origX <+: origY) (hp : xs <+: ys)
    (hpos : PosInvBase origX.length pos xs.length)
    (hx : winnerGate g origX pos xs = some w) :
    winnerGate g origY pos ys = some w := by
  have hxY : winnerGate g origY pos xs = some w := by
    unfold winnerGate at hx ⊢
    rw [← findSome?_congr (fun pre hpre =>
      atTimeGate_prefix_eq hg hpO hpos ((List.mem_inits _ _).mp hpre).length_le)]
    exact hx
  have ip : xs.inits <+: ys.inits := by obtain ⟨z, rfl⟩ := hp; simp
  exact ip.findSome?_eq_some hxY

private theorem winnerGate_extract (g : RawGate P) (origX : List (Pen P)) (pos : Nat → Nat)
    (xs ys : List (Pen P)) (w : Win P)
    (hp : xs <+: ys) (chY : ys.IsChain links) (hgY : ∀ d, geometry d ys)
    (hw : winnerGate g origX pos xs = some w) :
    let k := w.row.confirmIdx.getD 0
    let rawX := xs.drop (w.size + 1)
    let rawY := ys.drop (w.size + 1)
    let (qsX, hX) := reduceB w.cut w.row.seg.endedBy k rawX
    let (qsY, hY) := reduceB w.cut w.row.seg.endedBy k rawY
    (qsX <+: qsY ∧ hX = hY ∧ qsY.IsChain links ∧ ∀ d, geometry d qsY) ∨
      winner81 0 0 qsX = none := by
  have chX : xs.IsChain links := by obtain ⟨z, rfl⟩ := hp; exact (List.isChain_append.mp chY).1
  have hgX : ∀ d, geometry d xs := fun d q hq => hgY d q (hp.mem hq)
  obtain ⟨t, ht_le, hat, hmin⟩ := (FM33.Stable.inits_clock xs (atTimeGate g origX pos) w).mp hw
  set pre := xs.take t
  have hpre_len : pre.length = t := List.length_take_of_le ht_le
  unfold atTimeGate at hat
  simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure] at hat
  obtain ⟨a, hhead, hfind⟩ := hat
  obtain ⟨n, hn_mem, hcand⟩ := List.exists_of_findSome?_eq_some hfind
  simp only [sizes, List.mem_map, List.mem_range] at hn_mem
  obtain ⟨m, hm_lt, rfl⟩ := hn_mem
  set n := 3 + 2 * m
  set chunk := pre.take n
  set after := pre.drop n
  simp only [Option.bind_eq_some_iff] at hcand
  obtain ⟨r, hbrk, seg, hseg, hgate_rest⟩ := hcand
  by_cases hgt : g origX pos n r = true
  swap
  · rw [ite_eq_right hgt] at hgate_rest; simp at hgate_rest
  rw [ite_eq_left hgt] at hgate_rest
  simp only [Option.bind_eq_some_iff] at hgate_rest
  obtain ⟨f, hafter_h, hcut_all⟩ := hgate_rest
  set k := after.length - 1
  have ⟨c, hcut, hw_eq⟩ : ∃ c,
      (if r = .noGap then cutAt a.dir f after.tail k else some ⟨f, 0⟩) = some c ∧
      w = ⟨⟨seg, n, some k⟩, n, c⟩ := by
    by_cases hrg : r = .noGap
    · rw [ite_eq_left hrg] at hcut_all ⊢
      simp only [Option.bind_eq_some_iff] at hcut_all
      obtain ⟨c, hc, hw'⟩ := hcut_all
      exact ⟨c, hc, (Option.some.inj hw').symm⟩
    · rw [ite_eq_right hrg] at hcut_all ⊢
      simp only [Option.bind_eq_some_iff] at hcut_all
      obtain ⟨c, hc, hw'⟩ := hcut_all
      exact ⟨c, hc, (Option.some.inj hw').symm⟩
  subst hw_eq
  have hseg_end : seg.endedBy = some r := segmentOfPens_endedBy 0 (some r) chunk seg hseg
  have hbrk_copy := hbrk
  unfold breakPure81 at hbrk_copy
  cases hlast : (stdFeatureSeq a.dir (featureSeq a.dir chunk)).getLast? with
  | none => simp [hlast] at hbrk_copy
  | some l =>
    rw [hlast] at hbrk_copy
    cases hafter_eq : after with
    | nil => simp [hafter_eq] at hbrk_copy
    | cons f' rest1 =>
      rw [hafter_eq] at hafter_h
      cases hafter_h
      cases rest1 with
      | nil => simp [hafter_eq] at hbrk_copy
      | cons s0 rest2 =>
        cases rest2 with
        | nil => simp [hafter_eq] at hbrk_copy
        | cons u0 rest =>
          rw [hafter_eq] at hbrk_copy
          dsimp only at hbrk_copy
          by_cases hgate1 : (f.dir = a.dir || s0.dir ≠ a.dir || u0.dir = a.dir ||
              !decide (overlapsList f.range [s0.range, u0.range])) = true
          · rw [ite_eq_left hgate1] at hbrk_copy; contradiction
          rw [ite_eq_right hgate1] at hbrk_copy
          by_cases hgate2 : (!advances a.dir (if a.dir = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
          · rw [ite_eq_left hgate2] at hbrk_copy; contradiction
          rw [ite_eq_right hgate2] at hbrk_copy
          have hf_dir : f.dir ≠ a.dir := by intro heq; apply hgate1; simp [heq]
          have hkind_eq : r = (if hasFeatureGap l (elem f chunk.length) then .secondFractal else .noGap) :=
            observeBreakFractal81_kind _ _ _ _ _ _ _ _ _ _ _ hbrk_copy
          have hafter_len : after.length = t - n := by simp [after, List.length_drop, hpre_len]
          have hk_eq : k = (s0 :: u0 :: rest).length := by simp [k, hafter_eq]
          have hnt_le : n + 3 ≤ t := by
            have : after.length = rest.length + 3 := by simp [hafter_eq]
            omega
          set rawX := xs.drop (n + 1)
          set rawY := ys.drop (n + 1)
          have hdrop_nX : xs.drop n = f :: rawX := by
            have hpre_drop : (xs.drop n).take (t - n) = f :: s0 :: u0 :: rest := by
              simpa [after, pre, List.drop_take] using hafter_eq
            cases hd : xs.drop n with
            | nil => simp [hd] at hpre_drop
            | cons f0 rest0 =>
              rw [hd] at hpre_drop
              have hsub : t - n = (t - n - 1) + 1 := by omega
              rw [hsub, List.take_succ_cons] at hpre_drop
              have hf0 : f0 = f := (List.cons.inj hpre_drop).1
              subst hf0
              have hrest0 : rest0 = rawX := by
                have := congrArg List.tail hd
                simpa [rawX, List.tail_drop] using this.symm
              rw [hrest0]
          obtain ⟨zY, hzY⟩ := hp
          have hrawY_eq : rawY = rawX ++ zY := by
            dsimp only [rawX, rawY]
            rw [← hzY]; exact List.drop_append_of_le_length (by omega)
          have hdrop_nY : ys.drop n = f :: rawY := by
            have hle_n : n ≤ xs.length := by omega
            have h1 : ys.drop n = xs.drop n ++ zY := by rw [← hzY, List.drop_append_of_le_length hle_n]
            rw [h1, hdrop_nX, List.cons_append, hrawY_eq]
          have htail_takeX : after.tail = rawX.take k := by
            have h1 : after.tail = (xs.take t).drop (n + 1) := by simp [after, pre, List.tail_drop]
            rw [h1, List.drop_take]; congr 1; omega
          have htail_takeY : after.tail = rawY.take k := by
            rw [htail_takeX, hrawY_eq, List.take_append_of_le_length]
            have hlen_x : rawX.length = xs.length - (n + 1) := List.length_drop
            omega
          have ch_fullX : (f :: rawX).IsChain links := hdrop_nX ▸ chX.drop n
          have ch_fullY : (f :: rawY).IsChain links := hdrop_nY ▸ chY.drop n
          have hg_fullX : ∀ d', geometry d' (f :: rawX) := fun d' q hq =>
            hgX d' q (List.mem_of_mem_drop (hdrop_nX.symm ▸ hq))
          have hg_fullY : ∀ d', geometry d' (f :: rawY) := fun d' q hq =>
            hgY d' q (List.mem_of_mem_drop (hdrop_nY.symm ▸ hq))
          dsimp only
          rw [hseg_end]
          by_cases hr_ng : r = .noGap
          · subst hr_ng
            rw [ite_eq_left rfl] at hcut
            have hmode_ng : (if hasFeatureGap l (elem f chunk.length) then SegTermKind.secondFractal else .noGap) = .noGap :=
              hkind_eq.symm
            rw [hmode_ng, observeBreakFractal81_noGap_eq] at hbrk_copy
            have htail_ne : after.tail ≠ [] := by simp [hafter_eq]
            set ys' := after.tail.dropLast
            set p := after.tail.getLast htail_ne
            have hys_eq : after.tail = ys' ++ [p] := (List.dropLast_append_getLast htail_ne).symm
            have hys_len : ys'.length + 1 = k := by
              have h1 := congrArg List.length hys_eq
              simp only [hafter_eq, List.tail_cons, List.length_append, List.length_cons, List.length_nil] at h1
              simp only [List.length_cons] at hk_eq
              omega
            have ch_after : (f :: (ys' ++ [p])).IsChain links := by
              rw [← hys_eq, htail_takeX]
              have : (f :: rawX).take (k + 1) = f :: rawX.take k := rfl
              exact this ▸ ch_fullX.take (k + 1)
            have hg_after : ∀ d', geometry d' (f :: (ys' ++ [p])) := by
              intro d' q hq
              rw [← hys_eq, htail_takeX] at hq
              rcases List.mem_cons.mp hq with rfl | hmem
              · exact hg_fullX d' q (by simp)
              · exact hg_fullX d' q (List.mem_cons_of_mem _ (List.mem_of_mem_take hmem))
            have hnewHit : observeBreakFractal a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
                (chunk.length + 1) [elem f chunk.length] [] false false (ys' ++ [p]) = some .noGap := by
              have : ys' ++ [p] = s0 :: u0 :: rest := by simpa [hafter_eq] using hys_eq.symm
              rw [this]; exact hbrk_copy
            have hold : observeBreakFractal a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
                (chunk.length + 1) [elem f chunk.length] [] false false ys' = none := by
              by_cases hshort : ys'.length ≤ 1
              · exact short_obs_none a.dir f ys' (chunk.length + 1) chunk.length
                  ((List.isChain_append.mp (show ((f :: ys') ++ [p]).IsChain links from ch_after)).1)
                  hf_dir hshort
              · cases hobs : observeBreakFractal a.dir .noGap f.start.pivot.extreme f.stop.pivot.extreme
                    (chunk.length + 1) [elem f chunk.length] [] false false ys' with
                | none => rfl
                | some r' =>
                  exfalso
                  have hr' : r' = .noGap := observeBreakFractal_kind _ _ _ _ _ _ _ _ _ _ _ hobs
                  subst hr'
                  cases hys' : ys' with
                  | nil => simp [hys'] at hshort
                  | cons s' ys1 =>
                    cases ys1 with
                    | nil => simp [hys'] at hshort
                    | cons u' rest' =>
                      have hsu : s' = s0 ∧ u' = u0 := by
                        have h1 : (s' :: u' :: rest') ++ [p] = s0 :: u0 :: rest := by
                          rw [← hys', ← hys_eq, hafter_eq]; rfl
                        simp at h1; exact ⟨h1.1, h1.2.1⟩
                      obtain ⟨rfl, rfl⟩ := hsu
                      set pre' := xs.take (t - 1)
                      have hprev_none : atTimeGate g origX pos pre' = none := hmin (t - 1) (by omega)
                      have hpre'_len : pre'.length = t - 1 := List.length_take_of_le (by omega)
                      have ht_ge4 : n + 4 ≤ t := by omega
                      have hpre'_head : pre'.head? = some a := by
                        have h1 : pre' = pre.take (t - 1) := by simp [pre', pre, List.take_take]
                        rw [h1]
                        cases hp0 : pre with
                        | nil => simp [hp0] at hhead
                        | cons x xs0 =>
                          rw [hp0] at hhead; cases hhead
                          have : t - 1 = (t - 2) + 1 := by omega
                          rw [this, List.take_succ_cons]; rfl
                      have hpre'_chunk : pre'.take n = chunk := by
                        simp [pre', chunk, pre, List.take_take,
                          show min n (t - 1) = n by omega, show min n t = n by omega]
                      have hpre'_drop : pre'.drop n = f :: ys' := by
                        have h1 : pre' = pre.take (t - 1) := by simp [pre', pre, List.take_take]
                        rw [h1, List.drop_take]
                        have h2 : after = f :: (ys' ++ [p]) := by
                          have := congrArg (f :: ·) hys_eq
                          simpa [hafter_eq] using this
                        have hsub : t - 1 - n = ys'.length + 1 := by omega
                        change after.take (t - 1 - n) = f :: ys'
                        rw [h2, hsub, List.take_succ_cons, List.take_append_of_le_length (le_refl _), List.take_length]
                      have hbrk' : breakPure81 a.dir chunk (f :: ys') = some .noGap := by
                        unfold breakPure81
                        rw [hlast, hys']
                        dsimp only
                        rw [ite_eq_right hgate1, ite_eq_right hgate2, hmode_ng, observeBreakFractal81_noGap_eq]
                        simpa [hys'] using hobs
                      have hn_in' : n ∈ sizes pre'.length := by
                        simp only [sizes, List.mem_map, List.mem_range]
                        exact ⟨m, by rw [hpre'_len]; omega, rfl⟩
                      have ch_ys' : (f :: ys').IsChain links :=
                        (List.isChain_append.mp (show ((f :: ys') ++ [p]).IsChain links from ch_after)).1
                      obtain ⟨c0, hc0⟩ := cutAt_exists a.dir f ys' ys'.length ch_ys' hf_dir
                      unfold atTimeGate at hprev_none
                      simp only [Bind.bind, Option.bind, Pure.pure, hpre'_head] at hprev_none
                      have hfn := List.findSome?_eq_none_iff.mp hprev_none n hn_in'
                      simp only [hpre'_chunk, hpre'_drop, hbrk', hseg, hgt, ite_true,
                        List.head?_cons, List.tail_cons, List.length_cons, Nat.add_sub_cancel, hc0] at hfn
                      contradiction
            have hfrac_after : fracIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 after.tail = some k := by
              rw [hys_eq, ← hys_len]
              have sub : f :: ys' <+: f :: (ys' ++ [p]) := ⟨[p], rfl⟩
              have hold' := hold
              have hnew' := hnewHit
              rw [T2 a.dir f ys' (chunk.length + 1) chunk.length
                  ((List.isChain_append.mp (show ((f :: ys') ++ [p]).IsChain links from ch_after)).1)
                  (fun q h => hg_after a.dir q (sub.mem h)) hf_dir, ← fracIdx_spec a.dir _ _ 1] at hold'
              rw [T2 a.dir f _ (chunk.length + 1) chunk.length ch_after (hg_after a.dir) hf_dir,
                  ← fracIdx_spec a.dir _ _ 1] at hnew'
              obtain ⟨k0, hk0, _⟩ := Option.map_eq_some_iff.mp hnew'
              have hlast_k := frac_last a.dir _ _ 1 ys' p k0 (Option.map_eq_none_iff.mp hold') hk0
              simpa [show k0 = ys'.length + 1 by omega] using hk0
            have hfrac_X : fracIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 rawX = some k := by
              have hsplit : after.tail ++ rawX.drop k = rawX := by rw [htail_takeX, List.take_append_drop]
              rw [← hsplit]; exact fracIdx_append a.dir _ _ 1 k _ _ hfrac_after
            have hfrac_Y : fracIdx a.dir f.start.pivot.extreme f.stop.pivot.extreme 1 rawY = some k := by
              rw [hrawY_eq]; exact fracIdx_append a.dir _ _ 1 k _ _ hfrac_X
            have hcut_X : cutAt a.dir f rawX k = some c := cutAt_take_eq a.dir f rawX k c (htail_takeX ▸ hcut)
            have hcut_Y : cutAt a.dir f rawY k = some c := cutAt_take_eq a.dir f rawY k c (htail_takeY ▸ hcut)
            have hred_X : reduce a.dir f rawX = some c := by simp [reduce, hfrac_X, hcut_X]
            have hred_Y : reduce a.dir f rawY = some c := by simp [reduce, hfrac_Y, hcut_Y]
            obtain ⟨ch_redX, hg_redX, _⟩ := geometry_both_of_A2 a.dir f rawX c ch_fullX hg_fullX hf_dir hred_X
            obtain ⟨ch_redY, hg_redY, _⟩ := geometry_both_of_A2 a.dir f rawY c ch_fullY hg_fullY hf_dir hred_Y
            obtain ⟨preL, b', mid', sL, tL, tailX, heqX, hkL, hmL, hleL, hdirL, _, hskL, hs_not, _, hs_dir, ht_dir, ht_ne, _⟩ :=
              locate_all a.dir f rawX k ch_fullX hf_dir hfrac_X
            obtain ⟨c', hcut', hexL, hstL, hstopL⟩ := cut_located a.dir f b' rawX preL (mid' ++ sL :: tL :: tailX) k heqX hmL hleL hdirL
            rw [hcut_X] at hcut'; cases hcut'
            have hdrop_X : rawX.drop c.extra = mid' ++ sL :: tL :: tailX := by
              have h1 := congrArg (List.drop (preL.length + 1)) heqX
              simpa [hexL, List.drop_append, List.drop_eq_nil_of_le (show preL.length ≤ preL.length + 1 by omega)] using h1
            have hex_le_X : c.extra ≤ rawX.length := by
              have hlen := congrArg List.length heqX
              simp at hlen; omega
            have hdrop_Y : rawY.drop c.extra = mid' ++ sL :: tL :: (tailX ++ zY) := by
              rw [hrawY_eq, List.drop_append_of_le_length hex_le_X, hdrop_X]
              simp [List.append_assoc]
            have hpref_len : (c.head :: mid' ++ [sL]).length = k - c.extra := by simp; omega
            have happ_X : c.apply rawX = (c.head :: mid' ++ [sL]) ++ tL :: tailX := by
              simp [Cut.apply, hdrop_X, List.append_assoc]
            have happ_Y : c.apply rawY = (c.head :: mid' ++ [sL]) ++ tL :: (tailX ++ zY) := by
              simp [Cut.apply, hdrop_Y, List.append_assoc]
            have hed_X : edit (k - c.extra) (c.apply rawX) =
                ((c.head :: mid' ++ [sL]) ++ (sweep tL tailX).apply tailX, (sweep tL tailX).extra) := by
              rw [happ_X, ← hpref_len]; exact edit_append_prefix (c.head :: mid' ++ [sL]) tL tailX
            have hed_Y : edit (k - c.extra) (c.apply rawY) =
                ((c.head :: mid' ++ [sL]) ++ (sweep tL (tailX ++ zY)).apply (tailX ++ zY), (sweep tL (tailX ++ zY)).extra) := by
              rw [happ_Y, ← hpref_len]; exact edit_append_prefix (c.head :: mid' ++ [sL]) tL (tailX ++ zY)
            simp only [Option.getD_some, reduceB, ite_true]
            rcases sweep_dichotomy tL tailX zY with hsame | hrem_case
            · left
              have hqsY_ch : (edit (k - c.extra) (c.apply rawY)).1.IsChain links :=
                (edit_good .up (k - c.extra) (c.apply rawY) ch_redY (hg_redY .up)).1
              have hqsY_hg : ∀ d', geometry d' (edit (k - c.extra) (c.apply rawY)).1 := fun d' =>
                (edit_good d' (k - c.extra) (c.apply rawY) ch_redY (hg_redY d')).2.1
              refine ⟨?_, ?_, hqsY_ch, hqsY_hg⟩
              · rw [hed_X, hed_Y, hsame]
                dsimp only [Cut.apply]
                rw [List.drop_append_of_le_length (sweep_bound tL tailX)]
                exact ⟨zY, by simp [List.append_assoc]⟩
              · rw [hed_X, hed_Y, hsame]
            · right
              rw [hed_X]
              dsimp only [Cut.apply]
              set sw := sweep tL tailX
              have hqsX_eq : (c.head :: mid' ++ [sL]) ++ sw.head :: tailX.drop sw.extra =
                  c.head :: (mid' ++ sL :: sw.head :: tailX.drop sw.extra) := by simp [List.append_assoc]
              rw [hqsX_eq]
              have hqsX_ch : (c.head :: (mid' ++ sL :: sw.head :: tailX.drop sw.extra)).IsChain links := by
                have := (edit_good .up (k - c.extra) (c.apply rawX) ch_redX (hg_redX .up)).1
                rw [hed_X] at this
                simpa [Cut.apply, List.append_assoc] using this
              have hqsX_hg : ∀ d', geometry d' (c.head :: (mid' ++ sL :: sw.head :: tailX.drop sw.extra)) := by
                intro d'
                have := (edit_good d' (k - c.extra) (c.apply rawX) ch_redX (hg_redX d')).2.1
                rw [hed_X] at this
                simpa [Cut.apply, List.append_assoc] using this
              have hch_tY : (tL :: (tailX ++ zY)).IsChain links := by
                rw [happ_Y] at ch_redY
                exact (List.isChain_append.mp ch_redY).2.1
              have hhg_tY : geometry a.dir (tL :: (tailX ++ zY)) := by
                intro q hq rev
                rw [happ_Y] at hg_redY
                exact hg_redY a.dir q (List.mem_append_right _ hq) rev
              have hsw_start : sw.head.start = tL.start := sweep_start tL tailX
              have hsw_dir : sw.head.dir ≠ a.dir := by simpa only [Pen.dir, hsw_start] using ht_dir
              have hc_dir : c.head.dir ≠ a.dir := by simpa only [Pen.dir, hstL] using hf_dir
              have hs_sw_stop : sL.stop.pivot = sw.head.start.pivot := by
                rw [hsw_start]
                have h1 : (b' :: (mid' ++ sL :: tL :: tailX)).IsChain links :=
                  (List.isChain_append.mp (heqX ▸ ch_fullX)).2.1
                have h2 : (sL :: tL :: tailX).IsChain links :=
                  (List.isChain_append.mp (show ((b' :: mid') ++ (sL :: tL :: tailX)).IsChain links from h1)).2.1
                exact (List.isChain_cons_cons.mp h2).1
              have hrem_prop : tailX.drop sw.extra = [] ∨
                  ∃ x, tailX.drop sw.extra = [x] ∧ x.dir = a.dir ∧
                    advances a.dir sw.head.start.pivot.extreme x.stop.pivot.extreme = false := by
                rcases hrem_case with hnil | ⟨x, y, z', hrem1, hz_eq, hinc⟩
                · exact Or.inl hnil
                · right
                  refine ⟨x, hrem1, ?_, ?_⟩
                  · obtain ⟨hch_ext, _⟩ := sweep_good_ext a.dir tL tailX zY hch_tY hhg_tY
                    have hdrop_ext : (tailX ++ zY).drop sw.extra = x :: y :: z' := by
                      rw [List.drop_append_of_le_length (sweep_bound tL tailX), hrem1, hz_eq]; rfl
                    rw [hdrop_ext] at hch_ext
                    exact other_dir (dir_next (List.isChain_cons_cons.mp hch_ext).1) hsw_dir
                  · obtain ⟨hch_ext, hhg_ext⟩ := sweep_good_ext a.dir tL tailX zY hch_tY hhg_tY
                    have hdrop_ext : (tailX ++ zY).drop sw.extra = x :: y :: z' := by
                      rw [List.drop_append_of_le_length (sweep_bound tL tailX), hrem1, hz_eq]; rfl
                    rw [hdrop_ext] at hch_ext hhg_ext
                    obtain ⟨hcX_x, hx_yz⟩ := List.isChain_cons_cons.mp hch_ext
                    obtain ⟨hx_y, _⟩ := List.isChain_cons_cons.mp hx_yz
                    have hx_d := other_dir (dir_next hcX_x) hsw_dir
                    have hy_opp : y.dir ≠ a.dir := by simpa [hx_d, ne_comm] using dir_next hx_y
                    have hfit_sw := hhg_ext sw.head List.mem_cons_self hsw_dir
                    have hfit_y := hhg_ext y (by simp) hy_opp
                    change x.stop.pivot = y.start.pivot at hx_y
                    have hnx := hfit_sw.1
                    have hny := hfit_y.1
                    rw [← hx_y] at hny
                    cases hd : a.dir <;>
                      (simp only [hd, near, advances, Bar.contains, ite_true, ite_false, reduceCtorEq] at hnx hny hinc ⊢; grind)
              exact rewrite_tail_no_winner81 a.dir f.start.pivot.extreme c.head mid' sL sw.head (tailX.drop sw.extra)
                hc_dir hs_dir hsw_dir hs_sw_stop hs_not (by rw [hsw_start]; exact ht_ne)
                (by rw [hstopL]; exact hskL) hrem_prop hqsX_ch hqsX_hg
          · left
            have hne : some r ≠ some .noGap := fun h => hr_ng (Option.some.inj h)
            rw [ite_eq_right hr_ng] at hcut
            cases hcut
            simp only [Option.getD_some, reduceB, ite_eq_right hne, Cut.apply, List.drop_zero]
            exact ⟨⟨zY, by simp [hrawY_eq]⟩, trivial, ch_fullY, hg_fullY⟩

private theorem posInvBase_step_shift {origLen psLen n e j h qsLen : Nat} {pos : Nat → Nat}
    (hp : PosInvBase origLen pos psLen)
    (hlen : qsLen + n + e + h = psLen)
    (hmid : (e = 0 ∧ h = 0) ∨ e + j ≤ psLen - n) :
    PosInvBase origLen (shift pos n e j h) qsLen := by
  have hmap_le : ∀ v, v ≤ qsLen →
      n + v + (if 0 < v then e else 0) + (if j < v then h else 0) ≤ psLen := by
    intro v hv
    rcases hmid with ⟨rfl, rfl⟩ | hej
    · simp; omega
    · by_cases hv0 : 0 < v
      · by_cases hvj : j < v
        · simp only [hv0, hvj, ite_true]; omega
        · simp only [hv0, hvj, ite_true, ite_false]; omega
      · simp only [hv0, ite_false]
        have hvz : v = 0 := by omega
        subst hvz; simp; omega
  refine ⟨?_, ?_⟩
  · intro u v huv hv
    dsimp only [shift]
    set gu := n + u + (if 0 < u then e else 0) + (if j < u then h else 0)
    set gv := n + v + (if 0 < v then e else 0) + (if j < v then h else 0)
    have hguv : gu + (v - u) ≤ gv := by dsimp only [gu, gv]; split_ifs <;> omega
    have h1 := hp.step gu gv (by omega) (hmap_le v hv)
    omega
  · intro v hv
    exact hp.bound _ (hmap_le v hv)

/-- 通用加门 `walkGate` 延拓稳定定理：对任意满足 `PrefixStableGate` 的门、
任意 `origX <+: origY` 与 `xs <+: ys`，已确认段列表保持前缀不变。 -/
theorem walkGate_stable (g : RawGate P) (hg : PrefixStableGate g)
    (origX origY : List (Pen P)) (pos : Nat → Nat) {xs ys : List (Pen P)} (f₁ f₂ : Nat)
    (hpO : origX <+: origY) (hp : xs <+: ys) (hf : f₁ ≤ f₂)
    (hpos : PosInvBase origX.length pos xs.length)
    (chY : ys.IsChain links) (hgY : ∀ d, geometry d ys) :
    confirmedRows (walkGate g origX pos xs f₁) <+: confirmedRows (walkGate g origY pos ys f₂) := by
  induction f₁ generalizing xs ys pos f₂ with
  | zero => simp [walkGate, confirmedRows]
  | succ f₁ ih =>
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      cases hx : winnerGate g origX pos xs with
      | none => simp only [walkGate, hx, open_emptyB, List.nil_prefix]
      | some w =>
        have hy : winnerGate g origY pos ys = some w :=
          winnerGate_prefix_persists hg hpO hp hpos hx
        have hstep := winnerGate_extract g origX pos xs ys w hp chY hgY hx
        dsimp only at hstep
        obtain ⟨_, _, _, _, _, _, _, _, _, _, k0, _, _, hend, _, hci, _, _, hkle, _, _, hcut⟩ :=
          winnerGate_props g origX pos xs w hx
        have hlenX := (reduceB_len_step_gate g origX pos xs w hx).1
        let k := w.row.confirmIdx.getD 0
        let rawX := xs.drop (w.size + 1)
        let rawY := ys.drop (w.size + 1)
        let red := reduceB w.cut w.row.seg.endedBy k
        let pos' := shift pos w.size w.cut.extra (k - w.cut.extra)
        have hmidX : (w.cut.extra = 0 ∧ (red rawX).2 = 0) ∨
            w.cut.extra + (k - w.cut.extra) ≤ xs.length - w.size := by
          dsimp only [k, red, rawX]
          rw [hci, Option.getD_some]
          rcases hcut with ⟨_, hcle, _⟩ | ⟨hne, hceq⟩
          · right; omega
          · left
            have hne' : w.row.seg.endedBy ≠ some .noGap := by
              rw [hend]; intro h0; exact hne (Option.some.inj h0)
            exact ⟨by rw [hceq], by simp only [reduceB, ite_eq_right hne']⟩
        have hpos' : PosInvBase origX.length (pos' (red rawX).2) (red rawX).1.length :=
          posInvBase_step_shift hpos hlenX hmidX
        have tail : confirmedRows (walkGate g origX (pos' (red rawX).2) (red rawX).1 f₁) <+:
            confirmedRows (walkGate g origY (pos' (red rawY).2) (red rawY).1 f₂) := by
          rcases hstep with ⟨hpr, heq, ch', hg'⟩ | hnowin81
          · rw [heq]
            exact ih _ _ hpr (by omega) (heq ▸ hpos') ch' hg'
          · cases f₁ with
            | zero => simp [walkGate, confirmedRows]
            | succ f₁' =>
              have hnowinG : winnerGate g origX (pos' (red rawX).2) (red rawX).1 = none :=
                winnerGate_none_of_winner81_none g origX (pos' (red rawX).2) (red rawX).1 hnowin81
              change confirmedRows (walkGate g origX (pos' (red rawX).2) (red rawX).1 (f₁' + 1)) <+: _
              rw [walkGate, hnowinG]
              simp only [open_emptyB, List.nil_prefix]
        simp only [walkGate, hx, hy, confirmedRows, List.filter_cons]
        obtain ⟨z, hz⟩ := tail
        split <;> exact ⟨z, by simpa only [confirmedRows, pos', red, rawX, rawY, k, List.cons_append, List.cons.injEq, true_and] using hz⟩

/-- 通用加门延拓稳定主定理（截断前缀形式）：允许任意并列，仅需共端链与双向几何。 -/
theorem comboGate_stable (g : RawGate P) (hg : PrefixStableGate g)
    (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hgP : ∀ d, geometry d pens) :
    confirmedRows (traceGate g (pens.take k) start) <+: confirmedRows (traceGate g pens start) := by
  by_cases hst : start ≤ (pens.take k).length
  · have hpO : pens.take k <+: pens := List.take_prefix k pens
    have hp := hpO.drop start
    have hpos : PosInvBase (pens.take k).length (start + ·) ((pens.take k).drop start).length :=
      ⟨fun u v huv _ => by omega, fun v hv => by simp only [List.length_drop] at hv; omega⟩
    exact walkGate_stable g hg (pens.take k) pens (start + ·) _ _ hpO hp hp.length_le hpos
      (ch.drop start) (fun d p hmem => hgP d p (List.mem_of_mem_drop hmem))
  · have hnil : (pens.take k).drop start = [] := List.drop_eq_nil_of_le (by omega)
    simp [traceGate, hnil, walkGate, confirmedRows]

/-- 通用加门延拓稳定主定理（末尾追加形式）。 -/
theorem comboGate_stable_append (g : RawGate P) (hg : PrefixStableGate g)
    (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hgP : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceGate g pens start) <+: confirmedRows (traceGate g (pens ++ extra) start) := by
  have h := comboGate_stable g hg (pens ++ extra) pens.length start ch hgP
  simpa [List.take_left] using h

-- 具名三大加门候选的延拓稳定主定理

/-- B.3 主定理（`ComboGateNext` 截断前缀形式）。 -/
theorem comboGateNext_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceGateNext (pens.take k) start) <+: confirmedRows (traceGateNext pens start) :=
  comboGate_stable gateNext prefixStable_gateNext pens k start ch hg

/-- B.3 主定理（`ComboGateNext` 末尾追加形式）。 -/
theorem comboGateNext_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceGateNext pens start) <+: confirmedRows (traceGateNext (pens ++ extra) start) :=
  comboGate_stable_append gateNext prefixStable_gateNext pens extra start ch hg

/-- B.3 主定理（`ComboGateBoth` 截断前缀形式）。 -/
theorem comboGateBoth_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceGateBoth (pens.take k) start) <+: confirmedRows (traceGateBoth pens start) :=
  comboGate_stable gateBoth prefixStable_gateBoth pens k start ch hg

/-- B.3 主定理（`ComboGateBoth` 末尾追加形式）。 -/
theorem comboGateBoth_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceGateBoth pens start) <+: confirmedRows (traceGateBoth (pens ++ extra) start) :=
  comboGate_stable_append gateBoth prefixStable_gateBoth pens extra start ch hg

/-- B.3 主定理（`ComboGateCur` 截断前缀形式）。 -/
theorem comboGateCur_stable (pens : List (Pen P)) (k start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d, geometry d pens) :
    confirmedRows (traceGateCur (pens.take k) start) <+: confirmedRows (traceGateCur pens start) :=
  comboGate_stable gateCur prefixStable_gateCur pens k start ch hg

/-- B.3 主定理（`ComboGateCur` 末尾追加形式）。 -/
theorem comboGateCur_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceGateCur pens start) <+: confirmedRows (traceGateCur (pens ++ extra) start) :=
  comboGate_stable_append gateCur prefixStable_gateCur pens extra start ch hg

end FM33.ComboGate.Stable
