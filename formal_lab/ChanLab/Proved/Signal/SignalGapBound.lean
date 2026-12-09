module

public import ChanLab.Proved.Signal.FirstPointReachability
public import ChanLab.Proved.Tower.BlockLengthBounds
public import Chan.Proofs.CanonicalTowerExistence

/-!
# 猜想 13：信号最长空窗与精确上界 `K = 7`

本文件针对默认九段规则 `R := carryNineRule CarryNineParams.default` 与 `.maxExt` 中枢口径认证器，
给出信号最长空窗的完整结构定理与最小上界 `K = 7` 的证明：
1. `altSeq_center_seed_confirmedOsc`（一般性引理）：对任意线性序价格空间 `[LinearOrder P]`、
   任意满足交替方向与段端位于方向极值（`EndAtExtremes`）的分解 `d`（任意规则、任意层深与任意观察起点），
   只要中枢 `z ∈ d.ledger.centers` 满足 `d.origin ≤ z.start` 且 `z.start + 3 < d.steps.length`，
   则在成核切点 `z.start + 3` 处必触发确认版震荡买点或卖点。
2. `carry_maxExt_center_len_le_nine`：在 `R` 的 `.maxExt` 深度 0 分解上，对任意 `Zigzag P`，
   账本中全部中枢（包括已完成块与未完成尾部）均满足 `z.stop ≤ z.start + 9`（未完成尾部更满足 `≤ z.start + 8`）。
3. `carry_maxExt_signal_gap_bound_seven`（猜想 13 主定理）：结合以上两步，当任意连续 `K = 7` 个切点
   落在 `R` 下某已登记中枢 `z` 的生存期 `[z.start + 1, z.stop]`（且 `z.start + 3 < d.steps.length`）内时，
   必至少包含 1 个信号（具体即 `z.start + 3` 处的确认版震荡买点或卖点），对任意 `StrengthJudge P` 成立。
4. `carry_maxExt_signal_gap_six_attained`（可达性判例）：10 段缩幅震荡折线
   `gapSixWitness10 = [0, 10, 0, 10, 1, 9, 2, 8, 3, 7, 4]` 在中枢 `[0, 9)` 生存期 `[1, 9]` 内
   于连续 6 个切点 `{4, 5, 6, 7, 8, 9}` 上对任意力度判据均无任何信号，证明 `K = 7` 不可再降。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Path Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower
open ChanLab.Tower

universe u

public theorem walk_last_ends_nil {P : Type u} [LinearOrder P]
    {r : BlockRule.{u}} {k : Nat} {xs : List (Seg P)} {past : List Nat} {i : Nat} {tail : List Nat}
    (w : Walk r k xs past i tail) :
    ∃ pastLast, r.ends k xs pastLast ((i :: tail).getLast (List.cons_ne_nil _ _)) = [] := by
  induction w with
  | @stop p i he => exact ⟨p, he⟩
  | @step p i j js _ _ ih =>
    simpa [List.getLast_cons (List.cons_ne_nil j js)] using ih

public theorem window?_prefix_isSome {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {s stop hi : Nat} {z : Center P}
    (hw : Center.window? xs s stop = some z) (hlo : s + 3 ≤ hi) (hhi : hi ≤ stop) :
    (Center.window? xs s hi).isSome = true := by
  have hinfo := ChanLab.Tower.window?_info hw
  have hstop_le : stop ≤ xs.length := by
    unfold Center.window? at hw
    split at hw
    · cases hw
    · omega
  have hcov : xs.extract s stop = z.cover := hinfo.2.2.2.2
  have hex_pref : xs.extract s hi = (xs.extract s stop).take (hi - s) := by
    rw [List.extract_eq_take_drop, List.extract_eq_take_drop, List.take_take]
    congr 1; omega
  rw [hcov] at hex_pref
  unfold Center.cover at hex_pref
  have hlen3 : 3 ≤ hi - s := by omega
  have hsub : hi - s = (hi - s - 3) + 3 := by omega
  have htk : (z.a :: z.b :: z.c :: z.more).take (hi - s) =
      z.a :: z.b :: z.c :: z.more.take (hi - s - 3) := by
    rw [hsub]
    rfl
  rw [htk] at hex_pref
  unfold Center.window?
  have hnotgt : ¬ (hi > xs.length) := by omega
  simp only [hnotgt, ↓reduceIte, hex_pref]
  have hseed : (Center.seedBounds z.a z.b z.c).1 ≤ (Center.seedBounds z.a z.b z.c).2 := z.seed
  have hext : ∀ seg ∈ z.more.take (hi - s - 3),
      overlaps ⟨(Center.seedBounds z.a z.b z.c).1, (Center.seedBounds z.a z.b z.c).2, hseed⟩ seg.range :=
    fun seg hseg => z.extension seg (List.mem_of_mem_take hseg)
  simp only [hseed, ↓reduceDIte]
  split
  · rfl
  · rename_i hneg; exact False.elim (hneg hext)

public theorem firstSeedFrom_eq_of_firstSeedIn {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {pos s : Nat}
    (hf : firstSeedIn xs pos xs.length = some s) :
    firstSeedFrom xs pos = some s := by
  unfold firstSeedIn at hf
  split at hf
  · rename_i hle
    obtain ⟨hcs, l1, l2, happ, hnone⟩ := List.find?_eq_some_iff_append.mp hf
    have hs_mem : s ∈ (List.range (xs.length - 2 - pos)).map (pos + ·) := by
      rw [happ]; simp
    simp only [List.mem_map, List.mem_range] at hs_mem
    obtain ⟨k, hk, hsk⟩ := hs_mem
    have hwin_s : (Center.window? xs s (s + 3)).isSome = true := by
      rw [ChanLab.Tower.window3_isSome_iff_canSeed]; exact hcs
    have hbefore : ∀ t, pos ≤ t → t < s → (Center.window? xs t (t + 3)).isSome = false := by
      intro t ht1 ht2
      have ht_mem : t ∈ l1 := by
        have hlen1 : l1.length = k := by
          have hget : ((List.range (xs.length - 2 - pos)).map (pos + ·))[l1.length]? = some s := by
            rw [happ, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          have hlt1 : l1.length < xs.length - 2 - pos := by
            have := (List.getElem?_eq_some_iff.mp hget).1
            simp only [List.length_map, List.length_range] at this
            exact this
          rw [List.getElem?_eq_getElem (by simp; exact hlt1)] at hget
          simp only [List.getElem_map, List.getElem_range, Option.some.injEq] at hget
          omega
        have ht_get : ((List.range (xs.length - 2 - pos)).map (pos + ·))[t - pos]? = some t := by
          rw [List.getElem?_eq_getElem (by simp; omega)]
          simp; omega
        rw [happ, List.getElem?_append_left (by omega)] at ht_get
        exact List.mem_of_getElem? ht_get
      have hfalse := hnone t ht_mem
      rw [ChanLab.Tower.window3_isSome_iff_canSeed]
      simpa using hfalse
    unfold firstSeedFrom
    rw [List.find?_eq_some_iff_append]
    refine ⟨hwin_s, (List.range (s - pos)).map (pos + ·),
      (List.range (xs.length - (s + 1))).map ((s + 1) + ·), ?_, ?_⟩
    · apply List.ext_getElem
      · simp; omega
      · intro idx h1 _
        simp only [List.length_map, List.length_range] at h1
        by_cases hlt : idx < s - pos
        · rw [List.getElem_append_left (by simp; omega)]; simp
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_range]
          by_cases heq : idx = s - pos
          · subst heq; simp; omega
          · obtain ⟨m, hm⟩ : ∃ m, idx - (s - pos) = m + 1 := ⟨idx - (s - pos) - 1, by omega⟩
            simp only [hm, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
            omega
    · intro t ht
      rw [List.mem_map] at ht
      obtain ⟨j, hj, rfl⟩ := ht
      rw [List.mem_range] at hj
      rw [hbefore (pos + j) (by omega) (by omega)]
      rfl
  · cases hf

public theorem greedyCenters_maxExt_block_len_le_nine {P : Type u} [LinearOrder P]
    (zz : Zigzag P) {a b : Nat} (hb : b ≤ zz.toAltSeq.items.length)
    (hrank : ((carryNineRule CarryNineParams.default).rank 0 zz.toAltSeq.items [] a b).isSome = true) :
    ∀ z ∈ greedyCenters .maxExt zz.toAltSeq.items a b, z.stop ≤ z.start + 9 := by
  let xs := zz.toAltSeq.items
  have hcls_some : (carryClass CarryNineParams.default xs [] a b).isSome = true := by
    change (carryScore CarryNineParams.default xs [] a b).isSome = true at hrank
    unfold carryScore at hrank
    cases hc : carryClass CarryNineParams.default xs [] a b <;> simp [hc] at hrank ⊢
  unfold carryClass at hcls_some
  rw [ChanLab.Tower.carrySeed?_default_eq] at hcls_some
  cases hseed : firstSeedFrom xs a with
  | none => simp [hseed] at hcls_some
  | some seed =>
    have hsp := ChanLab.Tower.firstSeedFrom_props hseed
    simp only [hseed, Bind.bind, Option.bind] at hcls_some
    split at hcls_some
    · simp at hcls_some
    · rename_i hrange
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hrange
      have hfs_ab : firstSeedIn xs a b = some seed := by
        have hf_tk : firstSeedFrom (xs.take b) a = some seed := by
          unfold firstSeedFrom
          rw [List.find?_eq_some_iff_append]
          have hlen_tk : (xs.take b).length = b := by simp [List.length_take]; omega
          have hwin_eq : ∀ t, t + 3 ≤ b →
              (Center.window? (xs.take b) t (t + 3)).isSome = (Center.window? xs t (t + 3)).isSome := by
            intro t ht
            cases hw : Center.window? (xs.take b) t (t + 3) with
            | some z => simp [ChanLab.Tower.window?_of_take hw]
            | none =>
              cases hw' : Center.window? xs t (t + 3) with
              | none => rfl
              | some z =>
                exfalso
                have hex : (xs.take b).extract t (t + 3) = xs.extract t (t + 3) := by
                  rw [List.extract_eq_take_drop, List.extract_eq_take_drop]
                  apply List.ext_getElem
                  · simp [List.length_take, List.length_drop]; omega
                  · intro idx hi1 _
                    simp only [List.length_take, List.length_drop] at hi1
                    simp [List.getElem_take, List.getElem_drop]
                unfold Center.window? at hw hw'
                have hn1 : ¬ (t + 3 > (xs.take b).length) := by rw [hlen_tk]; omega
                have hn2 : ¬ (t + 3 > xs.length) := by omega
                simp only [hn1, ↓reduceIte, hex] at hw
                simp only [hn2, ↓reduceIte] at hw'
                rw [hw] at hw'; cases hw'
          refine ⟨by rw [hwin_eq seed hrange.2]; exact hsp.2.2.1,
            (List.range (seed - a)).map (a + ·),
            (List.range (b - (seed + 1))).map ((seed + 1) + ·), ?_, ?_⟩
          · rw [hlen_tk]
            apply List.ext_getElem
            · simp; omega
            · intro idx h1 _
              simp only [List.length_map, List.length_range] at h1
              by_cases hlt : idx < seed - a
              · rw [List.getElem_append_left (by simp; omega)]; simp
              · rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_map, List.length_range]
                by_cases heq : idx = seed - a
                · subst heq; simp; omega
                · obtain ⟨m, hm⟩ : ∃ m, idx - (seed - a) = m + 1 := ⟨idx - (seed - a) - 1, by omega⟩
                  simp only [hm, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
                  omega
          · intro t ht
            rw [List.mem_map] at ht
            obtain ⟨k, hk, rfl⟩ := ht
            rw [List.mem_range] at hk
            rw [hwin_eq (a + k) (by omega), hsp.2.2.2 (a + k) (by omega) (by omega)]
            rfl
        exact firstSeedIn_eq_of_firstSeedFrom hf_tk hb
      have hsingle_of_win : ∀ (hw : (Center.window? xs seed b).isSome = true) (hble : b ≤ seed + 9),
          ∀ z ∈ greedyCenters .maxExt xs a b, z.stop ≤ z.start + 9 := by
        intro hw hble
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
        have hinfo := ChanLab.Tower.window?_info hz
        have hext := extRun_ge_sub_of_window hz
        have hstop : centerStop .maxExt xs seed b = b := by dsimp only [centerStop]; omega
        have htail : greedyCenters .maxExt xs b b = [] := by
          unfold greedyCenters
          have hnone : firstSeedIn xs b b = none := by unfold firstSeedIn; simp
          split
          · rfl
          · rename_i s h; rw [hnone] at h; cases h
        have hgc : greedyCenters .maxExt xs a b = [z] := by
          unfold greedyCenters
          split
          · rename_i h; rw [hfs_ab] at h; cases h
          · rename_i s h
            rw [hfs_ab] at h; cases h
            dsimp only
            rw [hstop, hz]
            dsimp only
            have hab : a < b := by omega
            simp only [hab, ↓reduceDIte, htail]
        rw [hgc]
        intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        omega
      split at hcls_some
      · rename_i hcap
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
        split at hcls_some
        · simp at hcls_some
        · rename_i hne
          have hbeq : b = seed + 9 := by simpa using hne
          exact hsingle_of_win (hbeq ▸ hcap.2) (by omega)
      · split at hcls_some
        · rename_i hpb
          simp only [Bool.and_eq_true] at hpb
          have het := hpb.1
          unfold earlyTimingPullback at het
          rw [List.any_eq_true] at het
          obtain ⟨extra, hex_mem, hex_true⟩ := het
          rw [List.mem_range] at hex_mem
          cases hwz0 : Center.window? (xs.take b) seed (seed + 3 + extra) with
          | none => rw [hwz0] at hex_true; simp at hex_true
          | some z0 =>
            rw [hwz0] at hex_true
            dsimp only at hex_true
            cases hdep : (z0.departureIndex? .up (xs.take b) <|> z0.departureIndex? .down (xs.take b)) with
            | none => rw [hdep] at hex_true; simp at hex_true
            | some k =>
              rw [hdep] at hex_true
              simp only [Option.bind_some] at hex_true
              cases hn : firstSeedFrom (xs.take b) (k + 1) with
              | none => rw [hn] at hex_true; simp at hex_true
              | some n =>
                rw [hn] at hex_true
                simp only [Option.any_some] at hex_true
                cases hwn : Center.window? (xs.take b) n b with
                | none => rw [hwn] at hex_true; simp at hex_true
                | some nxt =>
                  rw [hwn] at hex_true
                  simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hex_true
                  have hnxt_len9 : nxt.cover.length ≤ 9 := hex_true.1
                  have hz0_info := ChanLab.Tower.window?_info hwz0
                  have hz0_start : z0.start = seed := hz0_info.1
                  have hz0_stop_eq : z0.stop = seed + 3 + extra := hz0_info.2.1
                  let hzz_tk : Zigzag P := ChanLab.Tower.zigzagTake zz b
                  have hdep_info : k + 1 = z0.stop ∧ ∃ back, (xs.take b)[k + 1]? = some back ∧ ¬ z0.extendsWith back := by
                    cases hd1 : z0.departureIndex? .up (xs.take b) with
                    | some k1 =>
                      rw [hd1] at hdep
                      have hk_eq : k1 = k := by simpa [OrElse.orElse, Option.orElse] using hdep
                      subst hk_eq
                      have h1 := ChanLab.Tower.zigzag_departureIndex?_eq_stop_sub_one hzz_tk hwz0 hd1
                      have hta : z0.thirdAt .up (xs.take b) k1 = true := List.find?_some hd1
                      unfold Center.thirdAt Center.firstShapeIndex? at hta
                      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hta
                      have hsh : z0.thirdShapeAt .up (xs.take b) k1 = true := List.find?_some hta.2
                      unfold Center.thirdShapeAt at hsh
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh
                      have hbody := hsh.2
                      cases hlv : (xs.take b)[k1]? with
                      | none => rw [hlv] at hbody; cases hbody
                      | some lv =>
                        cases hbk : (xs.take b)[k1 + 1]? with
                        | none => rw [hlv, hbk] at hbody; cases hbody
                        | some bk =>
                          rw [hlv, hbk] at hbody
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
                          have hnot : ¬ z0.extendsWith bk := by
                            intro hov
                            have hgt : z0.core.hi < bk.range.lo := hbody.2.2.2
                            exact not_le_of_gt hgt (le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _)))
                          exact ⟨by omega, bk, rfl, hnot⟩
                    | none =>
                      rw [hd1] at hdep
                      have hd2 : z0.departureIndex? .down (xs.take b) = some k := by
                        simpa [OrElse.orElse, Option.orElse] using hdep
                      have h1 := ChanLab.Tower.zigzag_departureIndex?_eq_stop_sub_one hzz_tk hwz0 hd2
                      have hta : z0.thirdAt .down (xs.take b) k = true := List.find?_some hd2
                      unfold Center.thirdAt Center.firstShapeIndex? at hta
                      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hta
                      have hsh : z0.thirdShapeAt .down (xs.take b) k = true := List.find?_some hta.2
                      unfold Center.thirdShapeAt at hsh
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh
                      have hbody := hsh.2
                      cases hlv : (xs.take b)[k]? with
                      | none => rw [hlv] at hbody; cases hbody
                      | some lv =>
                        cases hbk : (xs.take b)[k + 1]? with
                        | none => rw [hlv, hbk] at hbody; cases hbody
                        | some bk =>
                          rw [hlv, hbk] at hbody
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
                          have hnot : ¬ z0.extendsWith bk := by
                            intro hov
                            have hlt : bk.range.hi < z0.core.lo := hbody.2.2.2
                            exact not_le_of_gt hlt (le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _)))
                          exact ⟨by omega, bk, rfl, hnot⟩
                  obtain ⟨hk_eq, back, hback_tk, hnot_ext⟩ := hdep_info
                  have hkz0 : k + 1 = z0.stop := by omega
                  have hback_lt : k + 1 < b := by
                    have hlt := (List.getElem?_eq_some_iff.mp hback_tk).1
                    simp only [List.length_take] at hlt; omega
                  have hback_xs : xs[z0.stop]? = some back := by
                    rw [← hkz0]
                    have htk := List.getElem?_take_of_lt hback_lt (l := xs)
                    rw [← htk]; exact hback_tk
                  have hwz0_xs : Center.window? xs seed z0.stop = some z0 := by
                    rw [hz0_stop_eq]; exact ChanLab.Tower.window?_of_take hwz0
                  have hext1 : extRun xs seed = z0.stop - seed :=
                    extRun_eq_of_window_not_extends hwz0_xs hback_xs hnot_ext
                  have hstop1 : centerStop .maxExt xs seed b = k + 1 := by
                    dsimp only [centerStop]; omega
                  have hfs_n : firstSeedIn xs (k + 1) b = some n :=
                    firstSeedIn_eq_of_firstSeedFrom hn hb
                  have hwn_xs : Center.window? xs n b = some nxt :=
                    ChanLab.Tower.window?_of_take hwn
                  have hext2 : b - n ≤ extRun xs n := extRun_ge_sub_of_window hwn_xs
                  have hstop2 : centerStop .maxExt xs n b = b := by
                    dsimp only [centerStop]; omega
                  have htail : greedyCenters .maxExt xs b b = [] := by
                    unfold greedyCenters
                    have hnone : firstSeedIn xs b b = none := by unfold firstSeedIn; simp
                    split
                    · rfl
                    · rename_i s h; rw [hnone] at h; cases h
                  have hgc2 : greedyCenters .maxExt xs (k + 1) b = [nxt] := by
                    unfold greedyCenters
                    split
                    · rename_i h; rw [hfs_n] at h; cases h
                    · rename_i s h
                      rw [hfs_n] at h; cases h
                      dsimp only
                      rw [hstop2, hwn_xs]
                      dsimp only
                      have hlt2 : k + 1 < b := hback_lt
                      simp only [hlt2, ↓reduceDIte, htail]
                  have hgc : greedyCenters .maxExt xs a b = [z0, nxt] := by
                    unfold greedyCenters
                    split
                    · rename_i h; rw [hfs_ab] at h; cases h
                    · rename_i s h
                      rw [hfs_ab] at h; cases h
                      dsimp only
                      rw [hstop1, hkz0, hwz0_xs]
                      dsimp only
                      have hab : a < z0.stop := by omega
                      simp only [hab, ↓reduceDIte]
                      rw [← hkz0, hgc2]
                  rw [hgc]
                  intro c hc
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                  rcases hc with rfl | rfl
                  · omega
                  · unfold Center.stop; omega
        · split at hcls_some
          · simp at hcls_some
          · rename_i hnot9
            dsimp only [CarryNineParams.default] at hcls_some
            cases hw : Center.window? xs seed b with
            | none => simp [hw] at hcls_some
            | some z => exact hsingle_of_win (by simp [hw]) (by omega)

public theorem greedyCenters_maxExt_tail_len_le_nine {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {past : List Nat} {lastMark : Nat}
    (_hlast : lastMark ≤ xs.length)
    (hends : (carryNineRule CarryNineParams.default).ends 0 xs past lastMark = []) :
    ∀ z ∈ greedyCenters .maxExt xs lastMark xs.length, z.stop ≤ z.start + 9 := by
  have hno_rank : ∀ b v, lastMark < b → b ≤ xs.length → (v = 0 ∨ v = 1) →
      carryClass CarryNineParams.default xs [] lastMark b ≠ some v := by
    intro b v hlt hble hv hc
    have hsc : ∃ score, (carryNineRule CarryNineParams.default).rank 0 xs past lastMark b = some score := by
      change ∃ score, carryScore CarryNineParams.default xs [] lastMark b = some score
      unfold carryScore
      rcases hv with rfl | rfl <;> simp [hc]
    obtain ⟨score, hscore⟩ := hsc
    have hmem : (b, score) ∈ (carryNineRule CarryNineParams.default).ends 0 xs past lastMark := by
      unfold BlockRule.ends
      rw [List.mem_filterMap]
      refine ⟨b, by rw [List.mem_range]; omega, ?_⟩
      simp [hlt, hscore]
    rw [hends] at hmem
    cases hmem
  unfold greedyCenters
  split
  · intro _ h; cases h
  · rename_i s hfs
    dsimp only
    have hseed : firstSeedFrom xs lastMark = some s := firstSeedFrom_eq_of_firstSeedIn hfs
    have hsp := ChanLab.Tower.firstSeedFrom_props hseed
    cases hw : Center.window? xs s (centerStop .maxExt xs s xs.length) with
    | none => intro _ h; cases h
    | some z0 =>
      dsimp only
      have hinfo := ChanLab.Tower.window?_info hw
      have hz0_start : z0.start = s := hinfo.1
      have hz0_stop : z0.stop = centerStop .maxExt xs s xs.length := hinfo.2.1
      have hs3_le_stop : s + 3 ≤ centerStop .maxExt xs s xs.length := by
        have : z0.stop = z0.start + z0.cover.length := rfl
        simp only [hz0_start, hz0_stop, Center.cover, List.length_cons] at this
        omega
      have hstop_le_len : centerStop .maxExt xs s xs.length ≤ xs.length := by
        dsimp only [centerStop]; omega
      -- 1. 证 stop < s + 9，否则 b = s + 9 是合法切点，矛盾
      have hstop_lt9 : centerStop .maxExt xs s xs.length < s + 9 := by
        by_contra hge
        have hge9 : s + 9 ≤ centerStop .maxExt xs s xs.length := by omega
        have hw9 := window?_prefix_isSome hw (by omega) hge9
        have hcls9_0 := hno_rank (s + 9) 0 (by omega) (by omega) (Or.inl rfl)
        have hcls9_1 := hno_rank (s + 9) 1 (by omega) (by omega) (Or.inr rfl)
        unfold carryClass at hcls9_0 hcls9_1
        rw [ChanLab.Tower.carrySeed?_default_eq] at hcls9_0 hcls9_1
        simp only [hseed, Bind.bind, Option.bind] at hcls9_0 hcls9_1
        have hok_rng : ¬ (decide (s + 9 > xs.length) || decide (s + 9 < s + 3)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
        simp only [hok_rng, ↓reduceIte, le_refl, decide_true, hw9, Bool.and_self,
          bne_self_eq_false, Bool.false_eq_true] at hcls9_0 hcls9_1
        by_cases hne : (nineEnd? CarryNineParams.default xs s == some (s + 9)) = true
        · simp [hne] at hcls9_1
        · simp only [hne] at hcls9_0
          dsimp only [CarryNineParams.default] at hcls9_0
          simp at hcls9_0
      -- 2. 证 stop = xs.length，否则 xs[stop] 不延伸 z0，按 coreBroken 构成合法切点，矛盾
      have hstop_eq_len : centerStop .maxExt xs s xs.length = xs.length := by
        by_contra hne
        have hstop_lt : centerStop .maxExt xs s xs.length < xs.length := by omega
        have hstop_ext : centerStop .maxExt xs s xs.length = s + extRun xs s := by
          dsimp only [centerStop] at hstop_lt ⊢; omega
        have hget : xs[centerStop .maxExt xs s xs.length]? =
            some xs[centerStop .maxExt xs s xs.length] := List.getElem?_eq_getElem hstop_lt
        have hnot_ext : ¬ z0.extendsWith xs[centerStop .maxExt xs s xs.length] := by
          intro hov
          -- 若 xs[stop] 仍延伸 z0，则 window? xs s (stop + 1) 为 some，故 extRun ≥ stop + 1 - s，矛盾
          have hw_plus : (Center.window? xs s (centerStop .maxExt xs s xs.length + 1)).isSome = true := by
            have hcov := hinfo.2.2.2.2
            have hex_plus : xs.extract s (centerStop .maxExt xs s xs.length + 1) =
                z0.a :: z0.b :: z0.c :: (z0.more ++ [xs[centerStop .maxExt xs s xs.length]]) := by
              have h1 : xs.extract s (centerStop .maxExt xs s xs.length + 1) =
                  xs.extract s (centerStop .maxExt xs s xs.length) ++ [xs[centerStop .maxExt xs s xs.length]] := by
                rw [List.extract_eq_take_drop, List.extract_eq_take_drop]
                apply List.ext_getElem
                · simp [List.length_take, List.length_drop]; omega
                · intro idx h1 _
                  simp only [List.length_take, List.length_drop] at h1
                  by_cases hlt : idx < centerStop .maxExt xs s xs.length - s
                  · rw [List.getElem_append_left (by simp [List.length_take, List.length_drop]; omega)]
                    simp [List.getElem_take, List.getElem_drop]
                  · rw [List.getElem_append_right (by simp [List.length_take, List.length_drop]; omega)]
                    simp only [List.length_take, List.length_drop, List.getElem_take, List.getElem_drop]
                    have heq : idx = centerStop .maxExt xs s xs.length - s := by omega
                    have hsub : idx - min (centerStop .maxExt xs s xs.length - s) (xs.length - s) = 0 := by omega
                    simp only [hsub, List.getElem_singleton]
                    congr 1; omega
              rw [h1, hcov]; rfl
            unfold Center.window?
            have hnotgt : ¬ (centerStop .maxExt xs s xs.length + 1 > xs.length) := by omega
            simp only [hnotgt, ↓reduceIte, hex_plus]
            have hseed0 := z0.seed
            have hext0 : ∀ seg ∈ z0.more ++ [xs[centerStop .maxExt xs s xs.length]],
                overlaps ⟨(Center.seedBounds z0.a z0.b z0.c).1, (Center.seedBounds z0.a z0.b z0.c).2, hseed0⟩ seg.range := by
              intro seg hseg
              rw [List.mem_append, List.mem_singleton] at hseg
              rcases hseg with hm | rfl
              · exact z0.extension seg hm
              · exact hov
            simp only [hseed0, ↓reduceDIte]
            split
            · rfl
            · rename_i hneg; exact False.elim (hneg hext0)
          obtain ⟨z1, hz1⟩ := Option.isSome_iff_exists.mp hw_plus
          have hge := extRun_ge_sub_of_window hz1
          omega
        have hcls_stop0 := hno_rank (centerStop .maxExt xs s xs.length) 0 (by omega) hstop_le_len (Or.inl rfl)
        have hcls_stop1 := hno_rank (centerStop .maxExt xs s xs.length) 1 (by omega) hstop_le_len (Or.inr rfl)
        unfold carryClass at hcls_stop0 hcls_stop1
        rw [ChanLab.Tower.carrySeed?_default_eq] at hcls_stop0 hcls_stop1
        simp only [hseed, Bind.bind, Option.bind] at hcls_stop0 hcls_stop1
        have hok_rng : ¬ (decide (centerStop .maxExt xs s xs.length > xs.length) ||
            decide (centerStop .maxExt xs s xs.length < s + 3)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
        have hnot_ge9 : ¬ (s + 9 ≤ centerStop .maxExt xs s xs.length) := by omega
        simp only [hok_rng, ↓reduceIte, hnot_ge9, decide_false, Bool.false_and, Bool.false_eq_true] at hcls_stop0 hcls_stop1
        by_cases hpb : (earlyTimingPullback xs s (centerStop .maxExt xs s xs.length) &&
            blockExtWithin CarryNineParams.default.carryBound (xs.extract lastMark (centerStop .maxExt xs s xs.length))) = true
        · simp [hpb] at hcls_stop1
        · simp only [hpb] at hcls_stop0
          simp only [Bool.false_eq_true, ↓reduceIte] at hcls_stop0
          dsimp only [CarryNineParams.default] at hcls_stop0
          simp only [hw, hget] at hcls_stop0
          simp [hnot_ext] at hcls_stop0
      -- 3. 因 stop = xs.length，递归尾部为空，唯一中枢 z0 满足 z0.stop ≤ z0.start + 9
      split
      · have htail : greedyCenters .maxExt xs (centerStop .maxExt xs s xs.length) xs.length = [] := by
          rw [hstop_eq_len]
          unfold greedyCenters
          have hnone : firstSeedIn xs xs.length xs.length = none := by unfold firstSeedIn; simp
          split
          · rfl
          · rename_i t h; rw [hnone] at h; cases h
        rw [htail]
        intro c hc
        simp only [List.mem_singleton] at hc
        subst hc
        omega
      · intro _ h; cases h

@[expose] public section

/-- 切点 `cut` 处是否存在任一主线信号（类三买卖点、确认版震荡买卖点、一买卖点、二买卖点）。
因主线 `secondStrength?` 位于宇宙 0，本汇总谓词同在宇宙 0 上声明；底层引理 `altSeq_center_seed_confirmedOsc`
与 `carry_maxExt_center_len_le_nine` 保持任意宇宙 `Type u`。 -/
def hasSignalAt {P : Type} [LinearOrder P] (d : Decomposition P)
    (judge : StrengthJudge P) (cut : Nat) : Bool :=
  isPseudoThirdBuy d cut || isPseudoThirdSell d cut ||
  isConfirmedOscillationBuy d cut || isConfirmedOscillationSell d cut ||
  isFirstBuy d judge cut || isFirstSell d judge cut ||
  isSecondBuy d judge cut || isSecondSell d judge cut

/-- 段的实际出口价位于该段的方向极值端（上段为高点、下段为低点）；对一切折线 `prices ps` 恒成立。 -/
def EndAtExtremes {P : Type u} [LinearOrder P] (d : Decomposition P) : Prop :=
  ∀ (i : Nat) (h : i < d.steps.length), (d.ledger.price ⟨i, h⟩).exit = d.steps[i].zigEnd

/-- 一般性引理：对任意交替段列分解 `d`（任意规则、层深与观察起点），只要段端位于方向极值
（`EndAtExtremes d`），则对账本中任意满足 `d.origin ≤ z.start` 且 `z.start + 3 < d.steps.length` 的
中枢 `z`，在成核切点 `z.start + 3` 处必触发确认版震荡买点或确认版震荡卖点。 -/
theorem altSeq_center_seed_confirmedOsc {P : Type u} [LinearOrder P]
    (d : Decomposition P)
    (halt : d.steps.IsChain (fun a b => a.dir ≠ b.dir))
    (hend : EndAtExtremes d)
    (z : Center P) (hz : z ∈ d.ledger.centers)
    (horg : d.origin ≤ z.start) (hnext : z.start + 3 < d.steps.length) :
    isConfirmedOscillationBuy d (z.start + 3) = true ∨
    isConfirmedOscillationSell d (z.start + 3) = true := by
  have hz_len3 : z.start + 3 ≤ z.stop := by
    unfold Center.stop Center.cover; simp
  -- 1. 证明 d.recent d.origin (z.start + 3) = some z
  have hrec : d.recent d.origin (z.start + 3) = some z := by
    unfold Decomposition.recent
    obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hz
    rw [hsplit]
    have hchron := d.ledger.chronological
    rw [hsplit, List.pairwise_append] at hchron
    have hzl2 : ∀ c ∈ l2, z.stop ≤ c.start := (List.pairwise_cons.mp hchron.2.1).1
    have hl2_nil : l2.filter (fun c => decide (d.origin ≤ c.start ∧ c.start + 3 ≤ z.start + 3)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro c hc
      have hge := hzl2 c hc
      simp only [decide_eq_true_eq]; omega
    rw [List.filter_append, List.filter_cons]
    have hz_pred : decide (d.origin ≤ z.start ∧ z.start + 3 ≤ z.start + 3) = true :=
      decide_eq_true ⟨horg, le_refl _⟩
    simp only [hz_pred, ↓reduceIte, hl2_nil, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil z []),
      List.getLast?_singleton]
  -- 2. 证明 phaseAt d (z.start + 3) = some .oscillation
  have hph : phaseAt d (z.start + 3) = some .oscillation := by
    unfold phaseAt
    have hnot : (decide (z.start + 3 < d.origin) || decide (d.steps.length < z.start + 3)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp [hnot, hrec, hz_len3]
  -- 3. 提取 d.steps[z.start + 2]? = some z.c 以及 z.extendsWith z.c
  have hact := d.ledger.actual z hz
  have hc_get : d.steps[z.start + 2]? = some z.c := by
    have hcov : (d.steps.extract z.start z.stop)[2]? = some z.c := by
      rw [hact.2]; rfl
    rw [List.extract_eq_take_drop] at hcov
    have hlt2 : 2 < z.stop - z.start := by omega
    rw [List.getElem?_take_of_lt hlt2, List.getElem?_drop] at hcov
    exact hcov
  have hc_ext : z.extendsWith z.c := by
    unfold Center.extendsWith overlaps Center.core Center.seedBounds
    dsimp only
    have h1 : z.c.range.lo ≤ max (max z.a.range.lo z.b.range.lo) z.c.range.lo := le_max_right _ _
    have h2 : min (min z.a.range.hi z.b.range.hi) z.c.range.hi ≤ z.c.range.hi := min_le_right _ _
    exact max_le (le_min z.seed (le_trans z.seed h2)) (le_min (le_trans h1 z.seed) z.c.range.ordered)
  -- 4. 由交替链得后继段方向相反
  have hstep2_lt : z.start + 2 < d.steps.length := by omega
  have hget2_eq : d.steps[z.start + 2] = z.c := by
    have h1 := List.getElem?_eq_getElem hstep2_lt
    rw [hc_get] at h1; exact Option.some.inj h1.symm
  have hdir_ne : z.c.dir ≠ d.steps[z.start + 3].dir := by
    rw [← hget2_eq]
    exact List.isChain_iff_getElem.mp halt (z.start + 2) hnext
  -- 5. 提取价格出口 = z.c.zigEnd
  have hpr : d.prices? (z.start + 2) = some ((d.ledger.price ⟨z.start + 2, hstep2_lt⟩).entry, z.c.zigEnd) := by
    unfold Decomposition.prices?
    simp only [hstep2_lt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, true_and]
    rw [hend (z.start + 2) hstep2_lt, hget2_eq]
  have hget3 : d.steps[z.start + 3]? = some d.steps[z.start + 3] := List.getElem?_eq_getElem hnext
  -- 6. 按 z.c.dir 分情况分别触发买点或卖点
  cases hcd : z.c.dir with
  | down =>
    left
    unfold isConfirmedOscillationBuy isOscillationBuy oscillationPoint
    have hnext_up : d.steps[z.start + 3].dir = .up := by
      cases hn : d.steps[z.start + 3].dir with
      | up => rfl
      | down => rw [hcd, hn] at hdir_ne; exact False.elim (hdir_ne rfl)
    have hsub : z.start + 3 - 1 = z.start + 2 := by omega
    have hle_lo : z.c.range.lo ≤ z.core.lo := by
      unfold Center.core Center.seedBounds; exact le_max_right _ _
    have hnot_ahead : ahead .up z.c.zigEnd (edge .down z.core) = false := by
      simp only [Seg.zigEnd, hcd, ahead, edge, decide_eq_false_iff_not, not_lt]
      exact hle_lo
    simp only [hsub, hph, hrec, hc_get, hpr, hget3, hcd, hc_ext, hnext_up, hnot_ahead,
      Nat.zero_lt_succ, and_self, decide_true, Bool.not_false, Bool.and_self,
      Option.any_some, beq_self_eq_true, Dir.flip]
  | up =>
    right
    unfold isConfirmedOscillationSell isOscillationSell oscillationPoint
    have hnext_dn : d.steps[z.start + 3].dir = .down := by
      cases hn : d.steps[z.start + 3].dir with
      | down => rfl
      | up => rw [hcd, hn] at hdir_ne; exact False.elim (hdir_ne rfl)
    have hsub : z.start + 3 - 1 = z.start + 2 := by omega
    have hge_hi : z.core.hi ≤ z.c.range.hi := by
      unfold Center.core Center.seedBounds; exact min_le_right _ _
    have hnot_ahead : ahead .down z.c.zigEnd (edge .up z.core) = false := by
      simp only [Seg.zigEnd, hcd, ahead, edge, decide_eq_false_iff_not, not_lt]
      exact hge_hi
    simp only [hsub, hph, hrec, hc_get, hpr, hget3, hcd, hc_ext, hnext_dn, hnot_ahead,
      Nat.zero_lt_succ, and_self, decide_true, Bool.not_false, Bool.and_self,
      Option.any_some, beq_self_eq_true, Dir.flip]

/-- 默认九段规则 `R` 与 `.maxExt` 口径认证器下，对任意 `Zigzag P` 与任意观察起点 `origin`，
深度 0 账本中登记的每个中枢（含已完成块与未完成尾部）均满足 `z.stop ≤ z.start + 9`。 -/
theorem carry_maxExt_center_len_le_nine {P : Type u} [LinearOrder P]
    (zz : Zigzag P) (origin : Nat) (d : Decomposition P)
    (hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) origin zz.toAltSeq.items = some d) :
    ∀ z ∈ d.ledger.centers, z.stop ≤ z.start + 9 := by
  unfold decompAtDepth0? at hd
  dsimp only at hd
  cases hcert : certifyStage .maxExt (carryNineRule CarryNineParams.default) 0 origin zz.toAltSeq.items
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
          intro z hz
          dsimp only at hz
          rw [List.mem_append] at hz
          rcases hz with hcomp | htail
          · rw [List.mem_flatMap] at hcomp
            obtain ⟨b, hb_mem, hz_b⟩ := hcomp
            have hmem_fin : ∀ (ps : List (Nat × Nat))
                (hps : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 ≤ zz.toAltSeq.items.length)
                (x : Finished zz.toAltSeq.items),
                x ∈ mkFinishedList .maxExt zz.toAltSeq.items ps hps →
                (x.first, x.stop) ∈ ps ∧ x.centers = greedyCenters .maxExt zz.toAltSeq.items x.first x.stop := by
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
            obtain ⟨hpair, hcs_eq⟩ := hmem_fin _ _ b hb_mem
            obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hpair
            set marks := 0 :: walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0
            have hleg_k := hLegal (((marks.zip marks.tail).zipIdx)[k]'(by rw [List.length_zipIdx]; exact hk))
              (List.getElem_mem _)
            simp only [List.getElem_zipIdx] at hleg_k
            rw [hget] at hleg_k
            rw [hcs_eq] at hz_b
            exact greedyCenters_maxExt_block_len_le_nine zz b.bounded.2 hleg_k z hz_b
          · have hwalk := walkRow_walk (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items
              Chan.Proofs.CanonicalTower.carry_det [] 0
            obtain ⟨pastLast, hends⟩ := walk_last_ends_nil hwalk
            have hlast_le : (0 :: walkRow (carryNineRule CarryNineParams.default) 0
                zz.toAltSeq.items [] 0).getLast (List.cons_ne_nil _ _) ≤ zz.toAltSeq.items.length :=
              hValid.2.2 _ (List.getLast_mem _)
            exact greedyCenters_maxExt_tail_len_le_nine hlast_le hends z htail
        · cases hcert
      · cases hcert
    · cases hcert

/-- 猜想 13 主定理（中枢生存期内信号最长空窗上界 `K = 7`）：
在默认九段规则 `R` 与 `.maxExt` 深度 0 认证器（`origin = 0`）下，对任意 `Zigzag P`（满足段端极值
`EndAtExtremes d`）与任意力度判据 `judge`，只要连续 7 个切点 `[k, k + 6]` 落在某已登记中枢 `z` 的
生存期 `[z.start + 1, z.stop]` 内且 `z.start + 3 < d.steps.length`，则其中必有切点触发信号
（精确落在 `c = z.start + 3` 的确认版震荡买点或卖点）。 -/
theorem carry_maxExt_signal_gap_bound_seven {P : Type} [LinearOrder P]
    (zz : Zigzag P) (d : Decomposition P) (judge : StrengthJudge P)
    (hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items = some d)
    (hend : EndAtExtremes d)
    (z : Center P) (hz : z ∈ d.ledger.centers)
    (hnext : z.start + 3 < d.steps.length)
    (k : Nat) (hk_lo : z.start + 1 ≤ k) (hk_hi : k + 6 ≤ z.stop) :
    ∃ c, k ≤ c ∧ c ≤ k + 6 ∧ hasSignalAt d judge c = true := by
  have hlen9 := carry_maxExt_center_len_le_nine zz 0 d hd z hz
  have hsteps_eq : d.steps = zz.toAltSeq.items := by
    unfold decompAtDepth0? at hd
    dsimp only at hd
    cases hcert : certifyStage .maxExt (carryNineRule CarryNineParams.default) 0 0 zz.toAltSeq.items
        (0 :: walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0) with
    | none => rw [hcert] at hd; cases hd
    | some L =>
      rw [hcert] at hd; simp only [Option.some.injEq] at hd; subst hd; rfl
  have horg0 : d.origin = 0 := by
    unfold decompAtDepth0? at hd
    dsimp only at hd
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
  have halt : d.steps.IsChain (fun a b => a.dir ≠ b.dir) := by
    rw [hsteps_eq]; exact zz.toAltSeq.alternating
  have hosc := altSeq_center_seed_confirmedOsc d halt hend z hz (by rw [horg0]; exact Nat.zero_le _) hnext
  refine ⟨z.start + 3, by omega, by omega, ?_⟩
  unfold hasSignalAt
  rcases hosc with hbuy | hsell
  · simp [hbuy]
  · simp [hsell]

/-- 10 段达到最大空窗 6 的内核见证折线：`[0, 10, 0, 10, 1, 9, 2, 8, 3, 7, 4]`。
中枢 `z = [0, 9)` 在 `cut = 3` 触发确认版震荡卖点，而在连续 6 个切点 `{4, 5, 6, 7, 8, 9}`
（均位于 `[z.start + 1, z.stop] = [1, 9]`）上对任意力度判据均无信号。 -/
def gapSixWitness10 : Zigzag Nat :=
  ⟨⟨prices [0, 10, 0, 10, 1, 9, 2, 8, 3, 7, 4], by decide +kernel⟩, by decide +kernel⟩

/-- 内核判例：10 段折线 `gapSixWitness10` 在 `R`（`.maxExt`, `origin = 0`）下满足 `EndAtExtremes`，
存在中枢 `z = [0, 9)` 满足 `z.start + 3 < 10`，且对任意力度判据 `judge`，连续 6 个切点
`4, 5, 6, 7, 8, 9` 上 `hasSignalAt d judge c = false`。 -/
theorem carry_maxExt_signal_gap_six_attained (judge : StrengthJudge Nat) :
    ∃ d z,
      decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 gapSixWitness10.toAltSeq.items = some d ∧
      EndAtExtremes d ∧
      z ∈ d.ledger.centers ∧
      z.start = 0 ∧ z.stop = 9 ∧ z.start + 3 < d.steps.length ∧
      (∀ c, 4 ≤ c → c ≤ 9 → hasSignalAt d judge c = false) := by
  have hcheck :
      (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 gapSixWitness10.toAltSeq.items with
      | some d =>
        decide (d.steps.length = 10) &&
        (List.range 10).all (fun i =>
          match d.prices? i, d.steps[i]? with
          | some (_, ex), some s => decide (ex = s.zigEnd)
          | _, _ => false) &&
        (d.ledger.centers.any (fun z => decide (z.start = 0 ∧ z.stop = 9))) &&
        ([4, 5, 6, 7, 8, 9].all (fun c =>
          !isPseudoThirdBuy d c && !isPseudoThirdSell d c &&
          !isConfirmedOscillationBuy d c && !isConfirmedOscillationSell d c))
      | none => false) = true := by
    decide +kernel
  cases hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 gapSixWitness10.toAltSeq.items with
  | none => rw [hd] at hcheck; cases hcheck
  | some d =>
    rw [hd] at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨hlen10, hall_end⟩, hz_any⟩, hall_nosig⟩ := hcheck
    obtain ⟨z, hz_mem, hz_eq⟩ := List.any_eq_true.mp hz_any
    have hz09 := of_decide_eq_true hz_eq
    have hend : EndAtExtremes d := by
      intro i hi
      have hm : i ∈ List.range 10 := by rw [List.mem_range]; omega
      have hitem := List.all_eq_true.mp hall_end i hm
      have hget : d.steps[i]? = some d.steps[i] := List.getElem?_eq_getElem hi
      have hpr : d.prices? i = some ((d.ledger.price ⟨i, hi⟩).entry, (d.ledger.price ⟨i, hi⟩).exit) := by
        unfold Decomposition.prices?; simp [hi]
      rw [hpr, hget] at hitem
      exact of_decide_eq_true hitem
    refine ⟨d, z, rfl, hend, hz_mem, hz09.1, hz09.2, by omega, ?_⟩
    intro c hc1 hc2
    have hcmem : c ∈ ([4, 5, 6, 7, 8, 9] : List Nat) := by
      have : c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have h4 := List.all_eq_true.mp hall_nosig c hcmem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h4
    have hf1 : isFirstBuy d judge c = false :=
      carry_maxExt_depth0_firstPoint_false gapSixWitness10 0 d hd judge .up c
    have hf2 : isFirstSell d judge c = false :=
      carry_maxExt_depth0_firstPoint_false gapSixWitness10 0 d hd judge .down c
    have hs1 : isSecondBuy d judge c = false := by
      unfold isSecondBuy secondStrength?
      have hf := carry_maxExt_depth0_firstPoint_false gapSixWitness10 0 d hd judge .up (c - 2)
      simp [hf]
    have hs2 : isSecondSell d judge c = false := by
      unfold isSecondSell secondStrength?
      have hf := carry_maxExt_depth0_firstPoint_false gapSixWitness10 0 d hd judge .down (c - 2)
      simp [hf]
    unfold hasSignalAt
    simp [h4.1.1.1, h4.1.1.2, h4.1.2, h4.2, hf1, hf2, hs1, hs2]

/-- 构造长度为 `n` 的单调抬升不交交替段列（每段区间 `[2i, 2i+1]`），用于证明无条件空窗上界不存在。 -/
def risingSeg (i : Nat) : Seg Nat :=
  let dir : Dir := if i % 2 = 0 then .up else .down
  let lo := 2 * i
  let hi := 2 * i + 1
  { dir := dir
    range := ⟨lo, hi, by omega⟩
    source := ⟨i, i, le_refl _⟩
    entry := if i % 2 = 0 then lo else hi
    exit := if i % 2 = 0 then hi else lo
    entryInside := by dsimp only; split <;> constructor <;> omega
    exitInside := by dsimp only; split <;> constructor <;> omega }

/-- 长度为 `n` 的单调抬升不交交替段列。 -/
def risingAltSeq (n : Nat) : AltSeq Nat :=
  { items := (List.range n).map risingSeg
    alternating := by
      rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range, risingSeg]
      by_cases h : i % 2 = 0
      · have h1 : (i + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (i + 1) % 2 = 0 := by omega
        simp [h, h1] }

/-- 单调抬升不交交替段列 `risingAltSeq n` 在 `R`（`.maxExt`, `origin = 0`）下永不成核，
满足 `EndAtExtremes` 且对任意切点与任意力度判据均无主线信号。 -/
theorem risingAltSeq_no_signal (n : Nat) (judge : StrengthJudge Nat) :
    ∃ d,
      decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 (risingAltSeq n).items = some d ∧
      EndAtExtremes d ∧
      d.steps.length = n ∧
      ∀ c, hasSignalAt d judge c = false := by
  have hno_seed : ∀ s, (Center.window? (risingAltSeq n).items s (s + 3)).isSome = false := by
    intro s
    unfold Center.window?
    by_cases hgt : s + 3 > (risingAltSeq n).items.length
    · simp [hgt]
    · simp only [hgt, ↓reduceIte]
      have hlen : (risingAltSeq n).items.length = n := by simp [risingAltSeq]
      have hs3 : s + 3 ≤ n := by omega
      have hex : (risingAltSeq n).items.extract s (s + 3) =
          [risingSeg s, risingSeg (s + 1), risingSeg (s + 2)] := by
        rw [List.extract_eq_take_drop]
        apply List.ext_getElem
        · simp [risingAltSeq]; omega
        · intro idx h1 _
          simp only [List.length_take, List.length_drop, risingAltSeq, List.length_map, List.length_range] at h1
          have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
          rcases hcases with rfl | rfl | rfl <;>
            simp [risingAltSeq, List.getElem_take, List.getElem_drop]
      rw [hex]
      have hfail : ¬ ((Center.seedBounds (risingSeg s) (risingSeg (s + 1)) (risingSeg (s + 2))).1 ≤
          (Center.seedBounds (risingSeg s) (risingSeg (s + 1)) (risingSeg (s + 2))).2) := by
        unfold Center.seedBounds risingSeg
        dsimp only
        omega
      simp [hfail]
  have hno_ends : (carryNineRule CarryNineParams.default).ends 0 (risingAltSeq n).items [] 0 = [] := by
    unfold BlockRule.ends
    rw [List.filterMap_eq_nil_iff]
    intro b _
    by_cases hlt : 0 < b
    · simp only [hlt, ↓reduceIte]
      change (carryScore CarryNineParams.default (risingAltSeq n).items [] 0 b).map (fun score => (b, score)) = none
      unfold carryScore carryClass
      rw [ChanLab.Tower.carrySeed?_default_eq]
      have hnone : firstSeedFrom (risingAltSeq n).items 0 = none := by
        unfold firstSeedFrom
        rw [List.find?_eq_none]
        intro s _
        rw [hno_seed]
        simp
      simp [hnone]
    · simp [hlt]
  have hde_some : (decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 (risingAltSeq n).items).isSome = true :=
    decompAtDepth0?_isSome .maxExt (carryNineRule CarryNineParams.default)
      Chan.Proofs.CanonicalTower.carry_det 0 (risingAltSeq n).items (Nat.zero_le _)
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hde_some
  have hwalk0 : walkRow (carryNineRule CarryNineParams.default) 0 (risingAltSeq n).items [] 0 = [] := by
    rw [walkRow]
    have hw : winners (carryNineRule CarryNineParams.default) 0 (risingAltSeq n).items [] 0 = [] := by
      simp [winners, hno_ends]
    split
    · rename_i j h; rw [hw] at h; cases h
    · rfl
  have hfs_none : firstSeedIn (risingAltSeq n).items 0 (risingAltSeq n).items.length = none := by
    unfold firstSeedIn
    split
    · rw [List.find?_eq_none]
      intro s _
      rw [← ChanLab.Tower.window3_isSome_iff_canSeed, hno_seed]
      simp
    · rfl
  have hgc_nil : greedyCenters .maxExt (risingAltSeq n).items 0 (risingAltSeq n).items.length = [] := by
    unfold greedyCenters
    split
    · rfl
    · rename_i s h; rw [hfs_none] at h; cases h
  have hd_struct : d.steps = (risingAltSeq n).items ∧ d.ledger.centers = [] ∧ d.ledger.completed = [] ∧
      EndAtExtremes d := by
    unfold decompAtDepth0? at hd
    dsimp only at hd
    cases hcert : certifyStage .maxExt (carryNineRule CarryNineParams.default) 0 0 (risingAltSeq n).items
        (0 :: walkRow (carryNineRule CarryNineParams.default) 0 (risingAltSeq n).items [] 0) with
    | none => rw [hcert] at hd; cases hd
    | some L =>
      rw [hcert] at hd; simp only [Option.some.injEq] at hd; subst hd
      unfold certifyStage at hcert
      split at hcert
      · split at hcert
        · split at hcert
          · simp only [Option.some.injEq] at hcert; subst hcert
            refine ⟨rfl, ?_, ?_, ?_⟩
            · dsimp only
              simp [hwalk0, mkFinishedList, hgc_nil]
            · dsimp only
              simp [hwalk0, mkFinishedList]
            · intro i hi
              dsimp only [DirectedEndpoints.fromSeg, Seg.zigEnd]
              simp only [risingAltSeq, List.getElem_map, List.getElem_range, risingSeg]
              split <;> rfl
          · cases hcert
        · cases hcert
      · cases hcert
  refine ⟨d, hd, hd_struct.2.2.2, by rw [hd_struct.1]; simp [risingAltSeq], ?_⟩
  intro c
  have hrec_none : ∀ s u, d.recent s u = none := by
    intro s u; unfold Decomposition.recent; simp [hd_struct.2.1]
  have hcomp_nil : d.ledger.completed = [] := hd_struct.2.2.1
  have hf_false : ∀ side cut, firstPoint d judge side cut = false := by
    intro side cut; unfold firstPoint; simp [hcomp_nil]
  have hs_false : ∀ side cut, (secondStrength? d judge side cut).isSome = false := by
    intro side cut; unfold secondStrength?; simp [hf_false]
  have h3_false : ∀ side cut, thirdPoint d side cut = false := by
    intro side cut; unfold thirdPoint thirdGeometry
    by_cases hlt : cut < 2
    · simp [hlt]
    · simp [hlt, hrec_none]
  have hosc_false : ∀ side cut, oscillationPoint d side cut = false := by
    intro side cut; unfold oscillationPoint; simp [hrec_none]
  unfold hasSignalAt isPseudoThirdBuy isPseudoThirdSell
    isConfirmedOscillationBuy isConfirmedOscillationSell
    isOscillationBuy isOscillationSell
    isFirstBuy isFirstSell isSecondBuy isSecondSell
  simp [h3_false, hosc_false, hf_false, hs_false]

end

end ChanLab.Signal
