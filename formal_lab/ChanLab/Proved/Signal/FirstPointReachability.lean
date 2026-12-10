module

public import ChanLab.Proved.Signal.Certifier
public import ChanLab.Proved.Tower.BlockLengthBounds
public import Chan.Proofs.DirectionReadersReachability
public import Chan.Proofs.CanonicalTowerExistence
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.DirectionReadersDefs

/-!
# 猜想 11 第一问：主线 `firstPoint` 在三条现行规则与不同中枢口径下的可达性

本模块给出主线 `Chan.Defs.Signal.firstPoint` 在三条规则与深度 0 / 1 上的完整刻画：
1. `sameLevel0_depth0_firstPoint_false`：`sameLevelRule 0 sub` 深度 0 下任意持证分解均使
   `firstPoint = false`（因每块长度恰 3，容不下两不交中枢）。
2. `sameLevel0_depth1_firstPoint_false_main` 与 `noCap_firstPoint_false_main`：对接主线
   `sameLevel0_firstPoint_false`、`noCap_firstPoint_false` 与 `firstPointWith_main_eq`，
   确认 `sameLevelRule 0 sub`（深度 1）与 `noCapRule`（任意深度）下主线 `firstPoint` 恒假。
3. `carry_maxExt_depth0_firstPoint_false`：在默认九段规则 `R := carryNineRule CarryNineParams.default`
   与最大延伸口径 `.maxExt` 的深度 0 认证器下，对任意 `Zigzag P`、任意 `origin`、任意 `judge, side, cut`，
   每个完成块的末枢必止于块尾 `b.stop`，从而主线 `firstPoint` 恒为 `false`。
4. `carry_depth0_firstPoint_reachable_general`（反差定理）：若不限制块内中枢取最大延伸，
   在 `R` 深度 0 与规范切点行 `[0, 12]` 上，12 段折线 `[26, 40, 28, 38, 24, 25, 1, 7, 4, 6, 5, 26, 3]`
   存在合法 `StageLedger`（在途径二扩张块内截短后枢为 `[6, 10)`），使主线
   `firstPoint d ampStrengthNat .up 12 = true`。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.DirectionReadersDefs
open Chan.Proofs.DirectionReadersReachability ChanLab.Tower

universe u

public theorem extRun_ge_sub_of_window {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    {s j : Nat} {z : Center P} (hw : Center.window? xs s j = some z) :
    j - s ≤ extRun xs s := by
  have hinfo := ChanLab.Tower.window?_info hw
  have hcov : xs.extract s j = z.cover := hinfo.2.2.2.2
  have hjle : j ≤ xs.length := hinfo.2.2.2.1
  have hs3 : s + 3 ≤ j := by
    have hstop := hinfo.2.1
    have hst := hinfo.1
    simp only [Center.stop, Center.cover, List.length_cons] at hstop
    omega
  unfold extRun
  cases hdrop : xs.drop s with
  | nil =>
    have : (xs.extract s j).length = 0 := by simp [List.extract, hdrop]
    rw [hcov] at this; simp [Center.cover] at this
  | cons a t1 =>
    cases t1 with
    | nil =>
      have : (xs.extract s j).length ≤ 1 := by simp [List.extract, hdrop]
      rw [hcov] at this; simp [Center.cover] at this
    | cons b t2 =>
      cases t2 with
      | nil =>
        have : (xs.extract s j).length ≤ 2 := by simp [List.extract, hdrop]
        rw [hcov] at this; simp [Center.cover] at this
      | cons c tail =>
        have htk : xs.extract s j = a :: b :: c :: tail.take (j - s - 3) := by
          rw [List.extract_eq_take_drop, hdrop]
          have hsub : j - s = (j - s - 3) + 3 := by omega
          rw [hsub]; simp [List.take_succ_cons]
        rw [htk] at hcov
        simp only [Center.cover, List.cons.injEq] at hcov
        rcases hcov with ⟨rfl, rfl, rfl, hmore⟩
        have hseed : (seedBounds z.a z.b z.c).1 ≤ (seedBounds z.a z.b z.c).2 := z.seed
        dsimp only
        rw [dite_eq_left hseed]
        have hall : ∀ x ∈ tail.take (j - s - 3),
            decide (overlaps (⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, hseed⟩ : Bar P) x.range) = true := by
          intro x hx
          rw [hmore] at hx
          exact decide_eq_true (z.extension x hx)
        have hlen_tk : (tail.take (j - s - 3)).length = j - s - 3 := by
          have hdl : 3 + tail.length = xs.length - s := by
            have := congrArg List.length hdrop
            simp only [List.length_drop, List.length_cons] at this
            omega
          simp only [List.length_take]; omega
        have htw_ge : ∀ (p : Seg P → Bool) (l : List (Seg P)) (m : Nat),
            m ≤ l.length → (∀ x ∈ l.take m, p x = true) → m ≤ (l.takeWhile p).length := by
          intro p l
          induction l with
          | nil => intro m hm _; simp at hm; omega
          | cons y ys ih =>
            intro m hm hp
            cases m with
            | zero => exact Nat.zero_le _
            | succ m' =>
              have hpy : p y = true := hp y (by simp)
              simp only [List.takeWhile_cons, hpy, ↓reduceIte, List.length_cons]
              have ih' := ih m' (by simp at hm; omega) (fun x hx => hp x (by simp [hx]))
              omega
        have hlen_tail : j - s - 3 ≤ tail.length := by
          have hdl : 3 + tail.length = xs.length - s := by
            have := congrArg List.length hdrop
            simp only [List.length_drop, List.length_cons] at this
            omega
          omega
        have hge := htw_ge _ tail (j - s - 3) hlen_tail hall
        omega

public theorem extRun_eq_of_window_not_extends {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    {s j : Nat} {z : Center P} (hw : Center.window? xs s j = some z)
    {nxt : Seg P} (hnxt : xs[j]? = some nxt) (hnot : ¬ z.extendsWith nxt) :
    extRun xs s = j - s := by
  have hge := extRun_ge_sub_of_window hw
  have hinfo := ChanLab.Tower.window?_info hw
  have hcov : xs.extract s j = z.cover := hinfo.2.2.2.2
  have hjle : j ≤ xs.length := hinfo.2.2.2.1
  have hs3 : s + 3 ≤ j := by
    have hstop := hinfo.2.1
    have hst := hinfo.1
    simp only [Center.stop, Center.cover, List.length_cons] at hstop
    omega
  unfold extRun
  cases hdrop : xs.drop s with
  | nil =>
    have : (xs.extract s j).length = 0 := by simp [List.extract, hdrop]
    rw [hcov] at this; simp [Center.cover] at this
  | cons a t1 =>
    cases t1 with
    | nil =>
      have : (xs.extract s j).length ≤ 1 := by simp [List.extract, hdrop]
      rw [hcov] at this; simp [Center.cover] at this
    | cons b t2 =>
      cases t2 with
      | nil =>
        have : (xs.extract s j).length ≤ 2 := by simp [List.extract, hdrop]
        rw [hcov] at this; simp [Center.cover] at this
      | cons c tail =>
        have htk : xs.extract s j = a :: b :: c :: tail.take (j - s - 3) := by
          rw [List.extract_eq_take_drop, hdrop]
          have hsub : j - s = (j - s - 3) + 3 := by omega
          rw [hsub]; simp [List.take_succ_cons]
        rw [htk] at hcov
        simp only [Center.cover, List.cons.injEq] at hcov
        rcases hcov with ⟨rfl, rfl, rfl, _⟩
        have hseed : (seedBounds z.a z.b z.c).1 ≤ (seedBounds z.a z.b z.c).2 := z.seed
        dsimp only
        rw [dite_eq_left hseed]
        have htail_get : tail[j - s - 3]? = some nxt := by
          have h1 : (xs.drop s)[j - s]? = xs[j]? := by
            rw [List.getElem?_drop]; congr 1; omega
          rw [hdrop] at h1
          have hsub : j - s = (j - s - 3) + 3 := by omega
          rw [hsub] at h1
          simpa using h1.trans hnxt
        have htw_le : ∀ (p : Seg P → Bool) (l : List (Seg P)) (m : Nat) (x : Seg P),
            l[m]? = some x → p x = false → (l.takeWhile p).length ≤ m := by
          intro p l
          induction l with
          | nil => intro m x hm _; simp at hm
          | cons y ys ih =>
            intro m x hm hpx
            cases m with
            | zero =>
              simp at hm; subst hm
              simp [hpx]
            | succ m' =>
              simp at hm
              simp only [List.takeWhile_cons]
              split
              · simp only [List.length_cons]
                have := ih m' x hm hpx; omega
              · exact Nat.zero_le _
        have hfalse : decide (overlaps (⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, hseed⟩ : Bar P) nxt.range) = false := by
          exact decide_eq_false hnot
        have hle := htw_le (fun seg => decide (overlaps (⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, hseed⟩ : Bar P) seg.range))
          tail (j - s - 3) nxt htail_get hfalse
        have : j - s ≤ 3 + (tail.takeWhile (fun seg =>
            decide (overlaps (⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, hseed⟩ : Bar P) seg.range))).length := by
          unfold extRun at hge
          simp only [hdrop, hseed, ↓reduceDIte] at hge
          exact hge
        omega

public theorem firstSeedIn_eq_of_firstSeedFrom {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {pos hi s : Nat}
    (hf : firstSeedFrom (xs.take hi) pos = some s) (hhi : hi ≤ xs.length) :
    firstSeedIn xs pos hi = some s := by
  have hp := ChanLab.Tower.firstSeedFrom_props hf
  have hlen_tk : (xs.take hi).length = hi := by simp [List.length_take]; omega
  have hpos_le : pos ≤ s := hp.1
  have hs3 : s + 3 ≤ hi := by rw [hlen_tk] at hp; exact hp.2.1
  have hwin_eq : ∀ t, t + 3 ≤ hi →
      (Center.window? xs t (t + 3)).isSome = (Center.window? (xs.take hi) t (t + 3)).isSome := by
    intro t ht
    cases hw : Center.window? (xs.take hi) t (t + 3) with
    | some z =>
      have hw' := ChanLab.Tower.window?_of_take hw
      simp [hw']
    | none =>
      cases hw' : Center.window? xs t (t + 3) with
      | none => rfl
      | some z =>
        exfalso
        have hex : (xs.take hi).extract t (t + 3) = xs.extract t (t + 3) := by
          rw [List.extract_eq_take_drop, List.extract_eq_take_drop]
          apply List.ext_getElem
          · simp [List.length_take, List.length_drop]; omega
          · intro idx hi1 _
            simp only [List.length_take, List.length_drop] at hi1
            simp [List.getElem_take, List.getElem_drop]
        unfold Center.window? at hw hw'
        have hn1 : ¬ (t + 3 > (xs.take hi).length) := by rw [hlen_tk]; omega
        have hn2 : ¬ (t + 3 > xs.length) := by omega
        simp only [hn1, ↓reduceIte, hex] at hw
        simp only [hn2, ↓reduceIte] at hw'
        rw [hw] at hw'; cases hw'
  have hcs_s : CanSeedCenter xs s = true := by
    rw [← ChanLab.Tower.window3_isSome_iff_canSeed, hwin_eq s hs3]
    exact hp.2.2.1
  have hbefore : ∀ t, pos ≤ t → t < s → CanSeedCenter xs t = false := by
    intro t ht1 ht2
    rw [← ChanLab.Tower.window3_isSome_iff_canSeed, hwin_eq t (by omega)]
    exact hp.2.2.2 t ht1 ht2
  unfold firstSeedIn
  simp only [show pos + 3 ≤ hi by omega, ↓reduceIte]
  rw [List.find?_eq_some_iff_append]
  refine ⟨hcs_s, (List.range (s - pos)).map (pos + ·),
    (List.range (hi - 2 - (s + 1))).map ((s + 1) + ·), ?_, ?_⟩
  · apply List.ext_getElem
    · simp; omega
    · intro idx h1 h2
      simp only [List.length_map, List.length_range] at h1
      by_cases hlt : idx < s - pos
      · rw [List.getElem_append_left (by simp; omega)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_map, List.length_range]
        by_cases heq : idx = s - pos
        · subst heq; simp; omega
        · obtain ⟨m, hm⟩ : ∃ m, idx - (s - pos) = m + 1 := ⟨idx - (s - pos) - 1, by omega⟩
          simp only [hm, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
          omega
  · intro t ht
    rw [List.mem_map] at ht
    obtain ⟨k, hk, rfl⟩ := ht
    rw [List.mem_range] at hk
    have hf := hbefore (pos + k) (by omega) (by omega)
    simp [hf]

public theorem greedyCenters_maxExt_block_last_stop {P : Type u} [LinearOrder P]
    (zz : Zigzag P) {a b : Nat} (hb : b ≤ zz.toAltSeq.items.length)
    (hrank : ((carryNineRule CarryNineParams.default).rank 0 zz.toAltSeq.items [] a b).isSome = true) :
    let cs := greedyCenters .maxExt zz.toAltSeq.items a b
    cs.length ≤ 1 ∨ ∃ z1 z2, cs = [z1, z2] ∧ z2.stop = b := by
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
      have hsingle_of_win : ∀ (hw : (Center.window? xs seed b).isSome = true),
          (greedyCenters .maxExt xs a b).length ≤ 1 := by
        intro hw
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
        have hext := extRun_ge_sub_of_window hz
        have hstop : centerStop .maxExt xs seed b = b := by
          dsimp only [centerStop]; omega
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
        rw [hgc]; simp
      split at hcls_some
      · rename_i hcap
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
        split at hcls_some
        · simp at hcls_some
        · rename_i hne
          have hbeq : b = seed + 9 := by simpa using hne
          left
          exact hsingle_of_win (hbeq ▸ hcap.2)
      · split at hcls_some
        · rename_i hpb
          simp only [Bool.and_eq_true] at hpb
          have hetp := hpb.1
          unfold earlyTimingPullback at hetp
          rw [List.any_eq_true] at hetp
          obtain ⟨extra, hex_mem, hex_true⟩ := hetp
          cases hwz0 : Center.window? (xs.take b) seed (seed + 3 + extra) with
          | none => simp [hwz0] at hex_true
          | some z0 =>
            simp only [hwz0] at hex_true
            cases hdep : (z0.departureIndex? .up (xs.take b) <|> z0.departureIndex? .down (xs.take b)) with
            | none => simp [hdep] at hex_true
            | some k =>
              simp only [hdep, Option.bind_some] at hex_true
              cases hn : firstSeedFrom (xs.take b) (k + 1) with
              | none => simp [hn] at hex_true
              | some n =>
                simp only [hn, Option.any_some] at hex_true
                cases hwn : Center.window? (xs.take b) n b with
                | none => simp [hwn] at hex_true
                | some nxt =>
                  let zzb := zigzagTake zz b
                  have hitems : zzb.toAltSeq.items = xs.take b := rfl
                  have hdep_one : z0.departureIndex? .up zzb.toAltSeq.items = some k ∨
                      z0.departureIndex? .down zzb.toAltSeq.items = some k := by
                    rw [hitems]
                    cases hu : z0.departureIndex? .up (xs.take b) with
                    | some k' => simp [hu] at hdep; exact Or.inl (by rw [hdep])
                    | none => simp [hu] at hdep; exact Or.inr hdep
                  have hz0_stop_eq : z0.stop = seed + 3 + extra := (ChanLab.Tower.window?_info hwz0).2.1
                  have hdep_info : k = z0.stop - 1 ∧ ∃ back, (xs.take b)[k + 1]? = some back ∧ ¬ z0.extendsWith back := by
                    rcases hdep_one with hdu | hdd
                    · have h1 := ChanLab.Tower.zigzag_departureIndex?_eq_stop_sub_one zzb (by rw [hitems]; exact hwz0) hdu
                      have hth := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z0 .up zzb.toAltSeq.items k).mp hdu
                      have hsh : z0.thirdShapeAt .up zzb.toAltSeq.items k = true := by
                        unfold Center.thirdAt at hth
                        simp only [Bool.and_eq_true, beq_iff_eq] at hth
                        exact (List.find?_eq_some_iff_append.mp hth.2).1
                      unfold Center.thirdShapeAt at hsh
                      simp only [Bool.and_eq_true] at hsh
                      cases hlv : zzb.toAltSeq.items[k]? with
                      | none => simp [hlv] at hsh
                      | some lv =>
                        cases hbk : zzb.toAltSeq.items[k + 1]? with
                        | none => simp [hlv, hbk] at hsh
                        | some bk =>
                          simp only [hlv, hbk, Bool.and_eq_true, decide_eq_true_eq] at hsh
                          have hnot : ¬ z0.extendsWith bk := by
                            unfold Center.extendsWith overlaps
                            have hlu : z0.core.hi < bk.range.lo := hsh.2.2.2.2
                            have := z0.core.ordered
                            have := bk.range.ordered
                            exact not_le_of_gt (lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hlu (le_max_right _ _)))
                          exact ⟨h1.1, bk, hbk, hnot⟩
                    · have h1 := ChanLab.Tower.zigzag_departureIndex?_eq_stop_sub_one zzb (by rw [hitems]; exact hwz0) hdd
                      have hth := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z0 .down zzb.toAltSeq.items k).mp hdd
                      have hsh : z0.thirdShapeAt .down zzb.toAltSeq.items k = true := by
                        unfold Center.thirdAt at hth
                        simp only [Bool.and_eq_true, beq_iff_eq] at hth
                        exact (List.find?_eq_some_iff_append.mp hth.2).1
                      unfold Center.thirdShapeAt at hsh
                      simp only [Bool.and_eq_true] at hsh
                      cases hlv : zzb.toAltSeq.items[k]? with
                      | none => simp [hlv] at hsh
                      | some lv =>
                        cases hbk : zzb.toAltSeq.items[k + 1]? with
                        | none => simp [hlv, hbk] at hsh
                        | some bk =>
                          simp only [hlv, hbk, Bool.and_eq_true, decide_eq_true_eq] at hsh
                          have hnot : ¬ z0.extendsWith bk := by
                            unfold Center.extendsWith overlaps
                            have hld : bk.range.hi < z0.core.lo := hsh.2.2.2.2
                            have := z0.core.ordered
                            have := bk.range.ordered
                            exact not_le_of_gt (lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le hld (le_max_left _ _)))
                          exact ⟨h1.1, bk, hbk, hnot⟩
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
                  have hn_props := ChanLab.Tower.firstSeedFrom_props hn
                  have hnxt_stop : nxt.stop = b := (ChanLab.Tower.window?_info hwn_xs).2.1
                  right
                  refine ⟨z0, nxt, ?_, hnxt_stop⟩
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
        · split at hcls_some
          · simp at hcls_some
          · dsimp only [CarryNineParams.default] at hcls_some
            cases hw : Center.window? xs seed b with
            | none => simp [hw] at hcls_some
            | some z =>
              left
              exact hsingle_of_win (by simp [hw])

@[expose] public section

/-- 12 段折线 `[26, 40, 28, 38, 24, 25, 1, 7, 4, 6, 5, 26, 3]`，用于在 `R` 深度 0 与规范切点行 `[0, 12]`
上构造使主线 `firstPoint` 为真的合法 `StageLedger`（通过截短途径二扩张块的后枢实现）。 -/
def carryFirstBuyWitness12 : Zigzag Nat :=
  ⟨⟨Chan.Proofs.CanonicalTower.prices [26, 40, 28, 38, 24, 25, 1, 7, 4, 6, 5, 26, 3],
    by decide +kernel⟩, by decide +kernel⟩

/-- 在 `carryFirstBuyWitness12` 上，对规范块 `[0, 12)` 选 `z1 = [0, 4)` 与截短后枢 `c1 = [6, 10)`
构造合法 `Decomposition Nat`（规则 `R`、深度 0、切点 `[0, 12]`、`origin = 12`）。 -/
def carryFirstBuyDecomp12 : Decomposition Nat :=
  let r : BlockRule.{0} := carryNineRule CarryNineParams.default
  let xs := carryFirstBuyWitness12.toAltSeq.items
  let z1 := (Center.window? xs 0 4).get (by decide +kernel)
  let c1 := (Center.window? xs 6 10).get (by decide +kernel)
  let b : Finished xs :=
    ⟨0, 12, by decide +kernel, [z1, c1], by decide +kernel, by decide +kernel, by decide +kernel⟩
  let L : StageLedger r 0 xs [0, 12] :=
    { validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg xs[i.val]
      legal := by decide +kernel
      completed := [b]
      aligned := rfl
      centers := [z1, c1]
      chronological := by decide +kernel
      actual := by decide +kernel
      respectsCuts := by decide +kernel
      accounts := by decide +kernel
      origin := 12
      originBounded := by decide +kernel }
  ⟨0, r, xs, [0, 12], L, fun i => xs[i]?.map Seg.dir, fun _ _ => rfl⟩

end

public section

/-- `sameLevelRule 0 sub` 深度 0 下主线 `firstPoint` 恒假（任意宇宙线序价格、任意子规则、任意持证分解）：
每块长度恰为 3，无法容纳两个时间不交的中枢，故 `classifyTrend` 永不为趋势。 -/
theorem sameLevel0_depth0_firstPoint_false {P : Type u} [LinearOrder P] (sub : BlockRule.{u})
    (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (hrule : d.rule = sameLevelRule 0 sub) (hd : d.depth = 0) :
    firstPoint d judge side cut = false := by
  unfold firstPoint
  rw [Bool.and_eq_false_iff]; right
  rw [List.any_eq_false]
  intro b hb
  have hlen : b.stop = b.first + 3 := by
    have hmem : (b.first, b.stop) ∈ d.marks.zip d.marks.tail := by
      rw [← d.ledger.aligned]; exact List.mem_map_of_mem hb
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
    have hleg := d.ledger.legal (((d.marks.zip d.marks.tail).zipIdx)[k]'(by rw [List.length_zipIdx]; exact hk))
      (List.getElem_mem _)
    simp only [List.getElem_zipIdx, hget, hrule, hd, sameLevelRule, Nat.lt_irrefl, ↓reduceIte,
      beq_self_eq_true, Bool.true_and] at hleg
    by_cases heq : b.stop = b.first + 3
    · exact heq
    · simp [heq] at hleg
  cases hcs : b.centers with
  | nil => simp [classifyTrend, hcs]
  | cons c1 rest =>
    cases rest with
    | nil => cases side <;> simp [classifyTrend, hcs]
    | cons c2 rest2 =>
      exfalso
      have hc1 := b.inside c1 (by simp [hcs])
      have hc2 := b.inside c2 (by simp [hcs])
      have hord := (List.pairwise_cons.mp (hcs ▸ b.ordered)).1 c2 (by simp)
      have hsz1 : c1.start + 3 ≤ c1.stop := by simp [Center.stop, Center.cover]
      have hsz2 : c2.start + 3 ≤ c2.stop := by simp [Center.stop, Center.cover]
      omega

/-- `sameLevelRule 0 sub` 深度 1 下主线 `firstPoint` 恒假（对接主线 `sameLevel0_firstPoint_false`）。 -/
theorem sameLevel0_depth1_firstPoint_false_main {P : Type u} [LinearOrder P] (sub : BlockRule.{u})
    (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (hrule : d.rule = sameLevelRule 0 sub) (hd : d.depth = 1) :
    firstPoint d judge side cut = false := by
  rw [← firstPointWith_main_eq]
  exact sameLevel0_firstPoint_false sub readClose readOpen d judge side cut hrule hd

/-- `noCapRule` 任意深度下主线 `firstPoint` 恒假（宇宙 0，对接主线 `noCap_firstPoint_false`）。 -/
theorem noCap_firstPoint_false_main {P : Type} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (hrule : d.rule = noCapRule) :
    firstPoint d judge side cut = false := by
  rw [← firstPointWith_main_eq]
  exact noCap_firstPoint_false readClose readOpen d judge side cut hrule

/-- 默认九段规则 `R` 在 `.maxExt` 中枢口径认证器下，深度 0 上主线 `firstPoint` 对任意 `Zigzag P` 恒假：
每个完成块在 `.maxExt` 口径下要么仅 1 个中枢，要么恰 2 个中枢且末枢止于 `b.stop = cut`，
从而均不能通过 `firstPoint` 的 `z :: prev :: _` 与 `z.stop < cut` 门。 -/
theorem carry_maxExt_depth0_firstPoint_false {P : Type u} [LinearOrder P]
    (zz : Zigzag P) (origin : Nat) (d : Decomposition P)
    (hd : decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) origin zz.toAltSeq.items = some d)
    (judge : StrengthJudge P) (side : Dir) (cut : Nat) :
    firstPoint d judge side cut = false := by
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
    · rename_i hOrg
      split at hcert
      · rename_i hValid
        split at hcert
        · rename_i hLegal
          simp only [Option.some.injEq] at hcert
          subst hcert
          unfold firstPoint
          rw [Bool.and_eq_false_iff]; right
          rw [List.any_eq_false]
          intro b hb
          dsimp only at hb ⊢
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
          obtain ⟨hpair, hcs_eq⟩ := hmem_fin _ _ b hb
          obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hpair
          set marks := 0 :: walkRow (carryNineRule CarryNineParams.default) 0 zz.toAltSeq.items [] 0
          have hleg_k := hLegal (((marks.zip marks.tail).zipIdx)[k]'(by rw [List.length_zipIdx]; exact hk))
            (List.getElem_mem _)
          simp only [List.getElem_zipIdx] at hleg_k
          rw [hget] at hleg_k
          have hrank_nil : ((carryNineRule CarryNineParams.default).rank 0 zz.toAltSeq.items [] b.first b.stop).isSome = true := by
            exact hleg_k
          have hstruct := greedyCenters_maxExt_block_last_stop zz b.bounded.2 hrank_nil
          rw [← hcs_eq] at hstruct
          rcases hstruct with hlen1 | ⟨z1, z2, hcs2, hz2stop⟩
          · cases hcs : b.centers with
            | nil => simp [classifyTrend, hcs]
            | cons c1 rest =>
              cases rest with
              | nil => cases side <;> simp [classifyTrend, hcs]
              | cons c2 rest2 => simp [hcs] at hlen1
          · by_cases hbc : b.stop = cut
            · rw [hcs2]
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
              have hnotlt : ¬ (z2.stop < cut) := by omega
              intro hboth
              rw [Bool.and_eq_true] at hboth
              have h2 := hboth.2
              split at h2
              · rename_i z prev _ _ _ _ _ _ heq _ _
                cases heq
                simp [hnotlt] at h2
              · cases h2
            · simp [hbc]
        · cases hcert
      · cases hcert
    · cases hcert

/-- 反差定理（`R` 一般账本下主线 `firstPoint` 可达）：在 `carryFirstBuyWitness12` 的规范切点行
`[0, 12]` 上，`carryFirstBuyDecomp12` 是合法的深度 0 `Decomposition Nat`，且满足
`walkRow R 0 xs [] 0 = [12]` 与 `firstPoint carryFirstBuyDecomp12 ampStrengthNat .up 12 = true`。 -/
theorem carry_depth0_firstPoint_reachable_general :
    walkRow (carryNineRule CarryNineParams.default) 0 carryFirstBuyWitness12.toAltSeq.items [] 0 = [12] ∧
    carryFirstBuyDecomp12.marks = 0 :: walkRow (carryNineRule CarryNineParams.default) 0 carryFirstBuyWitness12.toAltSeq.items [] 0 ∧
    firstPoint carryFirstBuyDecomp12 ampStrengthNat .up 12 = true := by
  decide +kernel

end

end ChanLab.Signal
