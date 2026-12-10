module

public import ChanLab.Proved.TrendType.Upper
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.OrderIntervals

/-!
# 规范已确认行到原子块列的投影（#2634 走势类型层投影）

`SettledRowAtomicProjectionZigzag` 接受共端交替折线 `Zigzag`，与 `SettledRowAtomicProjection`
量化同一输入、给出同一投影证书。在该输入上，默认九段规则的
规范已确认行 `settledConfirmedRow 0` 的每个块逐一投影为原子块，普通单枢块（含九段封顶块）给一个
原子块，途径二双枢块拆成前后两个原子块，原子块中枢列与各块 `.maxExt` 中枢列的拼接逐位相等。

证明分三步：
1. `greedyCenters_maxExt_carry_tight`：合法块的 `.maxExt` 中枢列要么恰为一个贴尾中枢，要么恰为
   两个扩张中枢且后枢贴尾（`greedyCenters_maxExt_carry_structure` 的加强版）。
2. `singleBlock_projection` 与 `pairBlock_projection`：两类块各自投影为相邻原子块，中枢不漏、
   不改序，`tightStop` 与 `accounted` 由 `mkFinished` 的覆盖证据给出。
3. `winnerChain_projection`：沿切点行每步都是唯一占优块尾（`WinnerChain`），逐块拼接。
   `settledConfirmedWalk_winnerChain` 与 `walkRow_winnerChain` 说明已确认行与完整规范行都满足它。

组合定理 `settledRow_mergeTrendTypes_isClassifiedChain` 把投影接上
`mergeTrendTypes_isClassifiedChain`，得到已确认前缀上的分解。层深参数 `k` 不取消对当前段列的
`Zigzag` 前提：要把定理用于实际塔的粗化层，须先证明该层输入仍是共端交替折线。
-/

namespace ChanLab.TrendType

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.TrendTypeBasics Chan.Proofs.InterfaceLaws
open Chan.Proofs.OrderIntervals ChanLab.Tower ChanLab.Signal

universe u

@[expose] public section

/-- 共端交替折线上规范已确认行的原子块投影。与
`SettledRowAtomicProjection` 定义相等：右端中枢列逐位等于原规范行各块 `.maxExt` 中枢列的拼接。 -/
def SettledRowAtomicProjectionZigzag : Prop :=
  ∀ (zz : Zigzag Nat),
    let xs := zz.toAltSeq.items
    let cuts := settledConfirmedRow 0 xs
    let n := cuts.getLastD 0
    cuts ≠ [] →
    ∃ abs : List (AtomicBlock (xs.take n)),
      abs ≠ [] ∧
      abs.head?.map AtomicBlock.first = some 0 ∧
      abs.getLast?.map AtomicBlock.stop = some n ∧
      abs.IsChain (fun a b => a.stop = b.first) ∧
      abs.map AtomicBlock.center =
        (boundsOfCuts cuts).flatMap fun (a, b) => greedyCenters .maxExt xs a b

/-- 切点行逐步合法：从起点 `i` 与既往切点 `past` 出发，每个切点都是当前起点的唯一占优块尾。 -/
def WinnerChain {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) :
    List Nat → Nat → List Nat → Prop
  | _, _, [] => True
  | past, i, j :: js => winners r k xs past i = [j] ∧ WinnerChain r k xs (i :: past) j js

end

public section

/-- 贴尾结构引理（`greedyCenters_maxExt_carry_structure` 的加强版，证明沿用其分情形）：
在共端折线上，默认九段规则任一合法块 `[a, b)` 的 `.maxExt` 中枢列要么恰为一个贴尾中枢，
要么恰为两个扩张中枢且后枢贴尾。原引理只给出前一情形的 `length ≤ 1`，这里补上非空与贴尾：
单枢情形的两个来源（九段封顶与普通块）都由 `Center.window? xs seed b = some z` 给出，
窗口止点即块尾。 -/
theorem greedyCenters_maxExt_carry_tight {P : Type u} [LinearOrder P]
    (zz : Zigzag P) {k a b : Nat} {past : List Nat} (hb : b ≤ zz.toAltSeq.items.length)
    (hrank : ((carryNineRule CarryNineParams.default).rank k zz.toAltSeq.items past a b).isSome = true) :
    let cs := greedyCenters .maxExt zz.toAltSeq.items a b
    (∃ z, cs = [z] ∧ z.stop = b) ∨ ∃ z1 z2, cs = [z1, z2] ∧ expandsWith z1 z2 = true ∧ z2.stop = b := by
  let xs := zz.toAltSeq.items
  have hcls_some : (carryClass CarryNineParams.default xs past a b).isSome = true := by
    change (carryScore CarryNineParams.default xs past a b).isSome = true at hrank
    unfold carryScore at hrank
    cases hc : carryClass CarryNineParams.default xs past a b <;> simp [hc] at hrank ⊢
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
            obtain ⟨m, hm, rfl⟩ := ht
            rw [List.mem_range] at hm
            rw [hwin_eq (a + m) (by omega), hsp.2.2.2 (a + m) (by omega) (by omega)]
            rfl
        exact firstSeedIn_eq_of_firstSeedFrom hf_tk hb
      have hsingle_of_win : ∀ (hw : (Center.window? xs seed b).isSome = true),
          ∃ z, greedyCenters .maxExt xs a b = [z] ∧ z.stop = b := by
        intro hw
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hw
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
        exact ⟨z, hgc, (ChanLab.Tower.window?_info hz).2.1⟩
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
          obtain ⟨extra, _, hex_true⟩ := hetp
          cases hwz0 : Center.window? (xs.take b) seed (seed + 3 + extra) with
          | none => simp [hwz0] at hex_true
          | some z0 =>
            simp only [hwz0] at hex_true
            cases hdep : (z0.departureIndex? .up (xs.take b) <|> z0.departureIndex? .down (xs.take b)) with
            | none => simp [hdep] at hex_true
            | some k' =>
              simp only [hdep, Option.bind_some] at hex_true
              cases hn : firstSeedFrom (xs.take b) (k' + 1) with
              | none => simp [hn] at hex_true
              | some n =>
                simp only [hn, Option.any_some] at hex_true
                cases hwn : Center.window? (xs.take b) n b with
                | none => simp [hwn] at hex_true
                | some nxt =>
                  simp only [hwn, Option.any_some, Bool.and_eq_true] at hex_true
                  have hexp_eq : expandsWith z0 nxt = true := hex_true.2
                  let zzb := zigzagTake zz b
                  have hitems : zzb.toAltSeq.items = xs.take b := rfl
                  have hdep_one : z0.departureIndex? .up zzb.toAltSeq.items = some k' ∨
                      z0.departureIndex? .down zzb.toAltSeq.items = some k' := by
                    rw [hitems]
                    cases hu : z0.departureIndex? .up (xs.take b) with
                    | some k'' => simp [hu] at hdep; exact Or.inl (by rw [hdep])
                    | none => simp [hu] at hdep; exact Or.inr hdep
                  have hz0_stop_eq : z0.stop = seed + 3 + extra := (ChanLab.Tower.window?_info hwz0).2.1
                  have hdep_info : k' = z0.stop - 1 ∧ ∃ back, (xs.take b)[k' + 1]? = some back ∧ ¬ z0.extendsWith back := by
                    rcases hdep_one with hdu | hdd
                    · have h1 := ChanLab.Tower.zigzag_departureIndex?_eq_stop_sub_one zzb (by rw [hitems]; exact hwz0) hdu
                      have hth := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z0 .up zzb.toAltSeq.items k').mp hdu
                      have hsh : z0.thirdShapeAt .up zzb.toAltSeq.items k' = true := by
                        unfold Center.thirdAt at hth
                        simp only [Bool.and_eq_true, beq_iff_eq] at hth
                        exact (List.find?_eq_some_iff_append.mp hth.2).1
                      unfold Center.thirdShapeAt at hsh
                      simp only [Bool.and_eq_true] at hsh
                      cases hlv : zzb.toAltSeq.items[k']? with
                      | none => simp [hlv] at hsh
                      | some lv =>
                        cases hbk : zzb.toAltSeq.items[k' + 1]? with
                        | none => simp [hlv, hbk] at hsh
                        | some bk =>
                          simp only [hlv, hbk, Bool.and_eq_true, decide_eq_true_eq] at hsh
                          have hnot : ¬ z0.extendsWith bk := by
                            unfold Center.extendsWith overlaps
                            have hlu : z0.core.hi < bk.range.lo := hsh.2.2.2.2
                            exact not_le_of_gt (lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le hlu (le_max_right _ _)))
                          exact ⟨h1.1, bk, hbk, hnot⟩
                    · have h1 := ChanLab.Tower.zigzag_departureIndex?_eq_stop_sub_one zzb (by rw [hitems]; exact hwz0) hdd
                      have hth := (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z0 .down zzb.toAltSeq.items k').mp hdd
                      have hsh : z0.thirdShapeAt .down zzb.toAltSeq.items k' = true := by
                        unfold Center.thirdAt at hth
                        simp only [Bool.and_eq_true, beq_iff_eq] at hth
                        exact (List.find?_eq_some_iff_append.mp hth.2).1
                      unfold Center.thirdShapeAt at hsh
                      simp only [Bool.and_eq_true] at hsh
                      cases hlv : zzb.toAltSeq.items[k']? with
                      | none => simp [hlv] at hsh
                      | some lv =>
                        cases hbk : zzb.toAltSeq.items[k' + 1]? with
                        | none => simp [hlv, hbk] at hsh
                        | some bk =>
                          simp only [hlv, hbk, Bool.and_eq_true, decide_eq_true_eq] at hsh
                          have hnot : ¬ z0.extendsWith bk := by
                            unfold Center.extendsWith overlaps
                            have hld : bk.range.hi < z0.core.lo := hsh.2.2.2.2
                            exact not_le_of_gt (lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le hld (le_max_left _ _)))
                          exact ⟨h1.1, bk, hbk, hnot⟩
                  obtain ⟨hk_eq, back, hback_tk, hnot_ext⟩ := hdep_info
                  have hkz0 : k' + 1 = z0.stop := by omega
                  have hback_lt : k' + 1 < b := by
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
                  have hstop1 : centerStop .maxExt xs seed b = k' + 1 := by dsimp only [centerStop]; omega
                  have hfs_n : firstSeedIn xs (k' + 1) b = some n :=
                    firstSeedIn_eq_of_firstSeedFrom hn hb
                  have hwn_xs : Center.window? xs n b = some nxt :=
                    ChanLab.Tower.window?_of_take hwn
                  have hext2 : b - n ≤ extRun xs n := extRun_ge_sub_of_window hwn_xs
                  have hstop2 : centerStop .maxExt xs n b = b := by dsimp only [centerStop]; omega
                  have hnxt_stop : nxt.stop = b := (ChanLab.Tower.window?_info hwn_xs).2.1
                  right
                  refine ⟨z0, nxt, ?_, hexp_eq, hnxt_stop⟩
                  have htail : greedyCenters .maxExt xs b b = [] := by
                    unfold greedyCenters
                    have hnone : firstSeedIn xs b b = none := by unfold firstSeedIn; simp
                    split
                    · rfl
                    · rename_i s h; rw [hnone] at h; cases h
                  have hgc2 : greedyCenters .maxExt xs (k' + 1) b = [nxt] := by
                    unfold greedyCenters
                    split
                    · rename_i h; rw [hfs_n] at h; cases h
                    · rename_i s h
                      rw [hfs_n] at h; cases h
                      dsimp only
                      rw [hstop2, hwn_xs]
                      dsimp only
                      simp only [hback_lt, ↓reduceDIte, htail]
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
/-- 扩展已确认行走的每一步都是唯一占优块尾。 -/
theorem settledConfirmedWalk_winnerChain {P : Type u} [LinearOrder P] (k : Nat)
    (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    WinnerChain (carryNineRule CarryNineParams.default) k xs past i
      (settledConfirmedWalk k xs past i) := by
  rw [settledConfirmedWalk]
  split
  · next j hj =>
    obtain ⟨_, hm⟩ := winner_mem _ k xs hj
    obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
    have hdec : xs.length - j < xs.length - i := by omega
    split
    · exact ⟨hj, settledConfirmedWalk_winnerChain k xs (i :: past) j⟩
    · trivial
  · trivial
termination_by xs.length - i

/-- 完整规范行（`walkRow`）的每一步都是唯一占优块尾。 -/
theorem walkRow_winnerChain {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (k : Nat)
    (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    WinnerChain r k xs past i (walkRow r k xs past i) := by
  rw [walkRow]
  split
  · next j hj =>
    obtain ⟨_, hm⟩ := winner_mem r k xs hj
    obtain ⟨hij, hjlen, _⟩ := mem_ends r k xs hm
    have hdec : xs.length - j < xs.length - i := by omega
    exact ⟨hj, walkRow_winnerChain r k xs (i :: past) j⟩
  · trivial
termination_by xs.length - i

/-- 合法切点行的首切点不超过末切点，末切点不超过段数。 -/
theorem WinnerChain.head_le_last {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {k : Nat}
    {xs : List (Seg P)} :
    ∀ (cs : List Nat) {past : List Nat} {i b : Nat}, WinnerChain r k xs past i (b :: cs) →
      i < b ∧ b ≤ (b :: cs).getLast (List.cons_ne_nil _ _) ∧
        (b :: cs).getLast (List.cons_ne_nil _ _) ≤ xs.length
  | [], _, _, _, h => by
    obtain ⟨_, hm⟩ := winner_mem r k xs h.1
    obtain ⟨hib, hlen, _⟩ := mem_ends r k xs hm
    exact ⟨hib, le_rfl, hlen⟩
  | c :: cs, _, _, _, h => by
    obtain ⟨_, hm⟩ := winner_mem r k xs h.1
    obtain ⟨hib, _, _⟩ := mem_ends r k xs hm
    have ih := WinnerChain.head_le_last cs h.2
    rw [List.getLast_cons_cons]
    exact ⟨hib, by omega, ih.2.2⟩

/-- 普通单枢块（含九段封顶块）的投影：一个原子块，中枢即该块唯一的贴尾中枢。 -/
theorem singleBlock_projection {P : Type u} [LinearOrder P] {xs : List (Seg P)} {N a b : Nat}
    (hab : a < b ∧ b ≤ xs.length) (hbN : b ≤ N) (hN : N ≤ xs.length)
    {z : Center P} (hcs : greedyCenters .maxExt xs a b = [z]) (hzs : z.stop = b) :
    ∃ l : List (AtomicBlock (xs.take N)), l ≠ [] ∧
      l.head?.map AtomicBlock.first = some a ∧
      l.getLast?.map AtomicBlock.stop = some b ∧
      l.IsChain (fun u v => u.stop = v.first) ∧
      l.map AtomicBlock.center = greedyCenters .maxExt xs a b := by
  let fin := mkFinished .maxExt xs a b hab
  have hfin_cs : fin.centers = [z] := hcs
  have hzin : a ≤ z.start ∧ z.stop ≤ b ∧ xs.extract z.start z.stop = z.cover :=
    fin.inside z (by rw [hfin_cs]; exact List.mem_cons_self)
  let blk : AtomicBlock xs := ⟨a, b, hab, z, hzin, hzs, by
    intro i hi hfi hi3 hseed
    have hacc := fin.accounted i hi hfi hi3 hseed
    rw [hfin_cs] at hacc
    simpa using hacc⟩
  refine ⟨[blk.restrictTake hbN hN], List.cons_ne_nil _ _, rfl, rfl,
    List.isChain_singleton _, ?_⟩
  rw [hcs]
  rfl

/-- 途径二双枢块的投影：拆成 `[a, z1.stop)` 持前枢与 `[z1.stop, b)` 持后枢两个相邻原子块，
中枢列恰为该块 `.maxExt` 中枢列 `[z1, z2]`。 -/
theorem pairBlock_projection {P : Type u} [LinearOrder P] {xs : List (Seg P)} {N a b : Nat}
    (hab : a < b ∧ b ≤ xs.length) (hbN : b ≤ N) (hN : N ≤ xs.length)
    {z1 z2 : Center P} (hcs : greedyCenters .maxExt xs a b = [z1, z2]) (hz2stop : z2.stop = b) :
    ∃ l : List (AtomicBlock (xs.take N)), l ≠ [] ∧
      l.head?.map AtomicBlock.first = some a ∧
      l.getLast?.map AtomicBlock.stop = some b ∧
      l.IsChain (fun u v => u.stop = v.first) ∧
      l.map AtomicBlock.center = greedyCenters .maxExt xs a b := by
  let fin := mkFinished .maxExt xs a b hab
  have hfin_cs : fin.centers = [z1, z2] := hcs
  have hz1in : a ≤ z1.start ∧ z1.stop ≤ b ∧ xs.extract z1.start z1.stop = z1.cover :=
    fin.inside z1 (by rw [hfin_cs]; exact List.mem_cons_self)
  have hz2in : a ≤ z2.start ∧ z2.stop ≤ b ∧ xs.extract z2.start z2.stop = z2.cover :=
    fin.inside z2 (by rw [hfin_cs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hord : z1.stop ≤ z2.start := by
    have hp := fin.ordered
    rw [hfin_cs, List.pairwise_cons] at hp
    exact hp.1 z2 List.mem_cons_self
  have hz1len : z1.start + 3 ≤ z1.stop := by simp [Center.stop, Center.cover]
  have hz2len : z2.start + 3 ≤ z2.stop := by simp [Center.stop, Center.cover]
  let b1 : AtomicBlock xs := ⟨a, z1.stop, ⟨by omega, by omega⟩, z1, ⟨hz1in.1, le_rfl, hz1in.2.2⟩,
    rfl, by
      intro i hi hfi hi3 hseed
      have hilt : i < z1.stop := List.mem_range.mp hi
      have hacc := fin.accounted i (List.mem_range.mpr (by change i < b; omega))
        (by change a ≤ i; exact hfi) (by change i + 3 ≤ b; omega) hseed
      rw [hfin_cs] at hacc
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        decide_eq_true_eq] at hacc
      rcases hacc with h1 | h2
      · exact decide_eq_true h1
      · omega⟩
  let b2 : AtomicBlock xs := ⟨z1.stop, b, ⟨by omega, hab.2⟩, z2, ⟨hord, hz2in.2.1, hz2in.2.2⟩,
    hz2stop, by
      intro i hi hfi hi3 hseed
      have hilt : i < b := List.mem_range.mp hi
      have hacc := fin.accounted i (List.mem_range.mpr (by change i < b; exact hilt))
        (by change a ≤ i; omega) (by change i + 3 ≤ b; exact hi3) hseed
      rw [hfin_cs] at hacc
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
        decide_eq_true_eq] at hacc
      rcases hacc with h1 | h2
      · omega
      · exact decide_eq_true h2⟩
  have hb1N : b1.stop ≤ N := by change z1.stop ≤ N; omega
  refine ⟨[b1.restrictTake hb1N hN, b2.restrictTake hbN hN], List.cons_ne_nil _ _, rfl, rfl,
    List.isChain_cons_cons.mpr ⟨rfl, List.isChain_singleton _⟩, ?_⟩
  rw [hcs]
  rfl

/-- 合法块的逐块投影：由贴尾结构引理分两类调用。 -/
theorem legalBlock_projection {P : Type u} [LinearOrder P] (zz : Zigzag P) {k N a b : Nat}
    {past : List Nat} (hab : a < b ∧ b ≤ zz.toAltSeq.items.length) (hbN : b ≤ N)
    (hN : N ≤ zz.toAltSeq.items.length)
    (hrank : ((carryNineRule CarryNineParams.default).rank k zz.toAltSeq.items past a b).isSome = true) :
    ∃ l : List (AtomicBlock (zz.toAltSeq.items.take N)), l ≠ [] ∧
      l.head?.map AtomicBlock.first = some a ∧
      l.getLast?.map AtomicBlock.stop = some b ∧
      l.IsChain (fun u v => u.stop = v.first) ∧
      l.map AtomicBlock.center = greedyCenters .maxExt zz.toAltSeq.items a b := by
  rcases greedyCenters_maxExt_carry_tight zz hab.2 hrank with ⟨z, hcs, hzs⟩ | ⟨z1, z2, hcs, _, hz2⟩
  · exact singleBlock_projection hab hbN hN hcs hzs
  · exact pairBlock_projection hab hbN hN hcs hz2

/-- 沿合法切点行逐块拼接投影。 -/
theorem winnerChain_projection {P : Type u} [LinearOrder P] (zz : Zigzag P) (k N : Nat)
    (hN : N ≤ zz.toAltSeq.items.length) :
    ∀ (cs past : List Nat) (a b : Nat),
      WinnerChain (carryNineRule CarryNineParams.default) k zz.toAltSeq.items past a (b :: cs) →
      (b :: cs).getLast (List.cons_ne_nil _ _) ≤ N →
      ∃ l : List (AtomicBlock (zz.toAltSeq.items.take N)), l ≠ [] ∧
        l.head?.map AtomicBlock.first = some a ∧
        l.getLast?.map AtomicBlock.stop = some ((b :: cs).getLast (List.cons_ne_nil _ _)) ∧
        l.IsChain (fun u v => u.stop = v.first) ∧
        l.map AtomicBlock.center =
          (boundsOfCuts.go a b cs).flatMap fun (p, q) => greedyCenters .maxExt zz.toAltSeq.items p q
  | [], past, a, b, h, hlast => by
    obtain ⟨_, hm⟩ := winner_mem _ k _ h.1
    obtain ⟨hab, hblen, hr⟩ := mem_ends _ k _ hm
    have hrank : ((carryNineRule CarryNineParams.default).rank k zz.toAltSeq.items past a b).isSome
        = true := by rw [hr]; rfl
    obtain ⟨l, hne, hhd, hlt, hch, hcen⟩ := legalBlock_projection zz ⟨hab, hblen⟩ hlast hN hrank
    refine ⟨l, hne, hhd, hlt, hch, ?_⟩
    rw [hcen]
    simp [boundsOfCuts.go]
  | c :: cs, past, a, b, h, hlast => by
    obtain ⟨_, hm⟩ := winner_mem _ k _ h.1
    obtain ⟨hab, hblen, hr⟩ := mem_ends _ k _ hm
    have hrank : ((carryNineRule CarryNineParams.default).rank k zz.toAltSeq.items past a b).isSome
        = true := by rw [hr]; rfl
    have hrest := WinnerChain.head_le_last cs h.2
    rw [List.getLast_cons_cons] at hlast
    have hbN : b ≤ N := by omega
    obtain ⟨l1, hne1, hhd1, hlt1, hch1, hcen1⟩ := legalBlock_projection zz ⟨hab, hblen⟩ hbN hN hrank
    obtain ⟨l2, hne2, hhd2, hlt2, hch2, hcen2⟩ :=
      winnerChain_projection zz k N hN cs (a :: past) b c h.2 hlast
    refine ⟨l1 ++ l2, List.append_ne_nil_of_left_ne_nil hne1 _, ?_, ?_, ?_, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hne1]; exact hhd1
    · rw [List.getLast?_append_of_ne_nil _ hne2, List.getLast_cons_cons]; exact hlt2
    · refine List.isChain_append.mpr ⟨hch1, hch2, ?_⟩
      intro x hx y hy
      have hx' : l1.getLast? = some x := hx
      have hy' : l2.head? = some y := hy
      rw [hx'] at hlt1
      rw [hy'] at hhd2
      simp only [Option.map_some, Option.some.injEq] at hlt1 hhd2
      rw [hlt1, hhd2]
    · rw [List.map_append, hcen1, hcen2]
      simp [boundsOfCuts.go]

/-- 一般形式：任一层深 `k` 上，从起点 0、空历史出发的合法切点行（例如 `settledConfirmedRow k`
或完整规范行 `walkRow R k xs [] 0`）都投影为覆盖 `[0, n)` 的相邻原子块列。 -/
theorem cuts_atomicProjection {P : Type u} [LinearOrder P] (zz : Zigzag P) (k : Nat)
    (cuts : List Nat)
    (hw : WinnerChain (carryNineRule CarryNineParams.default) k zz.toAltSeq.items [] 0 cuts)
    (hne : cuts ≠ []) :
    cuts.getLastD 0 ≤ zz.toAltSeq.items.length ∧
    ∃ abs : List (AtomicBlock (zz.toAltSeq.items.take (cuts.getLastD 0))),
      abs ≠ [] ∧
      abs.head?.map AtomicBlock.first = some 0 ∧
      abs.getLast?.map AtomicBlock.stop = some (cuts.getLastD 0) ∧
      abs.IsChain (fun a b => a.stop = b.first) ∧
      abs.map AtomicBlock.center =
        (boundsOfCuts cuts).flatMap fun (a, b) => greedyCenters .maxExt zz.toAltSeq.items a b := by
  cases cuts with
  | nil => exact absurd rfl hne
  | cons c cs =>
    have hd : (c :: cs).getLastD 0 = (c :: cs).getLast (List.cons_ne_nil _ _) := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
      rfl
    have hb := WinnerChain.head_le_last cs hw
    rw [hd]
    refine ⟨hb.2.2, ?_⟩
    exact winnerChain_projection zz k _ hb.2.2 cs [] 0 c hw le_rfl

/-- 投影唯一：起点相同、首尾相接且中枢列相同的两个原子块列逐块相等。由 `tightStop`，每块止点
等于其中枢止点，下一块起点又等于前块止点，所以块列由起点与中枢列完全确定。因此
`SettledRowAtomicProjectionZigzag` 中的存在量词实为存在唯一，逐条输入上只需检查这一个候选。 -/
theorem atomicBlocks_eq_of_centers {P : Type u} [LinearOrder P] {xs : List (Seg P)} :
    ∀ (l1 l2 : List (AtomicBlock xs)) (s : Nat),
      l1.head?.map AtomicBlock.first = some s → l2.head?.map AtomicBlock.first = some s →
      l1.IsChain (fun a b => a.stop = b.first) → l2.IsChain (fun a b => a.stop = b.first) →
      l1.map AtomicBlock.center = l2.map AtomicBlock.center → l1 = l2
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, _, h1, _, _, _, _ => by simp at h1
  | _ :: _, [], _, _, h2, _, _, _ => by simp at h2
  | a :: t1, b :: t2, s, h1, h2, hc1, hc2, hcen => by
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at h1 h2
    simp only [List.map_cons, List.cons.injEq] at hcen
    have hab : a = b := by
      have hsa : a.stop = b.stop := by rw [← a.tightStop, ← b.tightStop, hcen.1]
      have hc0 := hcen.1
      cases a; cases b
      simp only at h1 h2 hsa hc0 ⊢
      subst h1 hsa hc0
      simp_all
    subst hab
    have ht : t1 = t2 := by
      cases t1 with
      | nil =>
        cases t2 with
        | nil => rfl
        | cons _ _ => simp at hcen
      | cons c t1' =>
        cases t2 with
        | nil => simp at hcen
        | cons d t2' =>
          have hac := (List.isChain_cons_cons.mp hc1).1
          have had := (List.isChain_cons_cons.mp hc2).1
          exact atomicBlocks_eq_of_centers (c :: t1') (d :: t2') a.stop
            (by simp [hac]) (by simp [had])
            (List.isChain_cons_cons.mp hc1).2 (List.isChain_cons_cons.mp hc2).2 hcen.2
    rw [ht]

/-- **投影定理**：`SettledRowAtomicProjectionZigzag` 成立。 -/
theorem SettledRowAtomicProjectionZigzag_proved : SettledRowAtomicProjectionZigzag :=
  fun zz hne => (cuts_atomicProjection zz 0 _ (settledConfirmedWalk_winnerChain 0 _ [] 0) hne).2

/-- 完整规范行版本：共端折线上默认九段规则任一层深的完整规范行 `walkRow R k xs [] 0`
同样逐块投影为原子块列，已确认行只是它的前缀特例。 -/
theorem canonicalRow_atomicProjection {P : Type u} [LinearOrder P] (zz : Zigzag P) (k : Nat)
    (hne : walkRow (carryNineRule CarryNineParams.default) k zz.toAltSeq.items [] 0 ≠ []) :
    let xs := zz.toAltSeq.items
    let cuts := walkRow (carryNineRule CarryNineParams.default) k xs [] 0
    let n := cuts.getLastD 0
    ∃ abs : List (AtomicBlock (xs.take n)),
      abs ≠ [] ∧
      abs.head?.map AtomicBlock.first = some 0 ∧
      abs.getLast?.map AtomicBlock.stop = some n ∧
      abs.IsChain (fun a b => a.stop = b.first) ∧
      abs.map AtomicBlock.center =
        (boundsOfCuts cuts).flatMap fun (a, b) => greedyCenters .maxExt xs a b :=
  (cuts_atomicProjection zz k _ (walkRow_winnerChain _ k _ [] 0) hne).2

/-- **组合定理（塔对齐分解定理一的研究库版本）**：共端折线上，默认九段规则任一层深的规范已确认行
经逐块投影与显式归并，得到覆盖已确认前缀 `xs.take n` 的主线 `IsClassifiedChain`，
且投影原子块列的中枢列逐位等于原规范行各块 `.maxExt` 中枢列的拼接。 -/
theorem settledRow_mergeTrendTypes_isClassifiedChain {P : Type u} [LinearOrder P]
    (zz : Zigzag P) (k : Nat) (requireConn : Bool)
    (hne : settledConfirmedRow k zz.toAltSeq.items ≠ []) :
    let xs := zz.toAltSeq.items
    let cuts := settledConfirmedRow k xs
    let n := cuts.getLastD 0
    ∃ (abs : List (AtomicBlock (xs.take n))) (hch : abs.IsChain (fun a b => a.stop = b.first)),
      abs.map AtomicBlock.center =
        ((boundsOfCuts cuts).flatMap fun (a, b) => greedyCenters .maxExt xs a b) ∧
      IsClassifiedChain (xs.take n) (mergeTrendTypes requireConn abs hch) := by
  intro xs cuts n
  obtain ⟨hn, abs, hne', hhd, hlt, hch, hcen⟩ :=
    cuts_atomicProjection zz k cuts (settledConfirmedWalk_winnerChain k xs [] 0) hne
  have hlen : (xs.take n).length = n := by
    rw [List.length_take]; exact Nat.min_eq_left hn
  refine ⟨abs, hch, hcen, ?_⟩
  exact mergeTrendTypes_isClassifiedChain requireConn abs hne' hhd (by rw [hlen]; exact hlt) hch

end

end ChanLab.TrendType
