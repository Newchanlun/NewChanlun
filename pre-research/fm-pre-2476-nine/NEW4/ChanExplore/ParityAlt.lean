import ChanExplore.ExpandUpper

namespace ChanExplore.ParityAlt

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup ChanExplore.SplitNine
open ChanExplore.CommonLaws ChanExplore.DropNine ChanExplore.LevelRelations ChanExplore.ExpandUpper
open PreTower PreTower.TopZero

/-!
# 票 #2476 G 项：偶数长块与第 1 层方向交替性

本文件给出 G 项的全部无 `sorry` Lean 内核证明：
1. **通项充要桥接定理**（`g_l1_alternates_iff_nonlast_blocks_odd`、`g_tower_l1_alternates_iff`）：
   对任意交替基底 `base : AltSeq P` 与任意合法第 0 层切点行 `row`，在现行粗化策略
   `CoarseDirPolicy.firstSegment` 下，第 1 层段列 `upper.items` 严格方向交替当且仅当
   `row` 的每一个非末块长度都是奇数；
2. **精确最短算术下界定理**：
   - `g_no_even_block_of_len_le_four`：段数 `≤ 4` 时，四个候选（`carryNineRule CarryNineParams.default`、
     `splitNineRule`、`regroupRule`、`dropRule`）切出的所有合法块长必为奇数（5 段是单偶数长块的精确最小段数）；
   - `g_no_l1_non_alt_of_len_le_seven`：段数 `≤ 7` 时，四个候选在第 0 层的规范切点行粗化到第 1 层后
     必然方向交替（8 段是四个候选破坏第 1 层方向交替的精确最小段数）；
3. **最短内核见证**：
   - `g_shortest_even_block_5`：5 段（价位 `0..3`）上四个候选与 `expandTwoRule` 均切出 4 段偶数块 `[0, 4)`；
   - `g_shortest_l1_non_alt_8`：8 段（价位 `0..5`）上四个候选均切出 `[0, 4, 7]`，第 1 层两段同向，不方向交替；
   - `g_mechanism_witnesses`：10 段前导加九段触发见证（`carry` 为单偶数块 `[0, 10)`，`split`/`regroup`/`drop`
     切出 `[0, 4, 7, 10]` 并破坏第 1 层交替）、`drop` 丢弃不成核尾窗后的 6 段与 8 段偶数尾块见证，以及
     `expandTwoRule` 在 7 段 `dExpOnly7` 上提前破坏第 1 层方向交替的见证。
-/

section BridgeTheorem

universe u
variable {P : Type u} [LinearOrder P]

private theorem dir_ne_iff_eq_flip (a b : Dir) : a ≠ b ↔ b = a.flip := by
  cases a <;> cases b <;> decide

private theorem altSeq_dir_parity (base : AltSeq P) :
    ∀ {a d : Nat} (h : a + d < base.items.length),
      (base.items[a + d]'h).dir =
        if d % 2 = 0 then (base.items[a]'(by omega)).dir
        else (base.items[a]'(by omega)).dir.flip := by
  intro a d
  induction d with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    have hprev := ih (by omega)
    have hch := (List.isChain_iff_getElem.mp base.alternating) (a + m) (by omega)
    have hidx : a + m + 1 = a + (m + 1) := by omega
    have hne : (base.items[a + m]'(by omega)).dir ≠ (base.items[a + (m + 1)]'h).dir := by
      simpa only [hidx] using hch
    rw [hprev] at hne
    by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte] at hne
      have hodd : (m + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte]
      exact (dir_ne_iff_eq_flip _ _).mp hne
    · simp only [hm, ↓reduceIte] at hne
      have hev : (m + 1) % 2 = 0 := by omega
      simp only [hev, ↓reduceIte]
      have hf := (dir_ne_iff_eq_flip _ _).mp hne
      cases hdir : (base.items[a]'(by omega)).dir <;> simp [hdir, Dir.flip] at hf ⊢ <;> exact hf

private theorem altSeq_dir_ne_iff_odd (base : AltSeq P) {a b : Nat}
    (hab : a ≤ b) (hb : b < base.items.length) :
    (base.items[a]'(by omega)).dir ≠ (base.items[b]'hb).dir ↔ (b - a) % 2 = 1 := by
  have hpar := altSeq_dir_parity base (a := a) (d := b - a) (by omega)
  have heq : a + (b - a) = b := by omega
  have hdir : (base.items[b]'hb).dir =
      if (b - a) % 2 = 0 then (base.items[a]'(by omega)).dir
      else (base.items[a]'(by omega)).dir.flip := by
    simpa only [heq] using hpar
  rw [hdir]
  by_cases hp : (b - a) % 2 = 0
  · simp [hp]
  · have hodd : (b - a) % 2 = 1 := by omega
    have hite : (if (b - a) % 2 = 0 then (base.items[a]'(by omega)).dir
        else (base.items[a]'(by omega)).dir.flip) = (base.items[a]'(by omega)).dir.flip := by
      split
      · contradiction
      · rfl
    rw [hite]
    simp only [hodd, iff_true]
    cases (base.items[a]'(by omega)).dir <;> decide

private theorem idxOf_range_eq {n j : Nat} (hj : j < n) :
    (List.range n).idxOf j = j := by
  have hnd : (List.range n).Nodup := List.nodup_range
  have hjr : j < (List.range n).length := by simp [hj]
  have hget : (List.range n)[j]'hjr = j := List.getElem_range hjr
  have := hnd.idxOf_getElem j hjr
  simpa only [hget] using this

private theorem mapM_option_spec {α β : Type _} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∃ hlen : ys.length = xs.length,
        ∀ k (hk : k < xs.length), f (xs[k]'hk) = some (ys[k]'(hlen ▸ hk))
  | [], ys, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun k hk => by simp at hk⟩
  | a :: tl, ys, h => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨b, hfa, rest, hrest, hys⟩ := h
    cases hys
    obtain ⟨hlen, hall⟩ := mapM_option_spec hrest
    refine ⟨by simp [hlen], ?_⟩
    intro k hk
    cases k with
    | zero => simpa using hfa
    | succ m => simpa using hall m (by simp at hk; omega)

private theorem coarsen_firstSegment_spec {xs : List (Seg P)} {i j : Nat} {s : Seg P}
    (h : BlockRule.coarsen xs i j .firstSegment = some s) :
    ∃ hi : i < xs.length, i < j ∧ j ≤ xs.length ∧ s.dir = (xs[i]'hi).dir := by
  unfold BlockRule.coarsen at h
  split at h
  · rename_i hbounds
    obtain ⟨hij, hjle⟩ := hbounds
    have hi : i < xs.length := by omega
    have hne : 0 < (xs.extract i j).length := by rw [length_extract_eq]; omega
    cases hex : xs.extract i j with
    | nil => rw [hex] at hne; simp at hne
    | cons a tail =>
      simp only [hex, Option.some.injEq] at h
      have h0 : (xs.extract i j)[0]'hne = a := by simp [hex]
      have ha : a = xs[i]'hi := by
        rw [← h0, getElem_extract_eq]
        simp only [Nat.add_zero]
      subst h
      exact ⟨hi, hij, hjle, by simp [CoarseDirPolicy.dirOf, ha]⟩
  · contradiction

/-- G 项通项充要定理：
    对任意交替基底 `base : AltSeq P` 与任意合法第 0 层切点行 `row`，在现行粗化策略
    `CoarseDirPolicy.firstSegment` 下，第 1 层段列 `upper.items` 严格方向交替，
    当且仅当 `row` 的每一个非末块长度都是奇数。 -/
theorem g_l1_alternates_iff_nonlast_blocks_odd (base : AltSeq P) {row localCuts : List Nat}
    {upper : Stage P}
    (hasc : (Stage.bottom base).ascend .firstSegment row = some (localCuts, upper)) :
    upper.items.IsChain (fun a b => a.dir ≠ b.dir) ↔
      ∀ k (hk : k + 2 < row.length), (row[k + 1] - row[k]) % 2 = 1 := by
  unfold Stage.ascend Stage.bottom at hasc
  dsimp only at hasc
  by_cases hbad : (decide (row.length < 2) || !row.all (fun j => (List.range (base.items.length + 1)).contains j)) = true
  · simp only [hbad, ↓reduceIte] at hasc; contradiction
  · have hgood := Bool.eq_false_iff.mpr hbad
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, Bool.not_eq_false'] at hgood
    obtain ⟨hlen2, hall_in⟩ := hgood
    have hmem_range : ∀ x ∈ row, x ≤ base.items.length := by
      intro x hx
      have hct := (List.all_eq_true.mp hall_in) x hx
      have hmem : x ∈ List.range (base.items.length + 1) := List.contains_iff_mem.mp hct
      have hlt := List.mem_range.mp hmem
      omega
    have hlocal_eq : row.map (fun j => (List.range (base.items.length + 1)).idxOf j) = row :=
      (List.map_congr_left (fun x hx => idxOf_range_eq (by have := hmem_range x hx; omega))).trans
        (List.map_id _)
    simp only [hbad, Bool.false_eq_true, ↓reduceIte, hlocal_eq, bind, Option.bind_eq_some_iff,
      Option.some.injEq, Prod.mk.injEq] at hasc
    obtain ⟨blocks, hmapM, _, hupper⟩ := hasc
    subst hupper
    change blocks.IsChain (fun a b => a.dir ≠ b.dir) ↔ _
    obtain ⟨hblen, hget_coarsen⟩ := mapM_option_spec hmapM
    have hziplen : (row.zip row.tail).length = row.length - 1 := by
      simp only [List.length_zip, List.length_tail]; omega
    have hblen' : blocks.length = row.length - 1 := by omega
    have hblock_spec : ∀ k (hk : k + 1 < row.length),
        ∃ hi : row[k] < base.items.length,
          row[k] < row[k + 1] ∧ row[k + 1] ≤ base.items.length ∧
          (blocks[k]'(by omega)).dir = (base.items[row[k]]'hi).dir := by
      intro k hk
      have hcz := hget_coarsen k (by omega)
      have hpair : (row.zip row.tail)[k]'(by omega) = (row[k]'(by omega), row[k + 1]'hk) := by
        simp [List.getElem_zip, List.getElem_tail]
      rw [hpair] at hcz
      exact coarsen_firstSegment_spec hcz
    rw [List.isChain_iff_getElem]
    constructor
    · intro hch k hk
      obtain ⟨hi1, hlt1, _, hdir1⟩ := hblock_spec k (by omega)
      obtain ⟨hi2, _, _, hdir2⟩ := hblock_spec (k + 1) hk
      have hne_blk := hch k (by omega)
      rw [hdir1, hdir2] at hne_blk
      exact (altSeq_dir_ne_iff_odd base (Nat.le_of_lt hlt1) hi2).mp hne_blk
    · intro hodd k hk
      have hk2 : k + 2 < row.length := by omega
      obtain ⟨hi1, hlt1, _, hdir1⟩ := hblock_spec k (by omega)
      obtain ⟨hi2, _, _, hdir2⟩ := hblock_spec (k + 1) hk2
      rw [hdir1, hdir2]
      exact (altSeq_dir_ne_iff_odd base (Nat.le_of_lt hlt1) hi2).mpr (hodd k hk2)

/-- G 项塔级推论：任意 `LevelTower r .firstSegment base` 若有第 0 层切点行 `row`（首行），
    则其第 1 层段列 `upper.items` 严格方向交替当且仅当 `row` 的每个非末块长为奇数。 -/
theorem g_tower_l1_alternates_iff {r : BlockRule} {base : AltSeq P}
    (t : LevelTower r .firstSegment base)
    {s0 upper : Stage P} {row : List Nat} {rest : List (Stage P × List Nat)} {top : Stage P}
    (hst : t.stages? = some ((s0, row) :: rest, top))
    (hupper : upper = match rest with | [] => top | p :: _ => p.1) :
    upper.items.IsChain (fun a b => a.dir ≠ b.dir) ↔
      ∀ k (hk : k + 2 < row.length), (row[k + 1] - row[k]) % 2 = 1 := by
  unfold LevelTower.stages? at hst
  cases hcuts : t.cuts with
  | nil =>
    rw [hcuts] at hst; simp [realize] at hst
  | cons r0 rs =>
    rw [hcuts] at hst
    simp only [realize, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq,
      List.cons.injEq] at hst
    obtain ⟨⟨lcuts, u1⟩, hasc, ⟨lvls, tp⟩, hreal, ⟨⟨hs0, hrow⟩, hrest⟩, htop⟩ := hst
    subst hrow; subst hrest; subst htop
    have hu1 : upper = u1 := by
      rw [hupper]
      cases rs with
      | nil =>
        simp only [realize, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨rfl, rfl⟩ := hreal; rfl
      | cons r1 rs' =>
        simp only [realize, bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨⟨_, _⟩, _, ⟨_, _⟩, _, rfl, rfl⟩ := hreal; rfl
    rw [hu1]
    have hlocal_eq : lcuts = r0 := by
      unfold Stage.ascend Stage.bottom at hasc
      dsimp only at hasc
      by_cases hbad : (decide (r0.length < 2) || !r0.all (fun j => (List.range (base.items.length + 1)).contains j)) = true
      · simp only [hbad, ↓reduceIte] at hasc; contradiction
      · have hgood := Bool.eq_false_iff.mpr hbad
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, Bool.not_eq_false'] at hgood
        have hmem_range : ∀ x ∈ r0, x ≤ base.items.length := by
          intro x hx
          have hct := (List.all_eq_true.mp hgood.2) x hx
          have hlt := List.mem_range.mp (List.contains_iff_mem.mp hct)
          omega
        have hm : r0.map (fun j => (List.range (base.items.length + 1)).idxOf j) = r0 :=
          (List.map_congr_left (fun x hx => idxOf_range_eq (by have := hmem_range x hx; omega))).trans
            (List.map_id _)
        simp only [hbad, Bool.false_eq_true, ↓reduceIte, hm, bind, Option.bind_eq_some_iff,
          Option.some.injEq, Prod.mk.injEq] at hasc
        obtain ⟨_, _, h1, _⟩ := hasc
        exact h1.symm
    rw [hlocal_eq]
    exact g_l1_alternates_iff_nonlast_blocks_odd base hasc

end BridgeTheorem

section LowerBounds

universe u
variable {P : Type u} [LinearOrder P]

/-- 辅助引理：当 `xs.length < 9` 且 `xs.length - i < 7` 时，四候选在任意 `past` 下均不接受
    贴边块 `[i, xs.length)`（既无九段窗口、无途径二，又在右端无下一段可脱核）。 -/
private theorem no_boundary_block_of_short {xs : List (Seg P)} {k i sc : Nat} {past : List Nat}
    (hlen9 : xs.length < 9) (hgap : xs.length - i < 7) :
    (carryNineRule CarryNineParams.default).rank k xs past i xs.length ≠ some sc ∧
    splitNineRule.rank k xs past i xs.length ≠ some sc ∧
    regroupRule.rank k xs past i xs.length ≠ some sc ∧
    dropRule.rank k xs past i xs.length ≠ some sc := by
  have hnow9 : ∀ s, (Center.window? xs s (s + 9)).isSome = false := by
    intro s
    cases hw : Center.window? xs s (s + 9) with
    | none => rfl
    | some z => have := (win_fields hw).2.2; omega
  have hnoep : ∀ s, i ≤ s → earlyTimingPullback xs s xs.length = false := by
    intro s his
    cases hep : earlyTimingPullback xs s xs.length with
    | false => rfl
    | true => have := e_path2_min_len_seven hep; omega
  have hnoreg : ∀ s, firstRegroupSplit? xs s = none := by
    intro s
    cases hr : firstRegroupSplit? xs s with
    | none => rfl
    | some t =>
      rcases t with ⟨a, b, c⟩
      have hsp := firstRegroupSplit_spec hr
      have hv := hsp.1
      unfold ValidTriSplit at hv
      have hw9 : (Center.window? xs s (s + 9)).isSome = true :=
        window?_prefix (s + 9) hsp.2.1 (by omega) (by omega)
      have := hnow9 s; rw [hw9] at this; contradiction
  have hnone_end : xs[xs.length]? = none := List.getElem?_eq_none (le_refl _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- carryNineRule default
    intro h
    change carryScore CarryNineParams.default xs past i xs.length = some sc at h
    have hc : ∃ v, carryClass CarryNineParams.default xs past i xs.length = some v := by
      unfold carryScore at h
      cases hcl : carryClass CarryNineParams.default xs past i xs.length with
      | none => simp [hcl] at h
      | some v => exact ⟨v, rfl⟩
    obtain ⟨v, hv⟩ := hc
    unfold carryClass carrySeed? carryStart CarryNineParams.default at hv
    simp only [beq_iff_eq, ↓reduceIte, bind, Option.bind_eq_some_iff] at hv
    obtain ⟨s, hs, hv⟩ := hv
    have his := firstSeed_ge_pub hs
    split at hv
    · contradiction
    · have hcap : ¬ s + 9 ≤ xs.length := by omega
      simp only [hcap, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        hnoep s his, hnone_end] at hv
      cases Center.window? xs s xs.length <;> simp at hv
  · -- splitNineRule
    intro h
    change splitNineScore xs past i xs.length = some sc at h
    have hc : ∃ v, splitNineClass xs past i xs.length = some v := by
      unfold splitNineScore at h
      cases hcl : splitNineClass xs past i xs.length with
      | none => simp [hcl] at h
      | some v => exact ⟨v, rfl⟩
    obtain ⟨v, hv⟩ := hc
    have hst_walk : ∀ st (l : List Nat),
        (st = .invalid ∨ st = .fresh) →
        walkSplitNineState xs st l = .invalid ∨ walkSplitNineState xs st l = .fresh := by
      intro st l
      induction l generalizing st with
      | nil => intro hst; exact hst
      | cons a rest ih =>
        cases rest with
        | nil => intro hst; exact hst
        | cons b tail =>
          intro hst
          apply ih
          rcases hst with rfl | rfl
          · left; unfold stepSplitNineState; split <;> rfl
          · unfold stepSplitNineState
            split
            · left; rfl
            · cases firstSeedFrom xs a with
              | none => left; rfl
              | some s =>
                simp only [hnow9 s, Bool.false_eq_true, ↓reduceIte]
                split
                · right; rfl
                · left; rfl
    have hsplit_st : evalSplitNineState xs past i = .invalid ∨ evalSplitNineState xs past i = .fresh :=
      hst_walk .fresh (past.reverse ++ [i]) (Or.inr rfl)
    unfold splitNineClass at hv
    split at hv
    · contradiction
    · rcases hsplit_st with hinv | hfr
      · rw [hinv] at hv; simp at hv
      · rw [hfr] at hv
        cases hs : firstSeedFrom xs i with
        | none => simp [hs] at hv
        | some s =>
          have his := firstSeed_ge_pub hs
          simp only [hs] at hv
          split at hv
          · contradiction
          · have hna : nineAt xs s = false := by unfold nineAt; simp [hnow9 s]
            have hcap : ¬ s + 9 ≤ xs.length := by omega
            simp only [hna, hnow9 s, hcap, decide_false, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, hnoep s his, hnone_end] at hv
            cases Center.window? xs s xs.length <;> simp at hv
  · -- regroupRule
    intro h
    change regroupScore xs past i xs.length = some sc at h
    have hc : ∃ v, regroupClass xs past i xs.length = some v := by
      unfold regroupScore at h
      cases hcl : regroupClass xs past i xs.length with
      | none => simp [hcl] at h
      | some v => exact ⟨v, rfl⟩
    obtain ⟨v, hv⟩ := hc
    have hst_walk : ∀ st (l : List Nat),
        (st = .invalid ∨ st = .fresh) →
        walkRegroupState xs st l = .invalid ∨ walkRegroupState xs st l = .fresh := by
      intro st l
      induction l generalizing st with
      | nil => intro hst; exact hst
      | cons a rest ih =>
        cases rest with
        | nil => intro hst; exact hst
        | cons b tail =>
          intro hst
          apply ih
          rcases hst with rfl | rfl
          · left; unfold stepRegroupState; split <;> rfl
          · unfold stepRegroupState
            split
            · left; rfl
            · cases firstSeedFrom xs a with
              | none => left; rfl
              | some s =>
                simp only [hnoreg s]
                split
                · right; rfl
                · left; rfl
    have hreg_st : evalRegroupState xs past i = .invalid ∨ evalRegroupState xs past i = .fresh :=
      hst_walk .fresh (past.reverse ++ [i]) (Or.inr rfl)
    unfold regroupClass at hv
    split at hv
    · contradiction
    · rcases hreg_st with hinv | hfr
      · rw [hinv] at hv; simp at hv
      · rw [hfr] at hv
        cases hs : firstSeedFrom xs i with
        | none => simp [hs] at hv
        | some s =>
          have his := firstSeed_ge_pub hs
          simp only [hs, hnoreg s] at hv
          split at hv
          · contradiction
          · simp only [hnoep s his, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnone_end] at hv
            cases Center.window? xs s xs.length <;> simp at hv
  · -- dropRule
    intro h
    change dropScore xs past i xs.length = some sc at h
    have hc : ∃ v, dropClass xs past i xs.length = some v := by
      unfold dropScore at h
      cases hcl : dropClass xs past i xs.length with
      | none => simp [hcl] at h
      | some v => exact ⟨v, rfl⟩
    obtain ⟨v, hv⟩ := hc
    have hst_ready_or_inv : ∀ st (l : List Nat),
        (st = .invalid ∨ ∃ m, st = .ready m) →
        walkDropState xs st l = .invalid ∨ ∃ m, walkDropState xs st l = .ready m := by
      intro st l
      induction l generalizing st with
      | nil => intro hst; exact hst
      | cons a rest ih =>
        cases rest with
        | nil => intro hst; exact hst
        | cons b tail =>
          intro hst
          apply ih
          rcases hst with rfl | ⟨m, rfl⟩
          · left; unfold stepDropState; split <;> rfl
          · unfold stepDropState
            split
            · left; rfl
            · dsimp only
              split
              · left; rfl
              · cases firstSeedFrom xs m with
                | none => left; rfl
                | some s =>
                  simp only [hnow9 s, Bool.false_eq_true, ↓reduceIte]
                  split
                  · right; exact ⟨b, rfl⟩
                  · left; rfl
    have hdrop_st : evalDropState xs past i = .invalid ∨ ∃ m, evalDropState xs past i = .ready m := by
      unfold evalDropState
      cases past.reverse ++ [i] with
      | nil => exact Or.inl rfl
      | cons p0 rest => exact hst_ready_or_inv (.ready p0) (p0 :: rest) (Or.inr ⟨p0, rfl⟩)
    unfold dropClass at hv
    split at hv
    · contradiction
    · rcases hdrop_st with hinv | ⟨m, hst⟩
      · rw [hinv] at hv; simp at hv
      · rw [hst] at hv
        dsimp only at hv
        split at hv
        · contradiction
        · rename_i hge
          cases hs : firstSeedFrom xs m with
          | none => simp [hs] at hv
          | some s =>
            have hms := firstSeed_ge_pub hs
            have his : i ≤ s := by omega
            simp only [hs] at hv
            split at hv
            · contradiction
            · have hcap : ¬ s + 9 ≤ xs.length := by omega
              simp only [hnow9 s, hnoep s his, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                hcap, hnone_end] at hv
              cases Center.window? xs s xs.length <;> simp at hv

/-- G 项下界定理 1（单偶数长块的精确最小段数为 5）：
    当段列长度 `≤ 4` 时，四个候选切出的任何合法块长度必为奇数（事实上只能为 3）。 -/
theorem g_no_even_block_of_len_le_four {xs : List (Seg P)} (hlen : xs.length ≤ 4)
    (k : Nat) (past : List Nat) (i j sc : Nat) :
    ((carryNineRule CarryNineParams.default).rank k xs past i j = some sc → (j - i) % 2 = 1) ∧
    (splitNineRule.rank k xs past i j = some sc → (j - i) % 2 = 1) ∧
    (regroupRule.rank k xs past i j = some sc → (j - i) % 2 = 1) ∧
    (dropRule.rank k xs past i j = some sc → (j - i) % 2 = 1) := by
  have haux : ∀ (r : BlockRule.{u}), MinThree r →
      (∀ t, (r.rank k xs past i t).isSome → t ≤ xs.length) →
      r.rank k xs past i xs.length ≠ some sc →
      r.rank k xs past i j = some sc → (j - i) % 2 = 1 := by
    intro r hmin hbd hne hrank
    have h3 : i + 3 ≤ j := hmin k xs past i j sc hrank
    have hjle : j ≤ xs.length := hbd j (by simp [hrank])
    by_cases hjeq : j = xs.length
    · subst hjeq; exact (hne hrank).elim
    · omega
  have hnb := no_boundary_block_of_short (xs := xs) (k := k) (i := i) (sc := sc) (past := past)
    (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact haux (carryNineRule CarryNineParams.default) carry_minThree
      (fun t ht => by
        have hc := carryNine_contracts k xs past i t
        simp only [ht, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc; exact hc.2) hnb.1
  · exact haux splitNineRule splitNine_minThree
      (fun t ht => by
        have hc := splitNine_contracts k xs past i t
        simp only [ht, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc; exact hc.2) hnb.2.1
  · exact haux regroupRule regroup_minThree
      (fun t ht => by
        have hc := regroup_contracts k xs past i t
        simp only [ht, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc; exact hc.2) hnb.2.2.1
  · exact haux dropRule drop_minThree
      (fun t ht => by
        have hc := drop_contracts k xs past i t
        simp only [ht, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc; exact hc.2) hnb.2.2.2

private theorem detBlocks_step_rank {r : BlockRule.{u}} {k : Nat} {xs : List (Seg P)} {row : List Nat}
    (hdet : DeterministicBlocks r k xs row = true) {idx : Nat} (hidx : idx + 1 < row.length) :
    ∃ sc, r.rank k xs (row.take idx).reverse (row[idx]'(by omega)) (row[idx + 1]'hidx) = some sc := by
  unfold DeterministicBlocks at hdet
  obtain ⟨_, hall⟩ := Bool.and_eq_true_iff.mp hdet
  have hmem : (row[idx]'(by omega), idx) ∈ row.zipIdx := by
    have hl : idx < row.zipIdx.length := by simp; omega
    have heq : row.zipIdx[idx]'hl = (row[idx]'(by omega), idx) := by simp
    rw [← heq]; exact List.getElem_mem hl
  have hstep := (List.all_eq_true.mp hall) (row[idx]'(by omega), idx) hmem
  simp only [List.getElem?_eq_getElem hidx] at hstep
  have hwin := of_decide_eq_true hstep
  have hmem_next : row[idx + 1]'hidx ∈
      ((r.ends k xs (row.take idx).reverse (row[idx]'(by omega))).filter
        (fun q => r.preferred k xs (row.take idx).reverse (row[idx]'(by omega)) q.1)).map Prod.fst := by
    rw [hwin]; simp
  obtain ⟨⟨j', sc'⟩, hflt, hj'⟩ := List.mem_map.mp hmem_next
  dsimp only at hj'; subst hj'
  obtain ⟨hend, _⟩ := List.mem_filter.mp hflt
  obtain ⟨_, _, hrank⟩ := mem_ends r k xs hend
  exact ⟨sc', hrank⟩

/-- G 项下界定理 2（四候选破坏第 1 层方向交替的精确最小段数为 8）：
    当基底段列长度 `≤ 7` 时，四个候选各自在第 0 层走出的任意规范切点行，粗化得到的第 1 层段列
    必然严格方向交替。 -/
theorem g_no_l1_non_alt_of_len_le_seven (base : AltSeq P) (hlen : base.items.length ≤ 7)
    {row localCuts : List Nat} {upper : Stage P}
    (hasc : (Stage.bottom base).ascend .firstSegment row = some (localCuts, upper)) :
    (DeterministicBlocks (carryNineRule CarryNineParams.default) 0 base.items row = true →
      upper.items.IsChain (fun a b => a.dir ≠ b.dir)) ∧
    (DeterministicBlocks splitNineRule 0 base.items row = true →
      upper.items.IsChain (fun a b => a.dir ≠ b.dir)) ∧
    (DeterministicBlocks regroupRule 0 base.items row = true →
      upper.items.IsChain (fun a b => a.dir ≠ b.dir)) ∧
    (DeterministicBlocks dropRule 0 base.items row = true →
      upper.items.IsChain (fun a b => a.dir ≠ b.dir)) := by
  have hgen : ∀ (r : BlockRule.{u}), MinThree r →
      (∀ (past : List Nat) (i sc : Nat), base.items.length - i < 7 →
        r.rank 0 base.items past i base.items.length ≠ some sc) →
      (∀ (past : List Nat) (i j : Nat), (r.rank 0 base.items past i j).isSome → j ≤ base.items.length) →
      DeterministicBlocks r 0 base.items row = true →
      upper.items.IsChain (fun a b => a.dir ≠ b.dir) := by
    intro r hmin hno_bd hbd hdet
    rw [g_l1_alternates_iff_nonlast_blocks_odd base hasc]
    intro k hk
    by_contra hnotodd
    have heven : (row[k + 1] - row[k]) % 2 = 0 := by omega
    have h0 : row[0]'(by omega) = 0 := by
      unfold DeterministicBlocks at hdet
      have hh : row.head? = some 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp hdet).1
      have hg : row[0]? = some 0 := by rwa [← List.head?_eq_getElem?]
      rw [List.getElem?_eq_getElem (by omega)] at hg
      exact Option.some.inj hg
    have hstep_ge3 : ∀ t (ht : t + 1 < row.length), row[t] + 3 ≤ row[t + 1] := by
      intro t ht
      obtain ⟨sc, hr⟩ := detBlocks_step_rank hdet ht
      exact hmin 0 base.items (row.take t).reverse (row[t]'(by omega)) (row[t + 1]'ht) sc hr
    have hstep_le : ∀ t (ht : t + 1 < row.length), row[t + 1] ≤ base.items.length := by
      intro t ht
      obtain ⟨sc, hr⟩ := detBlocks_step_rank hdet ht
      exact hbd (row.take t).reverse (row[t]'(by omega)) (row[t + 1]'ht) (by simp [hr])
    have hge3t : ∀ t (ht : t < row.length), 3 * t ≤ row[t]'ht := by
      intro t
      induction t with
      | zero => intro _; omega
      | succ m ih =>
        intro hsm
        have hprev := ih (by omega)
        have hm := hstep_ge3 m hsm
        omega
    have hk_ge := hge3t k (by omega)
    have hk1 := hstep_ge3 k (by omega)
    have hk2 := hstep_ge3 (k + 1) hk
    have hk2_le := hstep_le (k + 1) hk
    have hge4 : row[k] + 4 ≤ row[k + 1] := by omega
    have hk0 : k = 0 := by omega
    have hrk1 : row[k + 1]'(by omega) = 4 := by
      have : row[k]'(by omega) = 0 := by subst hk0; exact h0
      omega
    have hidx_eq : row[k + 1 + 1]'hk = row[k + 2]'hk := rfl
    have hrk2 : row[k + 2]'hk = base.items.length := by omega
    obtain ⟨sc, hr_last⟩ := detBlocks_step_rank hdet hk
    rw [hrk2] at hr_last
    exact hno_bd (row.take (k + 1)).reverse (row[k + 1]'(by omega)) sc (by omega) hr_last
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hgen (carryNineRule CarryNineParams.default) carry_minThree
      (fun past i sc hgap => (no_boundary_block_of_short (by omega) hgap).1)
      (fun past i j hj => by
        have hc := carryNine_contracts 0 base.items past i j
        simp only [hj, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc; exact hc.2)
  · exact hgen splitNineRule splitNine_minThree
      (fun past i sc hgap => (no_boundary_block_of_short (by omega) hgap).2.1)
      (fun past i j hj => by
        have hc := splitNine_contracts 0 base.items past i j
        simp only [hj, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc; exact hc.2)
  · exact hgen regroupRule regroup_minThree
      (fun past i sc hgap => (no_boundary_block_of_short (by omega) hgap).2.2.1)
      (fun past i j hj => by
        have hc := regroup_contracts 0 base.items past i j
        simp only [hj, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc; exact hc.2)
  · exact hgen dropRule drop_minThree
      (fun past i sc hgap => (no_boundary_block_of_short (by omega) hgap).2.2.2)
      (fun past i j hj => by
        have hc := drop_contracts 0 base.items past i j
        simp only [hj, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc; exact hc.2)

end LowerBounds

section Witnesses

/-- G 项最短偶数长块见证（5 段，价位 `0..3`）：四候选与 `expandTwoRule` 均切出单块 `[0, 4)`（长 4，偶数）。 -/
def gEvenBlock5 : Zigzag Nat :=
  ⟨⟨segsOfPrices [0, 3, 2, 3, 0, 1], by decide⟩, by decide⟩

/-- G 项最短第 1 层不交替见证（8 段，价位 `0..5`）：四候选均切出 `[0, 4, 7]`，
    块 0 为 `[0, 4)`（长 4 偶数），块 1 为 `[4, 7)`（长 3 奇数），第 1 层两段均为 `.down`。 -/
def gNonAlt8 : Zigzag Nat :=
  ⟨⟨segsOfPrices [1, 0, 1, 0, 5, 4, 5, 2, 3], by decide⟩, by decide⟩

/-- G 项九段前导机制见证（10 段，价位 `0..3`）：前导 1 段加 9 段同核；
    `carry` 切出 10 段偶数块 `[0, 10)`；`split`/`regroup`/`drop` 切出 `[0, 4, 7, 10]`，
    首块长 4 偶数且为非末块，第 1 层三段方向为 `.down, .down, .up`，不交替。 -/
def gLeadNineNonAlt10 : Zigzag Nat :=
  ⟨⟨segsOfPrices [1, 0, 3, 2, 3, 0, 2, 0, 2, 0, 2], by decide⟩, by decide⟩

/-- 辅助判定：给定基底与第 0 层切点行，直接粗化并检查第 1 层段列是否严格方向交替。 -/
def l1AlternatesBool {P : Type _} [LinearOrder P] (base : AltSeq P) (row : List Nat) : Bool :=
  match (Stage.bottom base).ascend .firstSegment row with
  | none => false
  | some (_, upper) => decide (upper.items.IsChain (fun a b => a.dir ≠ b.dir))

/-- G 项见证定理 1（5 段单偶数块最短见证，四候选与 `expandTwoRule` 共同命中）。 -/
theorem g_shortest_even_block_5 :
    gEvenBlock5.val.items.length = 5 ∧
    (evalTower (carryNineRule CarryNineParams.default) gEvenBlock5.val).1 = [[0, 4]] ∧
    (evalTower splitNineRule gEvenBlock5.val).1 = [[0, 4]] ∧
    (evalTower regroupRule gEvenBlock5.val).1 = [[0, 4]] ∧
    (evalTower dropRule gEvenBlock5.val).1 = [[0, 4]] ∧
    (evalTower expandTwoRule gEvenBlock5.val).1 = [[0, 4]] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- G 项见证定理 2（8 段第 1 层不交替最短见证，四候选共同命中且显式证伪第 1 层 `IsChain`）。 -/
theorem g_shortest_l1_non_alt_8 :
    gNonAlt8.val.items.length = 8 ∧
    (evalTower (carryNineRule CarryNineParams.default) gNonAlt8.val).1 = [[0, 4, 7]] ∧
    (evalTower splitNineRule gNonAlt8.val).1 = [[0, 4, 7]] ∧
    (evalTower regroupRule gNonAlt8.val).1 = [[0, 4, 7]] ∧
    (evalTower dropRule gNonAlt8.val).1 = [[0, 4, 7]] ∧
    l1AlternatesBool gNonAlt8.val [0, 4, 7] = false ∧
    ∃ upper, (Stage.bottom gNonAlt8.val).ascend .firstSegment [0, 4, 7] = some ([0, 4, 7], upper) ∧
      upper.items.map Seg.dir = [.down, .down] ∧
      ¬ upper.items.IsChain (fun a b => a.dir ≠ b.dir) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases hasc : (Stage.bottom gNonAlt8.val).ascend .firstSegment [0, 4, 7] with
  | none =>
    have hsome : ((Stage.bottom gNonAlt8.val).ascend .firstSegment [0, 4, 7]).isSome = true := by decide +kernel
    rw [hasc] at hsome; contradiction
  | some p =>
    rcases p with ⟨lcuts, upper⟩
    have hl : lcuts = [0, 4, 7] := by
      have : ((Stage.bottom gNonAlt8.val).ascend .firstSegment [0, 4, 7]).map Prod.fst = some [0, 4, 7] := by decide +kernel
      rw [hasc] at this; exact Option.some.inj this
    subst hl
    refine ⟨upper, rfl, ?_, ?_⟩
    · have : ((Stage.bottom gNonAlt8.val).ascend .firstSegment [0, 4, 7]).map (fun q => q.2.items.map Seg.dir) =
          some [.down, .down] := by decide +kernel
      rw [hasc] at this; exact Option.some.inj this
    · intro hch
      have hf : l1AlternatesBool gNonAlt8.val [0, 4, 7] = false := rfl
      unfold l1AlternatesBool at hf
      simp only [hasc] at hf
      have ht : decide (upper.items.IsChain (fun a b => a.dir ≠ b.dir)) = true := decide_eq_true hch
      rw [ht] at hf; contradiction

/-- G 项见证定理 3（前导九段、`drop` 丢弃尾窗偶数块、以及 `expandTwoRule` 7 段破坏交替）：
    1. 10 段 `gLeadNineNonAlt10`：`carry` 切出 10 段偶数块 `[0, 10)`；`split`/`regroup`/`drop`
       切出 `[0, 4, 7, 10]` 且第 1 层方向为 `[.down, .down, .up]`，不交替；
    2. 13 段 `l1SplitVsRegroupDrop13` 与 15 段 `l1RegroupVsDrop15`：`drop` 分别切出偶数末块 `[6, 12)`（长 6）
       与 `[6, 14)`（长 8）；
    3. 7 段 `dExpOnly7`：E1 候选 `expandTwoRule` 切出 `[0, 4, 7]`，第 1 层方向 `[.up, .up]`，
       在 7 段即提前破坏第 1 层方向交替。 -/
theorem g_mechanism_witnesses :
    (evalTower (carryNineRule CarryNineParams.default) gLeadNineNonAlt10.val).1 = [[0, 10]] ∧
    (evalTower splitNineRule gLeadNineNonAlt10.val).1 = [[0, 4, 7, 10]] ∧
    (evalTower regroupRule gLeadNineNonAlt10.val).1 = [[0, 4, 7, 10]] ∧
    (evalTower dropRule gLeadNineNonAlt10.val).1 = [[0, 4, 7, 10]] ∧
    l1AlternatesBool gLeadNineNonAlt10.val [0, 4, 7, 10] = false ∧
    (evalTower dropRule l1SplitVsRegroupDrop13.val).1 = [[0, 3, 6, 12]] ∧
    (evalTower dropRule l1RegroupVsDrop15.val).1 = [[0, 3, 6, 14]] ∧
    (evalTower expandTwoRule dExpOnly7.val).1 = [[0, 4, 7]] ∧
    l1AlternatesBool dExpOnly7.val [0, 4, 7] = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Witnesses

end ChanExplore.ParityAlt
