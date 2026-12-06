import ChanExplore.Measure2493.BaseDefs
import ChanExplore.Measure2493.PartBGates
import ChanExplore.Measure2493.NoCapUpperTheorems
import ChanExplore.Measure2493.NoCapUpperCandidates

/-!
# B 项第 2 条与第 5 条：上层形状递归保持定理、门一第 2 层破坏单调缝价链反例与门二无上限无分歧总装定理

本模块完成票 `#2493` B 项第 2 条与第 5 条的形式化证明：
1. **单步粗化形状保持**：
   - 门一单步保持 `Alternating`；在 `Joined` 上单步产出 `SeamMonotone`；
   - 门二单步在 `Alternating ∧ Joined` 上保持 `Alternating ∧ Joined`（及 `SeamMonotone`），
     在 `StrictSegs` 上保持 `StrictSegs`；
2. **逐层递归到整座规范塔（任意深度）**：
   - 门一：整座合法塔每一层恒 `Alternating`；底层为 `Zigzag` 时第 1 层恒 `Alternating ∧ SeamMonotone`；
   - 门二：底层为 `Zigzag` 时整座合法塔**每一层（第 0、1、2、... 直至塔顶）**恒 `Alternating ∧ Joined ∧ SeamMonotone`
     （若底层 `StrictSegs` 则每层皆 `StrictSegs`）；
3. **门一第 2 层破坏 `SeamMonotone` 的真实规范塔反例**：
   - 35 段严格交替共端折线 `psGate1L2_v3`，同时在 `carryNineVeto .default gate1`（处理二）与
     `carryNineFilterGate .default gate1`（处理一）上切出深度 2 规范塔：
     第 1 层满足 `Alternating ∧ SeamMonotone`（但失去 `Joined`），第 2 层满足 `Alternating` 但 `¬ SeamMonotone`；
4. **B 项第 5 条（门二下无上限三处行为消失与七种候选无分歧总装定理）**：
   - 串联门二逐层 `Alternating ∧ Joined` 归纳定理与 `#2477` 交替共端恒同定理，
     证明对门二下任意合法塔（涵盖门二全部 6 个加门规则）的**任意层段列**，
     无上限规则离线/在线离开位置均恒等于默认规则途径二 `pullbackDep?`，三处行为全部消失，
     且全部 7 种候选修法离线、在线均与现行基线逐点恒同。
-/

namespace ChanExplore.Measure2493.PartBShape

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open ChanExplore.Measure2493 ChanExplore.Measure2493.PartB

section SingleStepCoarsening

universe u
variable {P : Type u} [LinearOrder P]

private theorem mapM_option_length {α β : Type _} {f : α → Option β} {l : List α} {ys : List β}
    (h : l.mapM f = some ys) : ys.length = l.length := by
  induction l generalizing ys with
  | nil => simp at h; subst h; rfl
  | cons a t ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hf : f a with
    | none => rw [hf] at h; simp at h
    | some b =>
      rw [hf] at h
      cases ht : t.mapM f with
      | none => rw [ht] at h; simp at h
      | some bs =>
        rw [ht] at h; simp only [pure, Option.some.injEq] at h
        subst h; simp [ih ht]

private theorem mapM_option_getElem? {α β : Type _} {f : α → Option β} {l : List α} {ys : List β}
    (h : l.mapM f = some ys) (n : Nat) {a : α} {b : β}
    (ha : l[n]? = some a) (hb : ys[n]? = some b) : f a = some b := by
  induction l generalizing ys n with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hx : f x with
    | none => rw [hx] at h; simp at h
    | some y =>
      rw [hx] at h
      cases hxs : xs.mapM f with
      | none => rw [hxs] at h; simp at h
      | some ys' =>
        rw [hxs] at h; simp only [pure, Option.some.injEq] at h
        subst h
        cases n with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
          subst ha; subst hb; exact hx
        | succ m =>
          simp only [List.getElem?_cons_succ] at ha hb
          exact ih hxs m ha hb

private theorem mapM_option_mem {α β : Type _} {f : α → Option β} {l : List α} {ys : List β}
    (h : l.mapM f = some ys) {b : β} (hb : b ∈ ys) : ∃ a ∈ l, f a = some b := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hb
  have hlen := mapM_option_length h
  have hnl : n < l.length := by omega
  exact ⟨l[n]'hnl, List.getElem_mem hnl,
    mapM_option_getElem? h n (List.getElem?_eq_getElem hnl) (List.getElem?_eq_getElem hn)⟩

private theorem zip_tail_getElem? {α : Type _} (l : List α) (n : Nat)
    (h : n + 1 < l.length) :
    (l.zip l.tail)[n]? = some (l[n]'(by omega), l[n + 1]'h) := by
  have hlen : n < (l.zip l.tail).length := by simp [List.length_zip, List.length_tail]; omega
  rw [List.getElem?_eq_getElem hlen, List.getElem_zip]
  simp [List.getElem_tail]

private theorem zip_tail_length {α : Type _} (l : List α) :
    (l.zip l.tail).length = l.length - 1 := by
  simp [List.length_zip, List.length_tail]

private theorem seg_zigStart_mem_range (s : Seg P) :
    s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi := by
  cases hd : s.dir <;> simp [Seg.zigStart, hd, s.range.ordered]

private theorem seg_zigEnd_mem_range (s : Seg P) :
    s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi := by
  cases hd : s.dir <;> simp [Seg.zigEnd, hd, s.range.ordered]

/-- 门一单步保持方向交替 `Alternating`。 -/
theorem step_gate1_alternating {xs ys : List (Seg P)} {cuts : List Nat}
    (halt : Alternating xs)
    (hmap : (cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen xs p.1 p.2 .firstSegment) = some ys)
    (hg1 : ∀ p ∈ cuts.zip cuts.tail, gate1.pass xs p.1 p.2 = true) :
    Alternating ys := by
  intro n u v hu hv
  have hlen := mapM_option_length hmap
  have hlen_z := zip_tail_length cuts
  have hn1 : n + 1 < ys.length := (List.getElem?_eq_some_iff.mp hv).1
  have hn0 : n < ys.length := by omega
  have hc2 : n + 2 < cuts.length := by omega
  have hz0 := zip_tail_getElem? cuts n (by omega)
  have hz1 := zip_tail_getElem? cuts (n + 1) hc2
  set a := cuts[n]'(by omega)
  set b := cuts[n + 1]'(by omega)
  set c := cuts[n + 2]'hc2
  have hcu : BlockRule.coarsen xs a b .firstSegment = some u :=
    mapM_option_getElem? hmap n hz0 hu
  have hcv : BlockRule.coarsen xs b c .firstSegment = some v :=
    mapM_option_getElem? hmap (n + 1) hz1 hv
  have hsu := coarsen_spec hcu
  have hsv := coarsen_spec hcv
  obtain ⟨hab, hble, ha_lt, _, hudir, _, _, _, _, _⟩ := hsu
  obtain ⟨_, _, hb_lt, _, hvdir, _, _, _, _, _⟩ := hsv
  have hmem0 : (a, b) ∈ cuts.zip cuts.tail := List.mem_of_getElem? hz0
  have hodd : (b - a) % 2 = 1 := ((gate1_iff_odd_not_reversed hab hble).mp (hg1 (a, b) hmem0)).1
  have h0_lt : 0 < xs.length := by omega
  have hda := alternating_dir_at halt ha_lt h0_lt
  have hdb := alternating_dir_at halt hb_lt h0_lt
  rw [hudir, hvdir, hda, hdb]
  by_cases hpa : a % 2 = 0
  · have hpb : b % 2 ≠ 0 := by omega
    simp only [hpa, hpb, ↓reduceIte]
    cases (xs[0]'h0_lt).dir <;> decide
  · have hpb : b % 2 = 0 := by omega
    simp only [hpa, hpb, ↓reduceIte]
    cases (xs[0]'h0_lt).dir <;> decide

/-- 门一单步在 `Joined` 上导出单调缝价链 `SeamMonotone`。 -/
theorem step_gate1_seamMonotone {xs ys : List (Seg P)} {cuts : List Nat}
    (hjoin : Joined xs)
    (hmap : (cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen xs p.1 p.2 .firstSegment) = some ys)
    (hg1 : ∀ p ∈ cuts.zip cuts.tail, gate1.pass xs p.1 p.2 = true) :
    SeamMonotone ys := by
  by_cases hemp : ys = []
  · exact Or.inl hemp
  · right
    have hpos : 0 < ys.length := List.length_pos_of_ne_nil hemp
    have hlen := mapM_option_length hmap
    have hlen_z := zip_tail_length cuts
    have hclen : ys.length + 1 = cuts.length := by omega
    -- 辅助：对任意 i < ys.length，cuts[i] < cuts[i+1] ≤ xs.length
    have hbounds : ∀ (i : Nat) (hi : i < ys.length),
        cuts[i]'(by omega) < cuts[i + 1]'(by omega) ∧ cuts[i + 1]'(by omega) ≤ xs.length := by
      intro i hi
      have hzi := zip_tail_getElem? cuts i (by omega)
      have hyi := List.getElem?_eq_getElem hi
      have hci := mapM_option_getElem? hmap i hzi hyi
      have hsi := coarsen_spec hci
      exact ⟨hsi.1, hsi.2.1⟩
    have hlast_pos : 0 < cuts[ys.length]'(by omega) ∧ cuts[ys.length]'(by omega) ≤ xs.length := by
      have hb := hbounds (ys.length - 1) (by omega)
      have heq : ys.length - 1 + 1 = ys.length := by omega
      simp only [heq] at hb
      exact ⟨by omega, hb.2⟩
    let p : Nat → P := fun n =>
      if h : n < ys.length then
        (xs[cuts[n]'(by omega)]'(by have := hbounds n h; omega)).zigStart
      else
        (xs[(cuts[ys.length]'(by omega)) - 1]'(by omega)).zigEnd
    refine ⟨p, ?_⟩
    intro i s hs
    have hi : i < ys.length := (List.getElem?_eq_some_iff.mp hs).1
    have hzi := zip_tail_getElem? cuts i (by omega)
    have hci : BlockRule.coarsen xs (cuts[i]'(by omega)) (cuts[i + 1]'(by omega)) .firstSegment = some s :=
      mapM_option_getElem? hmap i hzi hs
    obtain ⟨hab, hble, ha_lt, hb1_lt, hsdir, _, halo, hahi, hblo, hbhi⟩ := coarsen_spec hci
    have hpi : p i = (xs[cuts[i]'(by omega)]'ha_lt).zigStart := by
      simp only [p, hi, ↓reduceDIte]
    have hpi1 : p (i + 1) = (xs[(cuts[i + 1]'(by omega)) - 1]'hb1_lt).zigEnd := by
      by_cases hi1 : i + 1 < ys.length
      · simp only [p, hi1, ↓reduceDIte]
        have hb_lt : cuts[i + 1]'(by omega) < xs.length := by
          have := hbounds (i + 1) hi1; omega
        have hstep := hjoin (List.getElem?_eq_getElem hb1_lt)
          (by rw [show (cuts[i + 1]'(by omega)) - 1 + 1 = cuts[i + 1]'(by omega) by omega]; exact List.getElem?_eq_getElem hb_lt)
        exact hstep.symm
      · simp only [p, hi1, ↓reduceDIte]
        have heq : i + 1 = ys.length := by omega
        simp [heq]
    have hmem_a := seg_zigStart_mem_range (xs[cuts[i]'(by omega)]'ha_lt)
    have hmem_b := seg_zigEnd_mem_range (xs[(cuts[i + 1]'(by omega)) - 1]'hb1_lt)
    have hgp := hg1 (cuts[i]'(by omega), cuts[i + 1]'(by omega)) (List.mem_of_getElem? hzi)
    unfold gate1 gate1Pass at hgp
    simp only [List.getElem?_eq_getElem ha_lt, List.getElem?_eq_getElem hb1_lt,
      Bool.and_eq_true] at hgp
    have hmon := hgp.2
    refine ⟨by rw [hpi]; exact le_trans halo hmem_a.1,
      by rw [hpi]; exact le_trans hmem_a.2 hahi,
      by rw [hpi1]; exact le_trans hblo hmem_b.1,
      by rw [hpi1]; exact le_trans hmem_b.2 hbhi, ?_⟩
    rw [hsdir, hpi, hpi1]
    cases hd : (xs[cuts[i]'(by omega)]'ha_lt).dir
    · rw [hd] at hmon; exact of_decide_eq_true hmon
    · rw [hd] at hmon; exact of_decide_eq_true hmon

/-- 门二单步在 `Alternating ∧ Joined` 上严格保持 `Alternating ∧ Joined`。 -/
theorem step_gate2_alt_joined {xs ys : List (Seg P)} {cuts : List Nat}
    (halt : Alternating xs) (hjoin : Joined xs)
    (hmap : (cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen xs p.1 p.2 .firstSegment) = some ys)
    (hg2 : ∀ p ∈ cuts.zip cuts.tail, gate2.pass xs p.1 p.2 = true) :
    Alternating ys ∧ Joined ys := by
  have hg1 : ∀ p ∈ cuts.zip cuts.tail, gate1.pass xs p.1 p.2 = true :=
    fun p hp => gate1_of_gate2 (hg2 p hp)
  refine ⟨step_gate1_alternating halt hmap hg1, ?_⟩
  intro n u v hu hv
  have hlen := mapM_option_length hmap
  have hlen_z := zip_tail_length cuts
  have hn1 : n + 1 < ys.length := (List.getElem?_eq_some_iff.mp hv).1
  have hc2 : n + 2 < cuts.length := by omega
  have hz0 := zip_tail_getElem? cuts n (by omega)
  have hz1 := zip_tail_getElem? cuts (n + 1) hc2
  set a := cuts[n]'(by omega)
  set b := cuts[n + 1]'(by omega)
  set c := cuts[n + 2]'hc2
  have hcu : BlockRule.coarsen xs a b .firstSegment = some u :=
    mapM_option_getElem? hmap n hz0 hu
  have hcv : BlockRule.coarsen xs b c .firstSegment = some v :=
    mapM_option_getElem? hmap (n + 1) hz1 hv
  obtain ⟨hab, hble, ha_lt, hb1_lt, _, _, _, _, _, _⟩ := coarsen_spec hcu
  obtain ⟨hbc, hcle, hb_lt, hc1_lt, _, _, _, _, _, _⟩ := coarsen_spec hcv
  have h2u := hg2 (a, b) (List.mem_of_getElem? hz0)
  have h2v := hg2 (b, c) (List.mem_of_getElem? hz1)
  unfold gate2 gate2Pass at h2u h2v
  simp only [List.getElem?_eq_getElem ha_lt, List.getElem?_eq_getElem hb1_lt,
    List.getElem?_eq_getElem hb_lt, List.getElem?_eq_getElem hc1_lt,
    hcu, hcv, Bool.and_eq_true, decide_eq_true_eq] at h2u h2v
  have hstep := hjoin (List.getElem?_eq_getElem hb1_lt)
    (by rw [show b - 1 + 1 = b by omega]; exact List.getElem?_eq_getElem hb_lt)
  exact h2u.2.2.trans (hstep.trans h2v.2.1.symm)

/-- 任意单步粗化保持 `StrictSegs`（每块凸包包含首段非退化区间）。 -/
theorem step_strictSegs {xs ys : List (Seg P)} {cuts : List Nat}
    (hstr : StrictSegs xs)
    (hmap : (cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen xs p.1 p.2 .firstSegment) = some ys) :
    StrictSegs ys := by
  intro u hu
  obtain ⟨p, _, hcp⟩ := mapM_option_mem hmap hu
  obtain ⟨_, _, hi, _, _, _, halo, hahi, _, _⟩ := coarsen_spec hcp
  exact lt_of_le_of_lt halo (lt_of_lt_of_le (hstr _ (List.getElem_mem hi)) hahi)

private theorem ascend_mapM {s up : Stage P} {raw localCuts : List Nat}
    (h : s.ascend .firstSegment raw = some (localCuts, up)) :
    (localCuts.zip localCuts.tail).mapM
      (fun p => BlockRule.coarsen s.items p.1 p.2 .firstSegment) = some up.items := by
  unfold Stage.ascend at h
  split at h
  · cases h
  · simp only [Option.bind_eq_bind] at h
    cases hm : ((raw.map fun j => s.raw.idxOf j).zip (raw.map fun j => s.raw.idxOf j).tail).mapM
        (fun p => BlockRule.coarsen s.items p.1 p.2 .firstSegment) with
    | none => rw [hm] at h; cases h
    | some blocks =>
      rw [hm] at h
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2; exact hm

end SingleStepCoarsening

/-! ## §2 逐层递归到整座合法塔（任意深度） -/

section TowerInduction

universe u
variable {P : Type u} [LinearOrder P]

/-- 若塔 `t` 在 `ValidDecomp` 下合法，且规则 `r` 保证有评分的块均过门 `g`，则塔满足 `AllBlocksPassGate g t`。 -/
theorem allBlocksPassGate_of_valid {r : BlockRule.{u}} {g : BlockGate.{u}}
    {dir : CoarseDirPolicy} {base : AltSeq P}
    (hsound : ∀ (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat),
      (r.rank k xs past i j).isSome = true → g.pass xs i j = true)
    {t : LevelTower r dir base} (hvd : ValidDecomp t = true) :
    AllBlocksPassGate g t := by
  unfold ValidDecomp at hvd
  cases hst : t.stages? with
  | none => simp [hst] at hvd
  | some pair =>
    obtain ⟨levels, top⟩ := pair
    rw [hst] at hvd
    refine ⟨levels, top, hst, ?_⟩
    intro entry hent p hp
    obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp hent
    have hme : (entry, idx) ∈ levels.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hlt, heq])
    have he_ok := List.all_eq_true.mp hvd (entry, idx) hme
    obtain ⟨pidx, hplt, hpeq⟩ := List.mem_iff_getElem.mp hp
    have hmp : (p, pidx) ∈ (entry.2.zip entry.2.tail).zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hplt, hpeq])
    have hp_ok := List.all_eq_true.mp he_ok (p, pidx) hmp
    exact hsound idx entry.1.items (entry.2.take pidx).reverse p.1 p.2 hp_ok

private theorem realize_gate1_alternating (s : Stage P) (rows : List (List Nat))
    (levels : List (Stage P × List Nat)) (top : Stage P)
    (hreal : realize .firstSegment s rows = some (levels, top))
    (halt : Alternating s.items)
    (hg1 : ∀ entry ∈ levels, ∀ p ∈ entry.2.zip entry.2.tail, gate1.pass entry.1.items p.1 p.2 = true) :
    (∀ entry ∈ levels, Alternating entry.1.items) ∧ Alternating top.items := by
  induction rows generalizing s levels top with
  | nil =>
    simp only [realize, Option.some.injEq, Prod.mk.injEq] at hreal
    obtain ⟨rfl, rfl⟩ := hreal
    exact ⟨(by intro e he; cases he), halt⟩
  | cons row rest ih =>
    unfold realize at hreal
    simp only [Option.bind_eq_bind] at hreal
    cases ha : s.ascend .firstSegment row with
    | none => rw [ha] at hreal; cases hreal
    | some pair1 =>
      obtain ⟨cuts, up⟩ := pair1
      rw [ha] at hreal; simp only [Option.bind_some] at hreal
      cases hr : realize .firstSegment up rest with
      | none => rw [hr] at hreal; cases hreal
      | some pair2 =>
        obtain ⟨lv2, top2⟩ := pair2
        rw [hr] at hreal; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        have hup_alt : Alternating up.items :=
          step_gate1_alternating halt (ascend_mapM ha)
            (fun p hp => hg1 (s, cuts) (by simp) p hp)
        have hih := ih up lv2 top2 hr hup_alt (fun e he => hg1 e (by simp [he]))
        refine ⟨?_, hih.2⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact halt
        · exact hih.1 e he'

/-- **门一任意层方向交替定理**：若塔 `t` 每层每块皆通过门一，则塔中每一层（含第 0 层与塔顶）恒 `Alternating`。 -/
theorem tower_gate1_all_stages_alternating {r : BlockRule.{u}} {base : AltSeq P}
    {t : LevelTower r .firstSegment base}
    (hall : AllBlocksPassGate gate1.{u} t) :
    ∀ stages, allStagesOf t = some stages → ∀ st ∈ stages, Alternating st.items := by
  obtain ⟨levels, top, hst, hg1⟩ := hall
  have hres := realize_gate1_alternating (Stage.bottom base) t.cuts levels top hst
    (alternating_of_altSeq base) hg1
  intro stages hstages st hmem
  unfold allStagesOf at hstages
  rw [hst] at hstages
  simp only [Option.map_some, Option.some.injEq] at hstages
  subst hstages
  rcases List.mem_append.mp hmem with h1 | h2
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
    exact hres.1 e he
  · simp only [List.mem_singleton] at h2; subst h2; exact hres.2

/-- **门一第 1 层形状定理**：底层为 `Zigzag P` 且每块通过门一时，若存在第 1 层，
    第 1 层恒满足 `Alternating ∧ SeamMonotone`。 -/
theorem tower_gate1_level1_alt_seamMonotone {r : BlockRule.{u}} {z : Zigzag P}
    {t : LevelTower r .firstSegment z.val}
    (hall : AllBlocksPassGate gate1.{u} t) :
    ∀ ys, level1Of t = some ys → Alternating ys ∧ SeamMonotone ys := by
  obtain ⟨levels, top, hst, hg1⟩ := hall
  intro ys hlv1
  unfold level1Of at hlv1
  rw [hst] at hlv1
  unfold LevelTower.stages? at hst
  cases hrows : t.cuts with
  | nil =>
    rw [hrows] at hst
    simp only [realize, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨rfl, _⟩ := hst
    simp at hlv1
  | cons r0 rest =>
    rw [hrows] at hst
    unfold realize at hst
    simp only [Option.bind_eq_bind] at hst
    cases ha : (Stage.bottom z.val).ascend .firstSegment r0 with
    | none => rw [ha] at hst; cases hst
    | some pair1 =>
      obtain ⟨cuts0, up1⟩ := pair1
      rw [ha] at hst; simp only [Option.bind_some] at hst
      cases hr : realize .firstSegment up1 rest with
      | none => rw [hr] at hst; cases hst
      | some pair2 =>
        obtain ⟨lv2, top2⟩ := pair2
        rw [hr] at hst; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hst
        obtain ⟨rfl, rfl⟩ := hst
        have hmap0 := ascend_mapM ha
        have hg1_0 : ∀ p ∈ cuts0.zip cuts0.tail, gate1.pass z.val.items p.1 p.2 = true :=
          fun p hp => hg1 (Stage.bottom z.val, cuts0) (by simp) p hp
        have hup1_alt : Alternating up1.items :=
          step_gate1_alternating (alternating_of_altSeq z.val) hmap0 hg1_0
        have hup1_sm : SeamMonotone up1.items :=
          step_gate1_seamMonotone (joined_of_zigzag z) hmap0 hg1_0
        have hys_eq : ys = up1.items := by
          cases lv2 with
          | nil =>
            cases rest with
            | nil =>
              simp only [realize, Option.some.injEq, Prod.mk.injEq] at hr
              obtain ⟨_, htop⟩ := hr
              simp at hlv1; rw [← hlv1, ← htop]
            | cons r1 rs =>
              unfold realize at hr; simp only [Option.bind_eq_bind] at hr
              cases ha1 : up1.ascend .firstSegment r1 with
              | none => rw [ha1] at hr; cases hr
              | some p1 =>
                rw [ha1] at hr; simp only [Option.bind_some] at hr
                cases hr1 : realize .firstSegment p1.2 rs with
                | none => rw [hr1] at hr; cases hr
                | some p2 => rw [hr1] at hr; simp at hr
          | cons e2 rest2 =>
            cases rest with
            | nil => simp [realize] at hr
            | cons r1 rs =>
              unfold realize at hr; simp only [Option.bind_eq_bind] at hr
              cases ha1 : up1.ascend .firstSegment r1 with
              | none => rw [ha1] at hr; cases hr
              | some p1 =>
                rw [ha1] at hr; simp only [Option.bind_some] at hr
                cases hr1 : realize .firstSegment p1.2 rs with
                | none => rw [hr1] at hr; cases hr
                | some p2 =>
                  rw [hr1] at hr; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hr
                  have he2 : (up1, p1.1) = e2 := (List.cons.inj hr.1).1
                  simp at hlv1
                  rw [← hlv1, ← he2]
        rw [hys_eq]
        exact ⟨hup1_alt, hup1_sm⟩

private theorem realize_gate2_alt_joined (s : Stage P) (rows : List (List Nat))
    (levels : List (Stage P × List Nat)) (top : Stage P)
    (hreal : realize .firstSegment s rows = some (levels, top))
    (halt : Alternating s.items) (hjoin : Joined s.items)
    (hg2 : ∀ entry ∈ levels, ∀ p ∈ entry.2.zip entry.2.tail, gate2.pass entry.1.items p.1 p.2 = true) :
    (∀ entry ∈ levels, Alternating entry.1.items ∧ Joined entry.1.items) ∧
    (Alternating top.items ∧ Joined top.items) := by
  induction rows generalizing s levels top with
  | nil =>
    simp only [realize, Option.some.injEq, Prod.mk.injEq] at hreal
    obtain ⟨rfl, rfl⟩ := hreal
    exact ⟨(by intro e he; cases he), ⟨halt, hjoin⟩⟩
  | cons row rest ih =>
    unfold realize at hreal
    simp only [Option.bind_eq_bind] at hreal
    cases ha : s.ascend .firstSegment row with
    | none => rw [ha] at hreal; cases hreal
    | some pair1 =>
      obtain ⟨cuts, up⟩ := pair1
      rw [ha] at hreal; simp only [Option.bind_some] at hreal
      cases hr : realize .firstSegment up rest with
      | none => rw [hr] at hreal; cases hreal
      | some pair2 =>
        obtain ⟨lv2, top2⟩ := pair2
        rw [hr] at hreal; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        have hup := step_gate2_alt_joined halt hjoin (ascend_mapM ha)
          (fun p hp => hg2 (s, cuts) (by simp) p hp)
        have hih := ih up lv2 top2 hr hup.1 hup.2 (fun e he => hg2 e (by simp [he]))
        refine ⟨?_, hih.2⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨halt, hjoin⟩
        · exact hih.1 e he'

private theorem realize_strictSegs (s : Stage P) (rows : List (List Nat))
    (levels : List (Stage P × List Nat)) (top : Stage P)
    (hreal : realize .firstSegment s rows = some (levels, top))
    (hstr : StrictSegs s.items) :
    (∀ entry ∈ levels, StrictSegs entry.1.items) ∧ StrictSegs top.items := by
  induction rows generalizing s levels top with
  | nil =>
    simp only [realize, Option.some.injEq, Prod.mk.injEq] at hreal
    obtain ⟨rfl, rfl⟩ := hreal
    exact ⟨(by intro e he; cases he), hstr⟩
  | cons row rest ih =>
    unfold realize at hreal
    simp only [Option.bind_eq_bind] at hreal
    cases ha : s.ascend .firstSegment row with
    | none => rw [ha] at hreal; cases hreal
    | some pair1 =>
      obtain ⟨cuts, up⟩ := pair1
      rw [ha] at hreal; simp only [Option.bind_some] at hreal
      cases hr : realize .firstSegment up rest with
      | none => rw [hr] at hreal; cases hreal
      | some pair2 =>
        obtain ⟨lv2, top2⟩ := pair2
        rw [hr] at hreal; simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hreal
        obtain ⟨rfl, rfl⟩ := hreal
        have hup := step_strictSegs hstr (ascend_mapM ha)
        have hih := ih up lv2 top2 hr hup
        refine ⟨?_, hih.2⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact hstr
        · exact hih.1 e he'

/-- **门二全层递归不变定理**：底层为 `Zigzag P` 且塔每层每块皆通过门二时，
    塔中**每一层（第 0、1、2、... 直至塔顶）**恒满足 `Alternating ∧ Joined ∧ SeamMonotone`；
    且若底层无平段（`StrictSegs`），则每一层皆无平段。 -/
theorem tower_gate2_all_stages_alt_joined {r : BlockRule.{u}} {z : Zigzag P}
    {t : LevelTower r .firstSegment z.val}
    (hall : AllBlocksPassGate gate2.{u} t) :
    ∀ stages, allStagesOf t = some stages →
      ∀ st ∈ stages, Alternating st.items ∧ Joined st.items ∧ SeamMonotone st.items := by
  obtain ⟨levels, top, hst, hg2⟩ := hall
  have hres := realize_gate2_alt_joined (Stage.bottom z.val) t.cuts levels top hst
    (alternating_of_altSeq z.val) (joined_of_zigzag z) hg2
  intro stages hstages st hmem
  unfold allStagesOf at hstages
  rw [hst] at hstages
  simp only [Option.map_some, Option.some.injEq] at hstages
  subst hstages
  rcases List.mem_append.mp hmem with h1 | h2
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
    have h := hres.1 e he
    exact ⟨h.1, h.2, seamMonotone_of_joined h.2⟩
  · simp only [List.mem_singleton] at h2; subst h2
    exact ⟨hres.2.1, hres.2.2, seamMonotone_of_joined hres.2.2⟩

theorem tower_all_stages_strictSegs {r : BlockRule.{u}} {base : AltSeq P}
    {t : LevelTower r .firstSegment base}
    (hstr : StrictSegs base.items) :
    ∀ stages, allStagesOf t = some stages → ∀ st ∈ stages, StrictSegs st.items := by
  intro stages hstages st hmem
  unfold allStagesOf at hstages
  cases hst : t.stages? with
  | none => rw [hst] at hstages; cases hstages
  | some pair =>
    obtain ⟨levels, top⟩ := pair
    rw [hst] at hstages; simp only [Option.map_some, Option.some.injEq] at hstages
    subst hstages
    have hres := realize_strictSegs (Stage.bottom base) t.cuts levels top hst hstr
    rcases List.mem_append.mp hmem with h1 | h2
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      exact hres.1 e he
    · simp only [List.mem_singleton] at h2; subst h2; exact hres.2

end TowerInduction

/-! ## §3 门一第 2 层破坏 `SeamMonotone` 的真实规范塔反例（35 段严格折线） -/

section Gate1Level2Counterexample

/-- 35 段严格交替共端折线：在默认九段加门一的处理二（Veto）与处理一（Filter）下均产生深度 2 规范塔，
    第 1 层 `Alternating ∧ SeamMonotone`（但 `¬ Joined`），第 2 层 `Alternating ∧ ¬ SeamMonotone`。 -/
def psGate1L2 : List Nat :=
  [0, 10, 2, 12, 11, 12, 4, 10, 6, 20, 16, 28, 13, 15, 14, 36,
   22, 28, 22, 35, 30, 34, 31, 35, 32, 42, 39, 40, 31, 35, 33, 48, 45, 47, 43, 44]

def zigGate1L2 : Zigzag Nat :=
  mkZigzagNat psGate1L2 (by decide +kernel) (by decide +kernel)

def c0Gate1L2 : CutChain zigGate1L2.val.items.length :=
  mkCutChain _ [0, 3, 6, 9, 12, 15, 22, 25, 28, 31, 34] (by decide) (by decide) (by decide)

def c1Gate1L2 : CutChain zigGate1L2.val.items.length :=
  mkCutChain _ [0, 9, 22, 31] (by decide) (by decide) (by decide)

def towerGate1L2_Veto :
    LevelTower (carryNineVeto .default gate1.{0}) .firstSegment zigGate1L2.val :=
  mkTower2 (carryNineVeto .default gate1.{0}) zigGate1L2.val c0Gate1L2 c1Gate1L2
    (by decide) rfl rfl (by decide +kernel)

def towerGate1L2_Filter :
    LevelTower (carryNineFilterGate .default gate1.{0}) .firstSegment zigGate1L2.val :=
  mkTower2 (carryNineFilterGate .default gate1.{0}) zigGate1L2.val c0Gate1L2 c1Gate1L2
    (by decide) rfl rfl (by decide +kernel)

def ysGate1L2_L1 : List (Seg Nat) := (level1Of towerGate1L2_Veto).getD []
def ysGate1L2_L2 : List (Seg Nat) := (level2Of towerGate1L2_Veto).getD []

set_option maxHeartbeats 16000000 in
/-- **门一第 2 层反例定理**：
    在严格交替共端 35 段折线 `zigGate1L2` 上，默认九段规则加门一的处理二（Veto）与处理一（Filter）
    均产生相同的深度 2 局部规范塔：
    1. 第 1 层满足 `Alternating ∧ SeamMonotone`，但失去 `Joined`；
    2. 第 2 层段列为 `[up[0,20], down[13,36], up[31,48]]`，满足 `Alternating`，
       但因首段上沿 `20 < 31`（第三段下沿）且中段向下，违反 `SeamMonotone`。 -/
theorem gate1_level2_breaks_seamMonotone :
    StrictSegs zigGate1L2.val.items ∧
    ValidDecomp towerGate1L2_Veto = true ∧
    IsLocalCanonical towerGate1L2_Veto = true ∧
    ValidDecomp towerGate1L2_Filter = true ∧
    IsLocalCanonical towerGate1L2_Filter = true ∧
    Alternating ysGate1L2_L1 ∧
    SeamMonotone ysGate1L2_L1 ∧
    ¬ Joined ysGate1L2_L1 ∧
    Alternating ysGate1L2_L2 ∧
    ¬ SeamMonotone ysGate1L2_L2 := by
  have hstr : StrictSegs zigGate1L2.val.items := by decide +kernel
  have hvV : ValidDecomp towerGate1L2_Veto = true := by decide +kernel
  have hcV : IsLocalCanonical towerGate1L2_Veto = true := by decide +kernel
  have hvF : ValidDecomp towerGate1L2_Filter = true := by decide +kernel
  have hcF : IsLocalCanonical towerGate1L2_Filter = true := by decide +kernel
  have hallV : AllBlocksPassGate gate1.{0} towerGate1L2_Veto :=
    allBlocksPassGate_of_valid (fun k xs p i j h =>
      (vetoGateRule_aligned (carryNineRule .default) gate1.{0}).gateSound k xs p i j h) hvV
  have hlv1_eq : level1Of towerGate1L2_Veto = some ysGate1L2_L1 := by decide +kernel
  have hlv1 := tower_gate1_level1_alt_seamMonotone hallV ysGate1L2_L1 hlv1_eq
  have hnotj : ¬ Joined ysGate1L2_L1 := by
    intro hj
    have h0 : ysGate1L2_L1[2]? = some (ysGate1L2_L1[2]'(by decide +kernel)) := by decide +kernel
    have h1 : ysGate1L2_L1[3]? = some (ysGate1L2_L1[3]'(by decide +kernel)) := by decide +kernel
    have heq := hj h0 h1
    exact absurd heq (by decide +kernel)
  have hlv2_alt : Alternating ysGate1L2_L2 := by
    have hst : ∃ stages, allStagesOf towerGate1L2_Veto = some stages ∧
        ∃ st ∈ stages, st.items = ysGate1L2_L2 := by
      refine ⟨(allStagesOf towerGate1L2_Veto).get (by decide +kernel),
        (Option.some_get (by decide +kernel)).symm,
        ((allStagesOf towerGate1L2_Veto).get (by decide +kernel))[2]'(by decide +kernel),
        List.getElem_mem (by decide +kernel), by decide +kernel⟩
    obtain ⟨stages, hstages, st, hmem, hitems⟩ := hst
    rw [← hitems]
    exact tower_gate1_all_stages_alternating hallV stages hstages st hmem
  have hlv2_not_sm : ¬ SeamMonotone ysGate1L2_L2 := by
    have hs0 : ysGate1L2_L2[0]? = some (ysGate1L2_L2[0]'(by decide +kernel)) := by decide +kernel
    have hs1 : ysGate1L2_L2[1]? = some (ysGate1L2_L2[1]'(by decide +kernel)) := by decide +kernel
    have hs2 : ysGate1L2_L2[2]? = some (ysGate1L2_L2[2]'(by decide +kernel)) := by decide +kernel
    exact not_seamMonotone_of_mid_down_jump hs0 hs1 hs2 (by decide +kernel) (by decide +kernel)
  exact ⟨hstr, hvV, hcV, hvF, hcF, hlv1.1, hlv1.2, hnotj, hlv2_alt, hlv2_not_sm⟩

end Gate1Level2Counterexample

/-! ## §4 B 项第 5 条：门二下无上限三处行为消失与七种候选全层无分歧总装定理 -/

section NoCapGate2Unification

open Chan.Proofs.Fm10bExpandBranch
open ChanExplore.NoCapUpper

private theorem to_fm10b_alt {P : Type _} [LinearOrder P] {xs : List (Seg P)}
    (h : ChanExplore.Measure2493.Alternating xs) :
    Chan.Proofs.Fm10bExpandBranch.Alternating xs :=
  fun _ _ _ h1 h2 => h h1 h2

private theorem to_fm10b_joined {P : Type _} [LinearOrder P] {xs : List (Seg P)}
    (h : ChanExplore.Measure2493.Joined xs) :
    Chan.Proofs.Fm10bExpandBranch.Joined xs :=
  fun _ _ _ h1 h2 => h h1 h2

/-- **B 项第 5 条总装定理（门二全层无分歧定理）**：
    对任意 `Type 0` 交替共端折线 `z : Zigzag P` 与任意每层每块均通过门二的合法塔 `t`
    （涵盖 `noCapVeto gate2`、`noCapFilterGate gate2`、`carryNineVeto _ gate2`、
    `carryNineFilterGate _ gate2`、`sameLevel0Veto _ gate2`、`sameLevel0FilterGate gate2` 全部 6 规则），
    对塔中**每一层**段列 `st`（第 0、1、2、... 直至塔顶），`#2477` 交替共端前提均自动成立，从而：
    1. 离线离开位置恒等于默认规则途径二 `pullbackDep?`；
    2. 在线离开位置恒等于默认规则途径二 `pullbackDep?`；
    3. 任一离线命中必走 `.viaThird`、满足 `k + 1 = z.stop` 且扩展标志为真时必为同侧扩展
       （无上限三处行为在每一层彻底消失）；
    4. 任意候选策略 `(sp, cp, sameSide)`（涵盖 `#2477` 全部七种候选修法）的离线与在线扫描结果，
       均与现行基线 `scanHitB?`、`onlineScanHitB?` 逐点恒等。 -/
theorem gate2_tower_all_stages_noCap_unified {P : Type} [LinearOrder P]
    {r : BlockRule.{0}} {z : Zigzag P} {t : LevelTower r .firstSegment z.val}
    (hall : AllBlocksPassGate gate2.{0} t) :
    ∀ stages, allStagesOf t = some stages → ∀ st ∈ stages,
      (∀ seed, noCapDepOffline? st.items seed = pullbackDep? st.items seed) ∧
      (∀ seed, noCapDepOnline? st.items seed = pullbackDep? st.items seed) ∧
      (∀ seed req hit, scanHitB? st.items seed req = some hit →
        hit.branch = .viaThird ∧ hit.k + 1 = hit.z.stop ∧
        (hit.hasExp = true → hasSameSideExpansionAfter st.items hit.z hit.side hit.k = true)) ∧
      (∀ (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) (seed : Nat) (req : Bool),
        scanHitCand? sp cp sameSide st.items seed req = scanHitB? st.items seed req ∧
        onlineScanHitCand? sp cp sameSide st.items seed req = onlineScanHitB? st.items seed req) := by
  intro stages hstages st hmem
  have hshape := tower_gate2_all_stages_alt_joined hall stages hstages st hmem
  have halt := to_fm10b_alt hshape.1
  have hjoin := to_fm10b_joined hshape.2.1
  refine ⟨fun seed => dep_eq_on_zigzag_offline halt hjoin,
    fun seed => dep_eq_on_zigzag_online halt hjoin,
    fun seed req hit hh => zigzag_hit_props halt hjoin hh,
    fun sp cp sameSide seed req =>
      ⟨cand_eq_scanHitB_on_zigzag sp cp sameSide halt hjoin,
       cand_online_eq_on_zigzag sp cp sameSide halt hjoin⟩⟩

/-- 推论：无上限处理二加门二（`noCapVeto gate2`）的任意规范塔，每一层无上限三处行为与七种候选均无分歧。 -/
theorem noCapVeto_gate2_all_stages_unified {P : Type} [LinearOrder P]
    {z : Zigzag P} (t : LocalCanonicalDecomp (noCapVeto gate2.{0}) .firstSegment z.val) :
    ∀ stages, allStagesOf t.val = some stages → ∀ st ∈ stages,
      (∀ seed, noCapDepOffline? st.items seed = pullbackDep? st.items seed) ∧
      (∀ seed, noCapDepOnline? st.items seed = pullbackDep? st.items seed) ∧
      (∀ (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) (seed : Nat) (req : Bool),
        scanHitCand? sp cp sameSide st.items seed req = scanHitB? st.items seed req ∧
        onlineScanHitCand? sp cp sameSide st.items seed req = onlineScanHitB? st.items seed req) := by
  have hall : AllBlocksPassGate gate2.{0} t.val :=
    allBlocksPassGate_of_valid
      (fun k xs p i j h => (vetoGateRule_aligned noCapRule gate2.{0}).gateSound k xs p i j h)
      t.property.1
  intro stages hstages st hmem
  have hu := gate2_tower_all_stages_noCap_unified hall stages hstages st hmem
  exact ⟨hu.1, hu.2.1, hu.2.2.2⟩

/-- 推论：无上限处理一加门二（`noCapFilterGate gate2`）的任意规范塔，每一层无上限三处行为与七种候选均无分歧。 -/
theorem noCapFilter_gate2_all_stages_unified {P : Type} [LinearOrder P]
    {z : Zigzag P} (t : LocalCanonicalDecomp (noCapFilterGate gate2.{0}) .firstSegment z.val) :
    ∀ stages, allStagesOf t.val = some stages → ∀ st ∈ stages,
      (∀ seed, noCapDepOffline? st.items seed = pullbackDep? st.items seed) ∧
      (∀ seed, noCapDepOnline? st.items seed = pullbackDep? st.items seed) ∧
      (∀ (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) (seed : Nat) (req : Bool),
        scanHitCand? sp cp sameSide st.items seed req = scanHitB? st.items seed req ∧
        onlineScanHitCand? sp cp sameSide st.items seed req = onlineScanHitB? st.items seed req) := by
  have hall : AllBlocksPassGate gate2.{0} t.val :=
    allBlocksPassGate_of_valid
      (fun k xs p i j h => (noCapFilterGate_aligned gate2_laws).gateSound k xs p i j h)
      t.property.1
  intro stages hstages st hmem
  have hu := gate2_tower_all_stages_noCap_unified hall stages hstages st hmem
  exact ⟨hu.1, hu.2.1, hu.2.2.2⟩

end NoCapGate2Unification

end ChanExplore.Measure2493.PartBShape
