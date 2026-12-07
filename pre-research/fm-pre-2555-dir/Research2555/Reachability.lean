import Chan.Defs.Level.SameLevel
import Chan.Defs.Level.SameLevelSearchLead
import Chan.Defs.Level.CarryNine
import Chan.Defs.Level.NoCap
import Chan.Defs.Level.CleanSplit
import Chan.Defs.Level.Canonical
import Chan.Defs.Alt.Zigzag
import Chan.Proofs.CanonicalTowerBase
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.SameLevelSearchLead
import Research2555.Defs
import Research2555.Structure

namespace Research2555.Reachability

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open Chan.Proofs.SameLevelSearchLead Research2555 Research2555.Structure

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

universe u

private def mkSeg (i : Nat) (a b : Int) : Seg Int :=
  ⟨if a < b then .up else .down,
   ⟨min a b, max a b, le_trans (min_le_left ..) (le_max_left ..)⟩,
   ⟨i, i, le_rfl⟩, a, b,
   ⟨min_le_left .., le_max_left ..⟩,
   ⟨min_le_right .., le_max_right ..⟩⟩

private def segsOfPath (path : List Int) : List (Seg Int) :=
  (path.zip path.tail).zipIdx.map fun ((a, b), i) => mkSeg i a b

private def trueJudge : StrengthJudge Int := fun _ _ _ _ => true

/-! ### 1. 不可达定理族（`sameLevelRule`、`sameLevelSearchLeadRule`、`noCapRule`） -/

section ImpossibilityTheorems

variable {P : Type u} [LinearOrder P]

/-- 辅助：`StageLedger.completed` 为空时，任意读法下 `firstPointWith` 恒为 `false`。 -/
private theorem firstPointWith_eq_false_of_no_completed
    {rL rC : DirReader P} {d : Decomposition P} {judge : StrengthJudge P} {side : Dir} {cut : Nat}
    (h : d.ledger.completed = []) :
    firstPointWith rL rC d judge side cut = false := by
  unfold firstPointWith
  rw [h]
  simp

/-- 辅助：规则在 `d.depth` 层 `rank` 恒为 `none` 时，`completed` 必为空，故 `firstPointWith` 恒为 `false`。 -/
private theorem firstPointWith_eq_false_of_rank_none
    {rL rC : DirReader P} {d : Decomposition P} {judge : StrengthJudge P} {side : Dir} {cut : Nat}
    (hnone : ∀ past i j, d.rule.rank d.depth d.steps past i j = none) :
    firstPointWith rL rC d judge side cut = false := by
  apply firstPointWith_eq_false_of_no_completed
  cases hc : d.ledger.completed with
  | nil => rfl
  | cons b bs =>
    exfalso
    have hal := d.ledger.aligned
    rw [hc] at hal
    have hne : (d.marks.zip d.marks.tail) ≠ [] := by
      intro hem; rw [hem] at hal; simp at hal
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
    have hidx : ∃ q ∈ (d.marks.zip d.marks.tail).zipIdx, q.1 = p := by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
      refine ⟨((d.marks.zip d.marks.tail).zipIdx)[k]'(by rw [List.length_zipIdx]; exact hk), List.getElem_mem _, ?_⟩
      simp [hget]
    obtain ⟨q, hqmem, _⟩ := hidx
    have hleg := d.ledger.legal q hqmem
    rw [hnone] at hleg
    simp at hleg

/-- 不可达定理 1：`sameLevelRule 0 sub` 在深度 1 上 `rank 1` 恒为 `none`，故任意读法下 `firstPointWith` 恒为 `false`。 -/
theorem sameLevel0_firstPoint_false (sub : BlockRule.{u})
    (rL rC : DirReader P) (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (hrule : d.rule = sameLevelRule 0 sub) (hd : d.depth = 1) :
    firstPointWith rL rC d judge side cut = false := by
  apply firstPointWith_eq_false_of_rank_none
  intro past i j
  rw [hrule, hd]
  rfl

/-- 不可达定理 2：`sameLevelSearchLeadRule 0 sub` 在深度 1 上 `rank 1` 恒为 `none`，故任意读法下 `firstPointWith` 恒为 `false`。 -/
theorem sameLevelSearchLead0_firstPoint_false (sub : BlockRule.{u})
    (rL rC : DirReader P) (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (hrule : d.rule = sameLevelSearchLeadRule 0 sub) (hd : d.depth = 1) :
    firstPointWith rL rC d judge side cut = false := by
  apply firstPointWith_eq_false_of_rank_none
  intro past i j
  rw [hrule, hd]
  rfl

/-- 不可达定理 3：`sameLevelSearchLeadRule 1 sub` 在目标层深度 1 上每个合法块 `[i, s + 3)` 最多包含一个中枢
（`s` 之前不成核，之后只余 3 段），因此任何完成块的 `classifyTrend` 不可能是趋势，任意读法下 `firstPointWith` 恒为 `false`。 -/
theorem sameLevelSearchLead1_firstPoint_false (sub : BlockRule.{u})
    (rL rC : DirReader P) (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (hrule : d.rule = sameLevelSearchLeadRule 1 sub) (hd : d.depth = 1) :
    firstPointWith rL rC d judge side cut = false := by
  unfold firstPointWith
  dsimp only
  let target : TrendKind := match side with | .up => .downtrend | .down => .uptrend
  suffices hall : ∀ b ∈ d.ledger.completed,
      (decide (b.stop = cut ∧ classifyTrend b = some target) &&
        match b.centers.reverse, rL d (cut - 1), d.prices? (cut - 1) with
        | z :: prev :: _, some closing, some (_, lastPrice) =>
          decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
            firstExit z side.flip lastPrice &&
            (List.range (z.start - prev.stop)).any fun n =>
              (d.steps[prev.stop + n]?).any fun _ =>
                decide (rC d (prev.stop + n) = some closing) && judge d z (prev.stop + n) (cut - 1)
        | _, _, _ => false) = false by
    change (decide (cut = d.origin ∧ phaseAt d cut = some .transition) &&
      d.ledger.completed.any (fun b =>
        decide (b.stop = cut ∧ classifyTrend b = some target) &&
          match b.centers.reverse, rL d (cut - 1), d.prices? (cut - 1) with
          | z :: prev :: _, some closing, some (_, lastPrice) =>
            decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
              firstExit z side.flip lastPrice &&
              (List.range (z.start - prev.stop)).any fun n =>
                (d.steps[prev.stop + n]?).any fun _ =>
                  decide (rC d (prev.stop + n) = some closing) && judge d z (prev.stop + n) (cut - 1)
          | _, _, _ => false)) = false
    have hnone : d.ledger.completed.any (fun b =>
        decide (b.stop = cut ∧ classifyTrend b = some target) &&
          match b.centers.reverse, rL d (cut - 1), d.prices? (cut - 1) with
          | z :: prev :: _, some closing, some (_, lastPrice) =>
            decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
              firstExit z side.flip lastPrice &&
              (List.range (z.start - prev.stop)).any fun n =>
                (d.steps[prev.stop + n]?).any fun _ =>
                  decide (rC d (prev.stop + n) = some closing) && judge d z (prev.stop + n) (cut - 1)
          | _, _, _ => false) = false := by
      cases hany : d.ledger.completed.any _ with
      | false => rfl
      | true =>
        obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp hany
        rw [hall b hb] at hbt
        contradiction
    rw [hnone]
    simp
  intro b hb
  -- 找到 b 在 marks.zip marks.tail 中对应的项，得到 rank 1 d.steps past b.first b.stop 为 some
  have hmem_pair : (b.first, b.stop) ∈ d.marks.zip d.marks.tail := by
    rw [← d.ledger.aligned]
    exact List.mem_map_of_mem hb
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem_pair
  have hleg := d.ledger.legal (((d.marks.zip d.marks.tail).zipIdx)[k]'(by rw [List.length_zipIdx]; exact hk))
    (List.getElem_mem _)
  simp only [List.getElem_zipIdx, hget, hrule, hd, sameLevelSearchLeadRule,
    lt_irrefl, ↓reduceIte, beq_self_eq_true] at hleg
  cases hf : firstSeedFrom d.steps b.first with
  | none => simp [hf] at hleg
  | some s =>
    simp only [hf] at hleg
    split at hleg
    · rename_i hstop_eq
      have hstop : b.stop = s + 3 := beq_iff_eq.mp hstop_eq
      have hinfo := firstSeedFrom_info hf
      -- 若 b.centers 有至少两个中枢 c1, c2，则 c1.start ≥ s（因 s 之前不成核），
      -- 故 c2.start ≥ c1.stop ≥ c1.start + 3 ≥ s + 3 = b.stop，与 c2.stop ≤ b.stop 矛盾！
      cases hcs : b.centers with
      | nil => simp [classifyTrend, hcs]
      | cons c1 rest =>
        cases rest with
        | nil =>
          simp [classifyTrend, hcs, target]
        | cons c2 rest2 =>
          exfalso
          have hc1_in := b.inside c1 (by simp [hcs])
          have hc2_in := b.inside c2 (by simp [hcs])
          have hord := (List.pairwise_cons.mp (hcs ▸ b.ordered)).1 c2 (by simp)
          have hc1_ge_s : s ≤ c1.start := by
            by_contra hlt
            have hno := hinfo.2.2 c1.start hc1_in.1 (by omega)
            have hw : (Center.window? d.steps c1.start (c1.start + 3)).isSome = true := by
              have hlen3 : c1.start + 3 ≤ d.steps.length := by
                have hcb := b.bounded.2
                have hc1len : c1.start + 3 ≤ c1.stop := by simp [Center.stop, Center.cover]
                omega
              have hex3 : d.steps.extract c1.start (c1.start + 3) = [c1.a, c1.b, c1.c] := by
                have hex := hc1_in.2.2
                have ht : (d.steps.extract c1.start c1.stop).take 3 = c1.cover.take 3 :=
                  congrArg (List.take 3) hex
                have htake_ex : (d.steps.extract c1.start c1.stop).take 3 = d.steps.extract c1.start (c1.start + 3) := by
                  simp only [List.extract, List.take_take]
                  have hc1len : c1.start + 3 ≤ c1.stop := by simp [Center.stop, Center.cover]
                  congr 1; omega
                rw [htake_ex] at ht
                simpa [Center.cover] using ht
              unfold Center.window?
              simp only [show ¬ (c1.start + 3 > d.steps.length) by omega, ↓reduceIte, hex3]
              rw [dite_eq_left c1.seed]
              have hem : ∀ x ∈ ([] : List (Seg P)),
                  overlaps (⟨(seedBounds c1.a c1.b c1.c).1, (seedBounds c1.a c1.b c1.c).2, c1.seed⟩ : Bar P) x.range := by
                simp
              rw [dite_eq_left hem]
              rfl
            rw [hw] at hno; contradiction
          have hc1_stop : c1.start + 3 ≤ c1.stop := by simp [Center.stop, Center.cover]
          have hc2_stop : c2.start + 3 ≤ c2.stop := by simp [Center.stop, Center.cover]
          omega
    · simp at hleg

/-- 不可达定理 4：`sameLevelRule 0 sub` 在任何合法塔（`ValidDecomp t = true`）深度 1 上，每个块长恰为 3（奇数），
因此 `readOpen d i = readClose d i` 恒成立，起笔与收笔分歧不可达。 -/
theorem sameLevel0_open_eq_close (sub : BlockRule.{u}) {base : AltSeq P}
    (t : LevelTower (sameLevelRule 0 sub) .firstSegment base)
    (hvalid : ValidDecomp t = true) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t 1 cert = some d)
    {i : Nat} (hi : i < d.steps.length) :
    readOpen d i = readClose d i := by
  obtain ⟨row, hrow, hri, hri1, _, _, _, _, _, hiff⟩ :=
    tower_open_close_iff_odd t 0 cert d hext hi
  apply hiff.mpr
  -- 由 ValidDecomp t = true 提取第 0 层每块在 sameLevelRule 0 sub 下的合法性
  unfold ValidDecomp at hvalid
  cases hs : t.stages? with
  | none => simp [hs] at hvalid
  | some p =>
    obtain ⟨levels, top⟩ := p
    simp only [hs] at hvalid
    have h0lt : 0 < levels.length := by
      have hlen_cuts : levels.length = t.cuts.length := by
        clear hvalid
        unfold LevelTower.stages? at hs
        generalize Stage.bottom base = s0 at hs
        generalize t.cuts = cs at hs
        induction cs generalizing s0 levels with
        | nil => simp [realize] at hs; obtain ⟨rfl, _⟩ := hs; rfl
        | cons r rs ih =>
          unfold realize at hs
          cases ha : s0.ascend .firstSegment r with
          | none => simp [ha] at hs
          | some pp =>
            simp only [ha, bind, Option.bind] at hs
            cases hr : realize .firstSegment pp.2 rs with
            | none => simp [hr] at hs
            | some qq =>
              obtain ⟨q1, q2⟩ := qq
              simp only [hr, Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs; simp [ih q1 pp.2 hr]
      have h0c : 0 < t.cuts.length := (List.getElem?_eq_some_iff.mp hrow).1
      omega
    -- levels[0] 的 stage 为 Stage.bottom base，其局部切点 localCuts 恰等于 row
    have hlev0 : levels[0]'h0lt = (Stage.bottom base, row) := by
      unfold LevelTower.stages? at hs
      cases hcuts : t.cuts with
      | nil => rw [hcuts] at hrow; simp at hrow
      | cons r0 rs =>
        rw [hcuts] at hrow hs
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hrow
        subst r0
        unfold realize at hs
        cases ha : (Stage.bottom base).ascend .firstSegment row with
        | none => simp [ha] at hs
        | some pp =>
          obtain ⟨lc, up⟩ := pp
          simp only [ha, bind, Option.bind] at hs
          cases hr : realize .firstSegment up rs with
          | none => simp [hr] at hs
          | some qq =>
            obtain ⟨q1, q2⟩ := qq
            simp only [hr, Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            -- 证明 lc = row（在 Stage.bottom base 上 raw = List.range (len + 1)，idxOf m = m）
            have hlc_eq : lc = row := by
              unfold Stage.ascend at ha
              split at ha
              · contradiction
              · rename_i hok
                simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt,
                  Bool.not_eq_false] at hok
                have hsub : ∀ m ∈ row, m ∈ (Stage.bottom base).raw := fun m hm => by
                  simpa using List.all_eq_true.mp hok.2 m hm
                set lc0 := row.map (fun j => (Stage.bottom base).raw.idxOf j)
                cases hm : (lc0.zip lc0.tail).mapM (fun q => BlockRule.coarsen (Stage.bottom base).items q.1 q.2 .firstSegment) with
                | none => simp [lc0, hm] at ha
                | some ys =>
                  simp only [lc0, hm, bind, Option.bind, Option.some.injEq, Prod.mk.injEq] at ha
                  rw [← ha.1]
                  conv_rhs => rw [← List.map_id (l := row)]
                  apply List.map_congr_left
                  intro m hm_in
                  have hmlt : m < base.items.length + 1 := by
                    simpa [Stage.bottom, List.mem_range] using hsub m hm_in
                  have hget : (List.range (base.items.length + 1)).idxOf m = m := by
                    have haux : ∀ n, m < n → (List.range n).idxOf m = m := by
                      intro n
                      induction n with
                      | zero => intro h; omega
                      | succ n ih =>
                        intro h
                        rw [List.range_succ, List.idxOf_append]
                        by_cases hlt : m < n
                        · have hmem : m ∈ List.range n := List.mem_range.mpr hlt
                          simp [hmem, ih hlt]
                        · have heq : m = n := by omega
                          subst heq
                          have hnot : m ∉ List.range m := by simp
                          simp [hnot]
                    exact haux _ hmlt
                  simpa [Stage.bottom] using hget
            simp [hlc_eq]
    have hall0 := List.all_eq_true.mp hvalid (levels[0]'h0lt, 0) (by
      have := List.getElem_mem (l := levels.zipIdx) (n := 0) (by simp; exact h0lt)
      simpa using this)
    rw [hlev0] at hall0
    dsimp only at hall0
    have hpair_lt : i < (row.zip row.tail).length := by simp [List.length_zip, List.length_tail]; omega
    have hpair_mem := List.getElem_mem (l := (row.zip row.tail).zipIdx) (n := i) (by rw [List.length_zipIdx]; exact hpair_lt)
    have hr := List.all_eq_true.mp hall0 _ hpair_mem
    have hpget : ((row.zip row.tail).zipIdx)[i]'(by rw [List.length_zipIdx]; exact hpair_lt) =
        ((row[i]'hri, row[i + 1]'hri1), i) := by
      simp [List.getElem_zipIdx, List.getElem_zip, List.getElem_tail]
    rw [hpget] at hr
    simp only [sameLevelRule, lt_irrefl, ↓reduceIte, beq_self_eq_true, Bool.true_and] at hr
    split at hr
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      omega
    · simp at hr

end ImpossibilityTheorems

private theorem win_start_stop {P : Type u} [LinearOrder P] {xs : List (Seg P)} {s j : Nat} {z : Center P}
    (h : Center.window? xs s j = some z) :
    z.start = s ∧ z.stop = j ∧ xs.extract s j = z.cover ∧ j ≤ xs.length := by
  have hwf := win_fields h
  have hstart : z.start = s := by
    unfold Center.window? at h
    split at h
    · contradiction
    · cases hex : xs.extract s j with
      | nil => simp [hex] at h
      | cons a l1 =>
        cases l1 with
        | nil => simp [hex] at h
        | cons b l2 =>
          cases l2 with
          | nil => simp [hex] at h
          | cons c tail =>
            simp only [hex] at h
            split at h
            · split at h
              · simp at h; subst h; rfl
              · contradiction
            · contradiction
  have hstop : z.stop = j := by
    have hlen := congrArg List.length hwf.1
    simp only [List.extract, List.length_take, List.length_drop, Center.stop, hstart] at hlen ⊢
    omega
  exact ⟨hstart, hstop, hwf.1, hwf.2.2⟩

/-! ### 2. `noCapRule` 上 `firstPoint` 不可达定理（全深度、全读取器） -/

section NoCapImpossibility

variable {P : Type} [LinearOrder P]

private theorem zZone_contains_zSeg (z : Center P) {s : Seg P} (hs : s ∈ z.zSegs) :
    z.zZone.hull.lo ≤ s.range.lo ∧ s.range.hi ≤ z.zZone.hull.hi := by
  have hfold : ∀ (acc : CoreHull P) (xs : List (Seg P)) (x : Seg P),
      (x ∈ xs → (xs.foldl (fun u v => ⟨u.core,
          ⟨min u.hull.lo v.range.lo, max u.hull.hi v.range.hi,
            le_trans (min_le_left _ _) (le_trans u.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) u.inside.1, le_trans u.inside.2 (le_max_left _ _)⟩) acc).hull.lo ≤ x.range.lo ∧
        x.range.hi ≤ (xs.foldl (fun u v => ⟨u.core,
          ⟨min u.hull.lo v.range.lo, max u.hull.hi v.range.hi,
            le_trans (min_le_left _ _) (le_trans u.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) u.inside.1, le_trans u.inside.2 (le_max_left _ _)⟩) acc).hull.hi) ∧
      ((xs.foldl (fun u v => ⟨u.core,
          ⟨min u.hull.lo v.range.lo, max u.hull.hi v.range.hi,
            le_trans (min_le_left _ _) (le_trans u.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) u.inside.1, le_trans u.inside.2 (le_max_left _ _)⟩) acc).hull.lo ≤ acc.hull.lo ∧
        acc.hull.hi ≤ (xs.foldl (fun u v => ⟨u.core,
          ⟨min u.hull.lo v.range.lo, max u.hull.hi v.range.hi,
            le_trans (min_le_left _ _) (le_trans u.hull.ordered (le_max_left _ _))⟩,
          le_trans (min_le_left _ _) u.inside.1, le_trans u.inside.2 (le_max_left _ _)⟩) acc).hull.hi) := by
    intro acc xs x
    induction xs generalizing acc with
    | nil => exact ⟨(fun hx => nomatch hx), ⟨le_rfl, le_rfl⟩⟩
    | cons y ys ih =>
      simp only [List.foldl_cons]
      set acc' : CoreHull P := ⟨acc.core,
        ⟨min acc.hull.lo y.range.lo, max acc.hull.hi y.range.hi,
          le_trans (min_le_left _ _) (le_trans acc.hull.ordered (le_max_left _ _))⟩,
        le_trans (min_le_left _ _) acc.inside.1, le_trans acc.inside.2 (le_max_left _ _)⟩
      obtain ⟨ih1, ih2⟩ := ih acc'
      refine ⟨?_, ⟨le_trans ih2.1 (min_le_left _ _), le_trans (le_max_left _ _) ih2.2⟩⟩
      intro hx
      rcases List.mem_cons.mp hx with rfl | hy
      · exact ⟨le_trans ih2.1 (min_le_right _ _), le_trans (le_max_right _ _) ih2.2⟩
      · exact ih1 hy
  exact (hfold ⟨z.core, z.core, le_refl _, le_refl _⟩ z.zSegs s).1 hs

private theorem zZone_contains_a (z : Center P) :
    z.zZone.hull.lo ≤ z.a.range.lo ∧ z.a.range.hi ≤ z.zZone.hull.hi :=
  zZone_contains_zSeg z (by simp [Center.zSegs, Center.cover])

private theorem firstBreakOrExpand?_stop_le {xs : List (Seg P)} {seed stop : Nat} {reqThird flag : Bool}
    (h : firstBreakOrExpand? xs seed reqThird = some (stop, flag)) :
    ∃ z0 : Center P,
      Center.window? xs seed (seed + extRun xs seed) = some z0 ∧
      stop ≤ z0.stop := by
  unfold firstBreakOrExpand? at h
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => simp [hw] at h
  | some z0 =>
    simp only [hw, bind, Option.bind] at h
    cases hnxt : xs[z0.stop]? with
    | none => simp [hnxt] at h
    | some nxt =>
      simp only [hnxt] at h
      split at h
      · simp at h
      · rename_i hnotext
        simp only [decide_eq_true_eq] at hnotext
        obtain ⟨_, k, _, _, hk, _⟩ := List.findSome?_eq_some_iff.mp h
        cases hlv : xs[k]? with
        | none => simp [hlv] at hk
        | some leave =>
          simp only [hlv] at hk
          cases hbk : xs[k + 1]? with
          | none => simp [hbk] at hk
          | some back =>
            simp only [hbk] at hk
            refine ⟨z0, rfl, ?_⟩
            cases hth : z0.thirdAt back.dir.flip xs k with
            | true =>
              simp only [hth, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk
              -- 从 thirdAt 提取 thirdShapeAt，推得 k + 1 = z0.stop 或 (k = z0.stop ∧ gap = true)
              unfold Center.thirdAt at hth
              simp only [Bool.and_eq_true, beq_iff_eq] at hth
              have hsh : z0.thirdShapeAt back.dir.flip xs k = true :=
                (List.find?_eq_some_iff_append.mp hth.2).1
              unfold Center.thirdShapeAt at hsh
              simp only [Bool.and_eq_true, hlv, hbk] at hsh
              cases hdir : back.dir.flip with
              | up =>
                simp only [hdir, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hsh hk
                rcases hsh.2.1 with h1 | ⟨h2, hgap⟩
                · rw [← hk.1]; split <;> omega
                · rw [← hk.1]; simp [hgap, h2]
              | down =>
                simp only [hdir, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hsh hk
                rcases hsh.2.1 with h1 | ⟨h2, hgap⟩
                · rw [← hk.1]; split <;> omega
                · rw [← hk.1]; simp [hgap, h2]
            | false =>
              simp only [hth, Bool.false_eq_true, ↓reduceIte] at hk
              cases hdir : back.dir.flip with
              | up =>
                simp only [hdir] at hk
                split at hk
                · rename_i hexp
                  simp only [Option.some.injEq, Prod.mk.injEq] at hk
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hexp
                  have hkle : k ≤ z0.stop := hexp.1.1.1.2
                  by_cases hkeq : k = z0.stop
                  · subst hkeq
                    rw [hnxt] at hlv
                    cases hlv
                    have hnotov : ¬ overlaps z0.core nxt.range := hnotext
                    unfold overlaps at hnotov
                    have hcr : z0.core.hi < nxt.range.hi := hexp.1.2
                    have hgap : z0.leavesUp nxt := by
                      unfold Center.leavesUp strictAbove
                      by_contra hle
                      have h1 : nxt.range.lo ≤ z0.core.hi := not_lt.mp hle
                      have h2 : z0.core.lo ≤ nxt.range.hi := le_trans z0.core.ordered (le_of_lt hcr)
                      exact hnotov (max_le (le_min z0.core.ordered h2) (le_min h1 nxt.range.ordered))
                    rw [← hk.1]; simp [hgap]
                  · rw [← hk.1]; split <;> omega
                · contradiction
              | down =>
                simp only [hdir] at hk
                split at hk
                · rename_i hexp
                  simp only [Option.some.injEq, Prod.mk.injEq] at hk
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hexp
                  have hkle : k ≤ z0.stop := hexp.1.1.1.2
                  by_cases hkeq : k = z0.stop
                  · subst hkeq
                    rw [hnxt] at hlv
                    cases hlv
                    have hnotov : ¬ overlaps z0.core nxt.range := hnotext
                    unfold overlaps at hnotov
                    have hcr : nxt.range.lo < z0.core.lo := hexp.1.2
                    have hgap : z0.leavesDown nxt := by
                      unfold Center.leavesDown strictBelow
                      by_contra hle
                      have h1 : z0.core.lo ≤ nxt.range.hi := not_lt.mp hle
                      have h2 : nxt.range.lo ≤ z0.core.hi := le_trans (le_of_lt hcr) z0.core.ordered
                      exact hnotov (max_le (le_min z0.core.ordered h1) (le_min h2 nxt.range.ordered))
                    rw [← hk.1]; simp [hgap]
                  · rw [← hk.1]; split <;> omega
                · contradiction

/-- 不可达定理 5（`noCapRule` 全深度不可达定理）：对任意价格载体 `P`、任意深度、任意读取器 `rL, rC`、
任意 `judge, side, cut`，在 `noCapRule` 规则的任意合法分解 `d` 上，`firstPointWith rL rC d judge side cut = false`。
证明要点：任一被 `noCapRule` 接受的完成块 `[b.first, b.stop)` 必满足 `b.stop ≤ z0.stop`（`z0` 为首核 `seed` 的最大连续延伸），
故首中枢 `c0` 的首段必取自 `z0` 的成核三段之一（从而 `z0.core ⊆ c0.zZone.hull`），而后续任一中枢 `c1` 的首段都在 `z0` 覆盖内（必与 `z0.core` 相交），
从而 `c0.zZone.hull` 与 `c1.zZone.hull` 必相交，不可能满足趋势的 `gapUp` 或 `gapDown`。 -/
theorem noCap_firstPoint_false
    (rL rC : DirReader P) (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (hrule : d.rule = noCapRule) :
    firstPointWith rL rC d judge side cut = false := by
  unfold firstPointWith
  dsimp only
  let target : TrendKind := match side with | .up => .downtrend | .down => .uptrend
  suffices hall : ∀ b ∈ d.ledger.completed,
      (decide (b.stop = cut ∧ classifyTrend b = some target) &&
        match b.centers.reverse, rL d (cut - 1), d.prices? (cut - 1) with
        | z :: prev :: _, some closing, some (_, lastPrice) =>
          decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
            firstExit z side.flip lastPrice &&
            (List.range (z.start - prev.stop)).any fun n =>
              (d.steps[prev.stop + n]?).any fun _ =>
                decide (rC d (prev.stop + n) = some closing) && judge d z (prev.stop + n) (cut - 1)
        | _, _, _ => false) = false by
    change (decide (cut = d.origin ∧ phaseAt d cut = some .transition) &&
      d.ledger.completed.any (fun b =>
        decide (b.stop = cut ∧ classifyTrend b = some target) &&
          match b.centers.reverse, rL d (cut - 1), d.prices? (cut - 1) with
          | z :: prev :: _, some closing, some (_, lastPrice) =>
            decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
              firstExit z side.flip lastPrice &&
              (List.range (z.start - prev.stop)).any fun n =>
                (d.steps[prev.stop + n]?).any fun _ =>
                  decide (rC d (prev.stop + n) = some closing) && judge d z (prev.stop + n) (cut - 1)
          | _, _, _ => false)) = false
    have hnone : d.ledger.completed.any (fun b =>
        decide (b.stop = cut ∧ classifyTrend b = some target) &&
          match b.centers.reverse, rL d (cut - 1), d.prices? (cut - 1) with
          | z :: prev :: _, some closing, some (_, lastPrice) =>
            decide (z.stop < cut ∧ prev.stop < z.start ∧ closing = side.flip) &&
              firstExit z side.flip lastPrice &&
              (List.range (z.start - prev.stop)).any fun n =>
                (d.steps[prev.stop + n]?).any fun _ =>
                  decide (rC d (prev.stop + n) = some closing) && judge d z (prev.stop + n) (cut - 1)
          | _, _, _ => false) = false := by
      cases hany : d.ledger.completed.any _ with
      | false => rfl
      | true =>
        obtain ⟨b, hb, hbt⟩ := List.any_eq_true.mp hany
        rw [hall b hb] at hbt
        contradiction
    rw [hnone]; simp
  intro b hb
  have hmem_pair : (b.first, b.stop) ∈ d.marks.zip d.marks.tail := by
    rw [← d.ledger.aligned]; exact List.mem_map_of_mem hb
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem_pair
  have hleg := d.ledger.legal (((d.marks.zip d.marks.tail).zipIdx)[k]'(by rw [List.length_zipIdx]; exact hk))
    (List.getElem_mem _)
  simp only [List.getElem_zipIdx, hget, hrule, noCapRule] at hleg
  have hcomp : completesUncapped d.steps b.first b.stop = true := by
    by_cases h : completesUncapped d.steps b.first b.stop = true
    · exact h
    · simp [h] at hleg
  unfold completesUncapped at hcomp
  cases hf : firstSeedFrom d.steps b.first with
  | none => simp [hf] at hcomp
  | some seed =>
    simp only [hf] at hcomp
    cases hon : firstOnlineBreakOrExpand? d.steps seed false with
    | none => simp [hon] at hcomp
    | some res =>
      simp only [hon, Option.map_some, beq_iff_eq] at hcomp
      unfold firstOnlineBreakOrExpand? at hon
      obtain ⟨_, t, _, _, hft, _⟩ := List.findSome?_eq_some_iff.mp hon
      have hft' : firstBreakOrExpand? (d.steps.take t) seed false = some (b.stop, res.2) := by
        cases res with
        | mk r1 r2 =>
          simp only [Option.some.injEq] at hcomp
          subst hcomp
          exact hft
      obtain ⟨z0, hz0, hstople⟩ := firstBreakOrExpand?_stop_le hft'
      have hinfo := firstSeedFrom_info hf
      have hz0_ss := win_start_stop hz0
      have hz0_stop : z0.stop = seed + extRun (d.steps.take t) seed := hz0_ss.2.1
      -- 若 b.centers 有至少两个中枢 c0, c1，证明它们的 zZone.hull 必相交
      cases hcs : b.centers with
      | nil => simp [classifyTrend, hcs]
      | cons c0 rest =>
        cases rest with
        | nil => simp [classifyTrend, hcs, target]
        | cons c1 rest2 =>
          -- c0 与 c1 均在 b 内
          have hc0_in := b.inside c0 (by simp [hcs])
          have hc1_in := b.inside c1 (by simp [hcs])
          have hord := (List.pairwise_cons.mp (hcs ▸ b.ordered)).1 c1 (by simp)
          -- 任意 c ∈ b.centers 必有 seed ≤ c.start（因 seed 是 b.first 起最早成核位）
          have hge_seed : ∀ c ∈ b.centers, seed ≤ c.start := by
            intro c hc
            by_contra hlt
            have hc_in := b.inside c hc
            have hno := hinfo.2.2 c.start hc_in.1 (by omega)
            have hw : (Center.window? d.steps c.start (c.start + 3)).isSome = true := by
              have hclen : c.start + 3 ≤ c.stop := by simp [Center.stop, Center.cover]
              have hlen3 : c.start + 3 ≤ d.steps.length := by have := b.bounded.2; omega
              have hex3 : d.steps.extract c.start (c.start + 3) = [c.a, c.b, c.c] := by
                have ht := congrArg (List.take 3) hc_in.2.2
                have htk : (d.steps.extract c.start c.stop).take 3 = d.steps.extract c.start (c.start + 3) := by
                  simp only [List.extract, List.take_take]; congr 1; omega
                rw [htk] at ht; simpa [Center.cover] using ht
              unfold Center.window?
              simp only [show ¬ (c.start + 3 > d.steps.length) by omega, ↓reduceIte, hex3]
              rw [dite_eq_left c.seed]
              have hem : ∀ x ∈ ([] : List (Seg P)),
                  overlaps (⟨(seedBounds c.a c.b c.c).1, (seedBounds c.a c.b c.c).2, c.seed⟩ : Bar P) x.range := by simp
              rw [dite_eq_left hem]; rfl
            rw [hw] at hno; contradiction
          have hc0_ge : seed ≤ c0.start := hge_seed c0 (by simp [hcs])
          -- 由 b.accounted 在 seed 处必有某中枢覆盖与 [seed, seed+3) 相交，因有序故 c0.start < seed + 3
          have hseed_lt_stop : seed + 3 ≤ b.stop := by
            have hc0_len : c0.start + 3 ≤ c0.stop := by simp [Center.stop, Center.cover]
            omega
          have hcan_seed : CanSeedCenter d.steps seed = true := canSeedCenter_of_window3 hinfo.2.1
          have hacc := b.accounted seed (List.mem_range.mpr (by omega)) hinfo.1 hseed_lt_stop hcan_seed
          obtain ⟨cm, hcm_mem, hcm_ov⟩ := List.any_eq_true.mp hacc
          simp only [decide_eq_true_eq] at hcm_ov
          have hc0_lt3 : c0.start < seed + 3 := by
            rw [hcs] at hcm_mem
            rcases List.mem_cons.mp hcm_mem with rfl | hcm_rest
            · exact hcm_ov.2
            · have hle := (List.pairwise_cons.mp (hcs ▸ b.ordered)).1 cm hcm_rest
              have hc0_len : c0.start + 3 ≤ c0.stop := by simp [Center.stop, Center.cover]
              omega
          -- c0.a 是 z0 的前三个成核段之一，因此 z0.core ⊆ c0.a.range ⊆ c0.zZone.hull
          have hz0_ex : (d.steps.take t).extract seed z0.stop = z0.cover := hz0_stop ▸ hz0_ss.2.2.1
          have hz0_len : z0.stop ≤ (d.steps.take t).length := hz0_stop ▸ hz0_ss.2.2.2
          have hz0_le_t : z0.stop ≤ t := by simp only [List.length_take] at hz0_len; omega
          have hz0_le_steps : z0.stop ≤ d.steps.length := by simp only [List.length_take] at hz0_len; omega
          have hz0_ge3 : seed + 3 ≤ z0.stop := by
            have h1 := hz0_ss.1
            have h2 : z0.start + 3 ≤ z0.stop := by simp [Center.stop, Center.cover]
            omega
          have hget_z0 : ∀ idx (_ : seed ≤ idx) (hi2 : idx < z0.stop),
              d.steps[idx]'(by omega) ∈ z0.cover := by
            intro idx hi1 hi2
            rw [← hz0_ex]
            have hidx_len : idx - seed < ((d.steps.take t).extract seed z0.stop).length := by
              simp only [List.extract, List.length_take, List.length_drop]; omega
            have hget_eq : ((d.steps.take t).extract seed z0.stop)[idx - seed]'hidx_len =
                d.steps[idx]'(by omega) := by
              simp only [List.extract, List.getElem_take, List.getElem_drop]
              congr 1; omega
            rw [← hget_eq]
            exact List.getElem_mem hidx_len
          have hget_c : ∀ (c : Center P) (hc : c ∈ b.centers),
              c.a = d.steps[c.start]'(by
                have hci := b.inside c hc
                have hcl : c.start + 3 ≤ c.stop := by simp [Center.stop, Center.cover]
                have := b.bounded.2; omega) := by
            intro c hc
            have hci := b.inside c hc
            have h0 := congrArg (fun l => l[0]?) hci.2.2
            have hcl : c.start + 3 ≤ c.stop := by simp [Center.stop, Center.cover]
            have hlen_ex : 0 < (d.steps.extract c.start c.stop).length := by
              simp [List.extract]; have := b.bounded.2; omega
            rw [List.getElem?_eq_getElem hlen_ex] at h0
            simpa [Center.cover, List.extract] using h0.symm
          have hc0_a_eq := hget_c c0 (by simp [hcs])
          have hc1_a_eq := hget_c c1 (by simp [hcs])
          -- c0.a.range 包含 z0.core
          have hz0_in_c0a : c0.a.range.lo ≤ z0.core.lo ∧ z0.core.hi ≤ c0.a.range.hi := by
            have hsub3 : ∀ j (hj : j < 3),
                ((d.steps.take t).extract seed z0.stop)[j]'(by
                  simp only [List.extract, List.length_take, List.length_drop]; omega) =
                d.steps[seed + j]'(by omega) := by
              intro j hj; simp [List.extract]
            have ha0 : z0.a = d.steps[seed]'(by omega) := by
              have h0 := hsub3 0 (by omega)
              simp only [hz0_ex, Center.cover, List.getElem_cons_zero, Nat.add_zero] at h0
              exact h0
            have hb0 : z0.b = d.steps[seed + 1]'(by omega) := by
              have h1 := hsub3 1 (by omega)
              simp only [hz0_ex, Center.cover, List.getElem_cons_succ, List.getElem_cons_zero] at h1
              exact h1
            have hc0_s : z0.c = d.steps[seed + 2]'(by omega) := by
              have h2 := hsub3 2 (by omega)
              simp only [hz0_ex, Center.cover, List.getElem_cons_succ, List.getElem_cons_zero] at h2
              exact h2
            rcases (show c0.start = seed ∨ c0.start = seed + 1 ∨ c0.start = seed + 2 by omega) with h | h | h
            · have heq : c0.a = z0.a := by rw [hc0_a_eq, ha0]; congr 1
              rw [heq]; unfold Center.core Center.seedBounds
              exact ⟨le_trans (le_max_left _ _) (le_max_left _ _), le_trans (min_le_left _ _) (min_le_left _ _)⟩
            · have heq : c0.a = z0.b := by rw [hc0_a_eq, hb0]; congr 1
              rw [heq]; unfold Center.core Center.seedBounds
              exact ⟨le_trans (le_max_right _ _) (le_max_left _ _), le_trans (min_le_left _ _) (min_le_right _ _)⟩
            · have heq : c0.a = z0.c := by rw [hc0_a_eq, hc0_s]; congr 1
              rw [heq]; unfold Center.core Center.seedBounds
              exact ⟨le_max_right _ _, min_le_right _ _⟩
          -- c1.a ∈ z0.cover，因此 c1.a.range 与 z0.core 重叠
          have hc1_start_lt : c1.start < z0.stop := by
            have hc1_len : c1.start + 3 ≤ c1.stop := by simp [Center.stop, Center.cover]
            omega
          have hc1_ge : seed ≤ c1.start := hge_seed c1 (by simp [hcs])
          have hc1_in_z0 : c1.a ∈ z0.cover := by
            rw [hc1_a_eq]; exact hget_z0 c1.start hc1_ge hc1_start_lt
          have hc1_ov_z0 : overlaps z0.core c1.a.range := by
            unfold Center.cover at hc1_in_z0
            simp only [List.mem_cons] at hc1_in_z0
            rcases hc1_in_z0 with h | h | h | hmore
            · rw [h]; unfold overlaps Center.core Center.seedBounds
              exact max_le (le_min z0.seed (le_trans z0.seed (le_trans (min_le_left _ _) (min_le_left _ _))))
                (le_min (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) z0.seed) z0.a.range.ordered)
            · rw [h]; unfold overlaps Center.core Center.seedBounds
              exact max_le (le_min z0.seed (le_trans z0.seed (le_trans (min_le_left _ _) (min_le_right _ _))))
                (le_min (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) z0.seed) z0.b.range.ordered)
            · rw [h]; unfold overlaps Center.core Center.seedBounds
              exact max_le (le_min z0.seed (le_trans z0.seed (min_le_right _ _)))
                (le_min (le_trans (le_max_right _ _) z0.seed) z0.c.range.ordered)
            · exact z0.extension c1.a hmore
          -- 推出 c0.zZone.hull 与 c1.zZone.hull 相交，故既不 gapUp 也不 gapDown
          have hc0z := zZone_contains_a c0
          have hc1z := zZone_contains_a c1
          have hov1 : c1.zZone.hull.lo ≤ c0.zZone.hull.hi := by
            unfold overlaps at hc1_ov_z0
            have h1 : c1.a.range.lo ≤ z0.core.hi := le_trans (le_max_right _ _) (le_trans hc1_ov_z0 (min_le_left _ _))
            exact le_trans hc1z.1 (le_trans h1 (le_trans hz0_in_c0a.2 hc0z.2))
          have hov2 : c0.zZone.hull.lo ≤ c1.zZone.hull.hi := by
            unfold overlaps at hc1_ov_z0
            have h2 : z0.core.lo ≤ c1.a.range.hi := le_trans (le_max_left _ _) (le_trans hc1_ov_z0 (min_le_right _ _))
            exact le_trans hc0z.1 (le_trans hz0_in_c0a.1 (le_trans h2 hc1z.2))
          have hnoUp : ¬ gapUp c0.zZone.hull c1.zZone.hull := not_lt_of_ge hov1
          have hnoDn : ¬ gapDown c0.zZone.hull c1.zZone.hull := not_lt_of_ge hov2
          have hct_none : classifyTrend b = none := by
            simp [classifyTrend, hcs, hnoUp, hnoDn]
          cases side <;> simp [hct_none]

end NoCapImpossibility

/-! ### 3. `#2487` 前导搜索折线定理：`sameLevelSearchLeadRule 0` 在 Zigzag 上的 4 段偶数块恒有 `priceDir? = some close` -/

section SearchLeadZigzag

variable {P : Type u} [LinearOrder P]

/-- 共端折线 4 段前导块定理（`#2487` 关键联系）：
设 `z : Zigzag P`，块 `[i, i + 4)` 的首三段不成核（`CanSeedCenter z.val.items i = false`），
且每段真实端价等于折线端点（`s.entry = s.zigStart ∧ s.exit = s.zigEnd`），
则粗化段 `u` 的净价格方向**必然等于收笔方向**（且与起笔方向严格相反）。 -/
theorem searchLead_zigzag_len4_price_eq_close
    (z : Zigzag P) {i : Nat} (hi4 : i + 4 ≤ z.val.items.length)
    (hnoSeed : CanSeedCenter z.val.items i = false)
    (hzigEnds : ∀ s ∈ z.val.items, s.entry = s.zigStart ∧ s.exit = s.zigEnd)
    (hstrict : ∀ s ∈ z.val.items, s.range.lo < s.range.hi)
    {u : Seg P} (hco : BlockRule.coarsen z.val.items i (i + 4) .firstSegment = some u) :
    u.priceDir? = some (z.val.items[i + 3]'(by omega)).dir ∧
    u.priceDir? = some u.dir.flip := by
  let s0 := z.val.items[i]'(by omega)
  let s1 := z.val.items[i + 1]'(by omega)
  let s2 := z.val.items[i + 2]'(by omega)
  let s3 := z.val.items[i + 3]'(by omega)
  have hjoin : ∀ k (hk : k + 1 < z.val.items.length),
      (z.val.items[k]'(by omega)).zigEnd = (z.val.items[k + 1]'hk).zigStart := by
    intro k hk
    have hm : (z.val.items[k]'(by omega), z.val.items[k + 1]'hk) ∈ z.val.items.zip z.val.items.tail := by
      have hlen : k < (z.val.items.zip z.val.items.tail).length := by
        simp [List.length_zip, List.length_tail]; omega
      have hg : (z.val.items.zip z.val.items.tail)[k]'hlen =
          (z.val.items[k]'(by omega), z.val.items[k + 1]'hk) := by
        simp [List.getElem_zip, List.getElem_tail]
      rw [← hg]; exact List.getElem_mem hlen
    exact z.property _ hm
  have halt : ∀ k (hk : k + 1 < z.val.items.length),
      (z.val.items[k]'(by omega)).dir ≠ (z.val.items[k + 1]'hk).dir :=
    fun k hk => List.isChain_iff_getElem.mp z.val.alternating k hk
  have hd01 : s0.dir ≠ s1.dir := halt i (by omega)
  have hd12 : s1.dir ≠ s2.dir := halt (i + 1) (by omega)
  have hd23 : s2.dir ≠ s3.dir := halt (i + 2) (by omega)
  have hj01 : s0.zigEnd = s1.zigStart := hjoin i (by omega)
  have hj12 : s1.zigEnd = s2.zigStart := hjoin (i + 1) (by omega)
  have hj23 : s2.zigEnd = s3.zigStart := hjoin (i + 2) (by omega)
  have hst0 := hstrict s0 (List.getElem_mem _)
  have hst1 := hstrict s1 (List.getElem_mem _)
  have hst2 := hstrict s2 (List.getElem_mem _)
  have hst3 := hstrict s3 (List.getElem_mem _)
  have hen0 := (hzigEnds s0 (List.getElem_mem _)).1
  have hex3 := (hzigEnds s3 (List.getElem_mem _)).2
  obtain ⟨_, _, _, _, hu_en, hu_ex, hu_dir⟩ := Chan.Proofs.RealEndpoints.coarsen_first_endpoints hco
  have hnot_sb : ¬ (seedBounds s0 s1 s2).1 ≤ (seedBounds s0 s1 s2).2 := by
    unfold CanSeedCenter at hnoSeed
    rw [List.getElem?_eq_getElem (by omega : i < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 1 < z.val.items.length),
        List.getElem?_eq_getElem (by omega : i + 2 < z.val.items.length)] at hnoSeed
    simpa [s0, s1, s2] using hnoSeed
  have hlt_sb : (seedBounds s0 s1 s2).2 < (seedBounds s0 s1 s2).1 := lt_of_not_ge hnot_sb
  cases hd0 : s0.dir with
  | up =>
    have hd1 : s1.dir = .down := by cases h : s1.dir <;> simp_all
    have hd2 : s2.dir = .up := by cases h : s2.dir <;> simp_all
    have hd3 : s3.dir = .down := by cases h : s3.dir <;> simp_all
    simp only [Seg.zigStart, Seg.zigEnd, hd0, hd1, hd2, hd3] at hj01 hj12 hj23 hen0 hex3
    -- s0=[p0,p1], s1=[p2,p1], s2=[p2,p3], s3=[p4,p3]; p0 < p1, p2 < p1, p2 < p3, p4 < p3
    -- seedBounds = (max p0 p2, min p1 p3), 不成核 ⟹ p3 < p0，从而 p4 < p3 < p0
    have hp3_lt_p0 : s2.range.hi < s0.range.lo := by
      unfold seedBounds at hlt_sb
      rw [← hj01, ← hj12] at hlt_sb
      by_contra hge
      have hp0_le_p3 : s0.range.lo ≤ s2.range.hi := not_lt.mp hge
      have hmax : max (max s0.range.lo s1.range.lo) s1.range.lo ≤ min (min s0.range.hi s0.range.hi) s2.range.hi := by
        rw [max_assoc, max_self, min_self]
        exact max_le (le_min (le_of_lt hst0) hp0_le_p3) (le_min (le_of_lt (hj01 ▸ hst1)) (le_of_lt (hj12 ▸ hst2)))
      exact not_lt_of_ge hmax hlt_sb
    have hex_lt_en : u.exit < u.entry := by
      rw [hu_en, hu_ex]
      change s3.exit < s0.entry
      rw [hen0, hex3]
      exact lt_trans (hj23 ▸ hst3) hp3_lt_p0
    have hpd : u.priceDir? = some .down := by
      unfold Seg.priceDir?
      simp [not_lt_of_gt hex_lt_en, hex_lt_en]
    have hud : u.dir = .up := by rw [hu_dir]; exact hd0
    exact ⟨by rw [hpd, hd3], by rw [hpd, hud]; rfl⟩
  | down =>
    have hd1 : s1.dir = .up := by cases h : s1.dir <;> simp_all
    have hd2 : s2.dir = .down := by cases h : s2.dir <;> simp_all
    have hd3 : s3.dir = .up := by cases h : s3.dir <;> simp_all
    simp only [Seg.zigStart, Seg.zigEnd, hd0, hd1, hd2, hd3] at hj01 hj12 hj23 hen0 hex3
    -- s0=[p1,p0], s1=[p1,p2], s2=[p3,p2], s3=[p3,p4]; p1 < p0, p1 < p2, p3 < p2, p3 < p4
    -- seedBounds = (max p1 p3, min p0 p2), 不成核 ⟹ p0 < p3，从而 p0 < p3 < p4
    have hp0_lt_p3 : s0.range.hi < s2.range.lo := by
      unfold seedBounds at hlt_sb
      rw [← hj01, ← hj12] at hlt_sb
      by_contra hge
      have hp3_le_p0 : s2.range.lo ≤ s0.range.hi := not_lt.mp hge
      have hmax : max (max s0.range.lo s0.range.lo) s2.range.lo ≤ min (min s0.range.hi s1.range.hi) s1.range.hi := by
        rw [max_self, min_assoc, min_self]
        exact max_le (le_min (le_of_lt hst0) (le_of_lt (hj01 ▸ hst1))) (le_min hp3_le_p0 (le_of_lt (hj12 ▸ hst2)))
      exact not_lt_of_ge hmax hlt_sb
    have hen_lt_ex : u.entry < u.exit := by
      rw [hu_en, hu_ex]
      change s0.entry < s3.exit
      rw [hen0, hex3]
      exact lt_trans hp0_lt_p3 (hj23 ▸ hst3)
    have hpd : u.priceDir? = some .up := by
      unfold Seg.priceDir?
      simp [hen_lt_ex]
    have hud : u.dir = .down := by rw [hu_dir]; exact hd0
    exact ⟨by rw [hpd, hd3], by rw [hpd, hud]; rfl⟩

end SearchLeadZigzag

/-! ### 4. 逐规则可达性见证（规范塔深度 1） -/

section RuleWitnesses

/-- 辅助：由单层塔（深度 1 为顶层，含 3 粗段）构造中枢震荡分解。 -/
private def mkOscDecomp (r : BlockRule.{0}) (base : AltSeq Int)
    (t : LevelTower r .firstSegment base)
    (hs : t.stages?.isSome = true)
    (hz : (Center.window? ((t.stages?).get hs).2.items 0 3).isSome = true) :
    Option (Decomposition Int) :=
  let xs := ((t.stages?).get hs).2.items
  let z := (Center.window? xs 0 3).get hz
  have hw := win_start_stop (Option.get_mem hz)
  let led : StageLedger r 1 xs [0] := {
    validMarks := by simp
    price := fun i => DirectedEndpoints.fromSeg xs[i.val]
    legal := by simp
    completed := []
    aligned := by simp
    centers := [z]
    chronological := by simp
    actual := by
      intro c hc
      simp only [List.mem_singleton] at hc; subst hc
      exact ⟨hw.2.1.symm ▸ hw.2.2.2, hw.1.symm ▸ hw.2.1.symm ▸ hw.2.2.1⟩
    respectsCuts := by
      intro c hc j hj
      simp only [List.mem_singleton] at hc hj; subst hc; subst hj
      exact Or.inl (Nat.zero_le _)
    accounts := by simp
    origin := 0
    originBounded := Nat.zero_le _
  }
  Decomposition.ofTowerStage? t 1 fun ys ms =>
    if h1 : ys = xs then if h2 : ms = [0] then some (h1 ▸ h2 ▸ led) else none else none

/-! #### 4.1 `sameLevelRule 0`：9 段平端折线（精确最短），`open = close` 与 `price` 在震荡买上分歧 -/

def ruleSL0 : BlockRule.{0} := sameLevelRule 0 noCapRule
-- 3 块各 3 段（共 9 段）：
-- 块 0 [0,3): 10->20->5->15 (up, [5,20])
-- 块 1 [3,6): 15->5->20->10 (down, [5,20])
-- 块 2 [6,9): 10->20->5->10 (up? 我们需要触边段向下震荡买：令块 0 向下、块 1 向上、块 2 向下平端 5->20->5? 不，10->5->15->10!)
-- 块 0 [0,3) D: 15->5->20->10 (hull [5,20])
-- 块 1 [3,6) U: 10->20->8->15 (hull [8,20])
-- 块 2 [6,9) D: 15->8->20->15? 要 exit <= z.core.lo = 8:
-- 块 0 [0,3) D: 15->8->20->10 (hull [8,20])
-- 块 1 [3,6) U: 10->20->8->15 (hull [8,20]) -> z.core = [8, 20]
-- 块 2 [6,9) D: 15->5->20->8? 不平端！要平端且 exit <= 8：令块 2 起止价均为 8！
-- 块 0 [0,3) D: 15->8->20->10 (hull [8,20])
-- 块 1 [3,6) U: 10->20->5->8  (Wait: 5->8 是 U, core=[10,20]? 10->20=[10,20], 20->5=[5,20], 5->8=[5,8] 不成核!)
-- 块 1 需在 [8,20] 结束于 8，则块 1 应向下（D）！所以令块 0=U、块 1=D、块 2=U 判卖点，或块 0=U、块 1=D(结束于8)...
-- 卖侧（side = .down，exit >= z.core.hi）更直接：
-- 块 0 [0,3) U: 10->20->12->18 (hull [10,20])
-- 块 1 [3,6) D: 18->10->16->12 (hull [10,18])
-- 块 2 [6,9) U: 12->20->8->12 -> core of [10,20],[10,18],[8,20] is [10,18], exit=12 < 18 (不够)
-- 令块 0 [0,3) U: 10->18->12->16 (hull [10,18])
-- 块 1 [3,6) D: 16->10->18->14 (hull [10,18]) -> 若块 2 起于 14、止于 14，且 z.core.hi = 14：
-- 块 0 [0,3) U: 10->14->8->13  (core=[10,13], hull=[8,14])
-- 块 1 [3,6) D: 13->8->14->12? 要块 1 止于 14，须为 U！
-- 所以 块 0 = D (20->14->18->12, hull=[12,20]), 块 1 = U (12->18->10->14, hull=[10,18], core(3,4,5)=[12,14], ends 12->14),
-- 块 2 = D (14->10->20->14, core(6,7,8)=[14,14]!!, hull=[10,20], ends 14->14)!
-- 查核：max(12,10,10)=12, min(20,18,20)=18 -> z.core=[12,18]，要 exit <= 12 令 块 1 止于 12!
-- 块 0 [0,3) D: 20->12->18->14 (core=[14,18], hull=[12,20])
-- 块 1 [3,6) U: 14->18->10->12? (14->18, 18->10, 10->12 不成核因 12 < 14!)
-- 块 1 改 12->18->10->12 (块 0 止于 12: 20->14->18->12, core=[14,18], hull=[12,20])!
-- 查 块 1 [3,6) U: 12->18->10->12 (core=[12,12]!!, hull=[10,18], ends 12->12)!
-- 块 2 [6,9) D: 12->10->16->12 (core=[12,12]!!, hull=[10,16], ends 12->12)!
-- 查深度 1 核：blk0=[12,20], blk1=[10,18], blk2=[10,16] => z.core = [12, 16]!
-- 块 2 (cut=3): open=D, close=D, entry=12, exit=12 <= 12 = z.core.lo, price=none!
-- oscillationPoint .up 3: open=true, close=true, price=false!!
def pathSL0Flat : List Int := [20, 14, 18, 12, 18, 10, 12, 10, 16, 12]
def baseSL0Flat : AltSeq Int := ⟨segsOfPath pathSL0Flat, by decide⟩
def zigSL0Flat : Zigzag Int := ⟨baseSL0Flat, by decide⟩
def rowSL0Flat : CutChain baseSL0Flat.items.length := ⟨[0, 3, 6, 9], by decide, by decide, by decide⟩
def towerSL0Flat : LevelTower ruleSL0 .firstSegment baseSL0Flat := ⟨⟨[rowSL0Flat], by decide⟩, by decide, by decide⟩
def decompSL0Flat : Decomposition Int :=
  (mkOscDecomp ruleSL0 baseSL0Flat towerSL0Flat (by decide) (by decide)).get (by decide)

theorem sameLevel0_osc_flat_9segs :
    baseSL0Flat.items.length = 9 ∧
    ValidDecomp towerSL0Flat = true ∧ IsCanonical towerSL0Flat = true ∧
    readOpen decompSL0Flat 2 = some .down ∧ readClose decompSL0Flat 2 = some .down ∧
    readPrice decompSL0Flat 2 = none ∧
    oscillationPoint_open decompSL0Flat .up 3 = true ∧
    oscillationPoint_close decompSL0Flat .up 3 = true ∧
    oscillationPoint_price decompSL0Flat .up 3 = false := by decide

/-! #### 4.2 `noCapRule`：13 段折线规范塔，震荡买翻转 -/

def ruleNoCap0 : BlockRule.{0} := noCapRule
def pathNoCap : List Int := [10, 20, 12, 18, 5, 11, 7, 10, 5, 6, 4, 12, 3, 4]
def baseNoCap : AltSeq Int := ⟨segsOfPath pathNoCap, by decide⟩
def zigNoCap : Zigzag Int := ⟨baseNoCap, by decide⟩
def rowNoCap : CutChain baseNoCap.items.length := ⟨[0, 4, 8, 12], by decide, by decide, by decide⟩
def towerNoCap : LevelTower ruleNoCap0 .firstSegment baseNoCap := ⟨⟨[rowNoCap], by decide⟩, by decide, by decide⟩
def decompNoCap : Decomposition Int :=
  (mkOscDecomp ruleNoCap0 baseNoCap towerNoCap (by decide) (by decide)).get (by decide)

theorem noCap_osc_13segs :
    baseNoCap.items.length = 13 ∧
    ValidDecomp towerNoCap = true ∧ IsCanonical towerNoCap = true ∧
    readOpen decompNoCap 2 = some .up ∧ readClose decompNoCap 2 = some .down ∧
    readPrice decompNoCap 2 = some .down ∧
    oscillationPoint_open decompNoCap .up 3 = false ∧
    oscillationPoint_close decompNoCap .up 3 = true ∧
    oscillationPoint_price decompNoCap .up 3 = true := by decide

/-! #### 4.3 `carryNineRule` 全部 8 组参数（震荡买/卖翻转）与 `cleanSplitRule`（震荡买翻转） -/

-- 组 1 & 2（coreBroken, mayIncludeFirst, searchLead = true/false）及 cleanSplitRule 共用 11 段折线：
def pathCB : List Int := [10, 18, 14, 22, 20, 21, 10, 16, 12, 15, 6, 8]
def baseCB : AltSeq Int := ⟨segsOfPath pathCB, by decide⟩
def zigCB : Zigzag Int := ⟨baseCB, by decide⟩
def rowCB : CutChain baseCB.items.length := ⟨[0, 3, 6, 10], by decide, by decide, by decide⟩

def rCN_cb_may_t : BlockRule.{0} := carryNineRule ⟨.coreBroken, .afterNine, .mayIncludeFirst, true⟩
def rCN_cb_may_f : BlockRule.{0} := carryNineRule ⟨.coreBroken, .afterNine, .mayIncludeFirst, false⟩
def rClean0 : BlockRule.{0} := cleanSplitRule

def tCN_cb_may_t : LevelTower rCN_cb_may_t .firstSegment baseCB := ⟨⟨[rowCB], by decide⟩, by decide, by decide⟩
def tCN_cb_may_f : LevelTower rCN_cb_may_f .firstSegment baseCB := ⟨⟨[rowCB], by decide⟩, by decide, by decide⟩
def tClean_osc : LevelTower rClean0 .firstSegment baseCB := ⟨⟨[rowCB], by decide⟩, by decide, by decide⟩

def dCN_cb_may_t := (mkOscDecomp rCN_cb_may_t baseCB tCN_cb_may_t (by decide) (by decide)).get (by decide)
def dCN_cb_may_f := (mkOscDecomp rCN_cb_may_f baseCB tCN_cb_may_f (by decide) (by decide)).get (by decide)
def dClean_osc := (mkOscDecomp rClean0 baseCB tClean_osc (by decide) (by decide)).get (by decide)

-- 组 3,4,5,6（coreBroken/seeded, requireEntry, searchLead = true/false）共用 13 段折线：
def pathReq : List Int := [15, 22, 14, 18, 10, 13, 11, 20, 8, 10, 9, 15, 5, 6]
def baseReq : AltSeq Int := ⟨segsOfPath pathReq, by decide⟩
def zigReq : Zigzag Int := ⟨baseReq, by decide⟩
def rowReq : CutChain baseReq.items.length := ⟨[0, 4, 8, 12], by decide, by decide, by decide⟩

def rCN_cb_req_t : BlockRule.{0} := carryNineRule ⟨.coreBroken, .afterNine, .requireEntry, true⟩
def rCN_cb_req_f : BlockRule.{0} := carryNineRule ⟨.coreBroken, .afterNine, .requireEntry, false⟩
def rCN_sd_req_t : BlockRule.{0} := carryNineRule ⟨.seeded, .afterNine, .requireEntry, true⟩
def rCN_sd_req_f : BlockRule.{0} := carryNineRule ⟨.seeded, .afterNine, .requireEntry, false⟩

def tCN_cb_req_t : LevelTower rCN_cb_req_t .firstSegment baseReq := ⟨⟨[rowReq], by decide⟩, by decide, by decide⟩
def tCN_cb_req_f : LevelTower rCN_cb_req_f .firstSegment baseReq := ⟨⟨[rowReq], by decide⟩, by decide, by decide⟩
def tCN_sd_req_t : LevelTower rCN_sd_req_t .firstSegment baseReq := ⟨⟨[rowReq], by decide⟩, by decide, by decide⟩
def tCN_sd_req_f : LevelTower rCN_sd_req_f .firstSegment baseReq := ⟨⟨[rowReq], by decide⟩, by decide, by decide⟩

def dCN_cb_req_t := (mkOscDecomp rCN_cb_req_t baseReq tCN_cb_req_t (by decide) (by decide)).get (by decide)
def dCN_cb_req_f := (mkOscDecomp rCN_cb_req_f baseReq tCN_cb_req_f (by decide) (by decide)).get (by decide)
def dCN_sd_req_t := (mkOscDecomp rCN_sd_req_t baseReq tCN_sd_req_t (by decide) (by decide)).get (by decide)
def dCN_sd_req_f := (mkOscDecomp rCN_sd_req_f baseReq tCN_sd_req_f (by decide) (by decide)).get (by decide)

/-- 辅助：由双层塔（深度 1 恰含 1 个 3 段完成块 `[0, 3)`，同时 `origin = 0` 可在 `cut = 3` 观察该中枢震荡）构造分解。 -/
private def mkOscDecompCompleted (r : BlockRule.{0}) (base : AltSeq Int)
    (t : LevelTower r .firstSegment base)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (r.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 3).isSome = true)
    (hz : (Center.window? (((t.stages?).get hs).1[1]'hl).1.items 0 3).isSome = true) :
    Option (Decomposition Int) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  let z := (Center.window? xs 0 3).get hz
  have hw := win_start_stop (Option.get_mem hz)
  have hzs : z.start = 0 := hw.1
  have hzst : z.stop = 3 := hw.2.1
  have hxs3 : 3 ≤ xs.length := hw.2.2.2
  let f : Finished xs := {
    first := 0
    stop := 3
    bounded := ⟨by omega, hxs3⟩
    centers := [z]
    inside := by
      intro c hc; simp at hc; subst hc
      exact ⟨by omega, by omega, hzs.symm ▸ hzst.symm ▸ hw.2.2.1⟩
    ordered := by simp
    accounted := by
      intro i _ _ hi3 _
      simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
      omega
  }
  let led : StageLedger r 1 xs [0, 3] := {
    validMarks := ⟨by simp, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
    price := fun i => DirectedEndpoints.fromSeg xs[i.val]
    legal := by
      intro p hp
      have heq : p = ((0, 3), 0) := by simpa using hp
      subst heq; simpa using hleg
    completed := [f]
    aligned := by simp [f]
    centers := [z]
    chronological := by simp
    actual := by
      intro c hc; simp at hc; subst hc
      exact ⟨hzst.symm ▸ hxs3, hzs.symm ▸ hzst.symm ▸ hw.2.2.1⟩
    respectsCuts := by
      intro c hc j hj; simp at hc hj; subst hc
      rcases hj with rfl | rfl
      · exact Or.inl (Nat.zero_le _)
      · exact Or.inr (by omega)
    accounts := by
      intro b hb; simp at hb; subst hb
      simp [f, hzst]
    origin := 0
    originBounded := Nat.zero_le _
  }
  Decomposition.ofTowerStage? t 1 fun ys ms =>
    if h1 : ys = xs then if h2 : ms = [0, 3] then some (h1 ▸ h2 ▸ led) else none else none

-- 组 7（seeded, mayIncludeFirst, searchLead = true）：10 段折线（兼作 sameLevelSearchLeadRule 0 见证）
def pathSdMayT : List Int := [10, 20, 10, 20, 10, 20, 10, 12, 5, 8, 4]
def baseSdMayT : AltSeq Int := ⟨segsOfPath pathSdMayT, by decide⟩
def zigSdMayT : Zigzag Int := ⟨baseSdMayT, by decide⟩
def rowSdMayT : CutChain baseSdMayT.items.length := ⟨[0, 3, 6, 10], by decide, by decide, by decide⟩
def rowSdMayT_1 : CutChain baseSdMayT.items.length := ⟨[0, 10], by decide, by decide, by decide⟩
def rSLSearch0 : BlockRule.{0} := sameLevelSearchLeadRule 0 noCapRule
def tSLSearch0 : LevelTower rSLSearch0 .firstSegment baseSdMayT := ⟨⟨[rowSdMayT], by decide⟩, by decide, by decide⟩
def dSLSearch0 := (mkOscDecomp rSLSearch0 baseSdMayT tSLSearch0 (by decide) (by decide)).get (by decide)

def rCN_sd_may_t : BlockRule.{0} := carryNineRule ⟨.seeded, .afterNine, .mayIncludeFirst, true⟩
def tCN_sd_may_t : LevelTower rCN_sd_may_t .firstSegment baseSdMayT :=
  ⟨⟨[rowSdMayT, rowSdMayT_1], by decide⟩, by decide, by decide⟩
def dCN_sd_may_t := (mkOscDecompCompleted rCN_sd_may_t baseSdMayT tCN_sd_may_t (by decide) (by decide) (by decide) (by decide)).get (by decide)

-- 组 8（seeded, mayIncludeFirst, searchLead = false）：14 段折线，第 3 块经途径二切出 8 段偶数块 [6, 14)（震荡卖翻转）
def pathSdMayF : List Int := [10, 20, 14, 26, 24, 25, 10, 20, 12, 18, 14, 30, 22, 32, 27]
def baseSdMayF : AltSeq Int := ⟨segsOfPath pathSdMayF, by decide⟩
def zigSdMayF : Zigzag Int := ⟨baseSdMayF, by decide⟩
def rowSdMayF : CutChain baseSdMayF.items.length := ⟨[0, 3, 6, 14], by decide, by decide, by decide⟩
def rowSdMayF_1 : CutChain baseSdMayF.items.length := ⟨[0, 14], by decide, by decide, by decide⟩
def rCN_sd_may_f : BlockRule.{0} := carryNineRule ⟨.seeded, .afterNine, .mayIncludeFirst, false⟩
def tCN_sd_may_f : LevelTower rCN_sd_may_f .firstSegment baseSdMayF :=
  ⟨⟨[rowSdMayF, rowSdMayF_1], by decide⟩, by decide, by decide⟩
def dCN_sd_may_f := (mkOscDecompCompleted rCN_sd_may_f baseSdMayF tCN_sd_may_f (by decide) (by decide) (by decide) (by decide)).get (by decide)

theorem sameLevelSearchLead0_osc_10segs :
    baseSdMayT.items.length = 10 ∧
    ValidDecomp tSLSearch0 = true ∧ IsCanonical tSLSearch0 = true ∧
    readOpen dSLSearch0 2 = some .up ∧ readClose dSLSearch0 2 = some .down ∧
    readPrice dSLSearch0 2 = some .down ∧
    oscillationPoint_open dSLSearch0 .up 3 = false ∧
    oscillationPoint_close dSLSearch0 .up 3 = true ∧
    oscillationPoint_price dSLSearch0 .up 3 = true := by decide

theorem carryNine_all8_and_cleanSplit_osc_reachable :
    -- 1. (coreBroken, mayIncludeFirst, true)
    (ValidDecomp tCN_cb_may_t = true ∧ IsCanonical tCN_cb_may_t = true ∧
      oscillationPoint_open dCN_cb_may_t .up 3 = false ∧ oscillationPoint_close dCN_cb_may_t .up 3 = true ∧
      oscillationPoint_price dCN_cb_may_t .up 3 = true) ∧
    -- 2. (coreBroken, mayIncludeFirst, false)
    (ValidDecomp tCN_cb_may_f = true ∧ IsCanonical tCN_cb_may_f = true ∧
      oscillationPoint_open dCN_cb_may_f .up 3 = false ∧ oscillationPoint_close dCN_cb_may_f .up 3 = true ∧
      oscillationPoint_price dCN_cb_may_f .up 3 = true) ∧
    -- 3. (coreBroken, requireEntry, true)
    (ValidDecomp tCN_cb_req_t = true ∧ IsCanonical tCN_cb_req_t = true ∧
      oscillationPoint_open dCN_cb_req_t .up 3 = false ∧ oscillationPoint_close dCN_cb_req_t .up 3 = true ∧
      oscillationPoint_price dCN_cb_req_t .up 3 = true) ∧
    -- 4. (coreBroken, requireEntry, false)
    (ValidDecomp tCN_cb_req_f = true ∧ IsCanonical tCN_cb_req_f = true ∧
      oscillationPoint_open dCN_cb_req_f .up 3 = false ∧ oscillationPoint_close dCN_cb_req_f .up 3 = true ∧
      oscillationPoint_price dCN_cb_req_f .up 3 = true) ∧
    -- 5. (seeded, requireEntry, true)
    (ValidDecomp tCN_sd_req_t = true ∧ IsCanonical tCN_sd_req_t = true ∧
      oscillationPoint_open dCN_sd_req_t .up 3 = false ∧ oscillationPoint_close dCN_sd_req_t .up 3 = true ∧
      oscillationPoint_price dCN_sd_req_t .up 3 = true) ∧
    -- 6. (seeded, requireEntry, false)
    (ValidDecomp tCN_sd_req_f = true ∧ IsCanonical tCN_sd_req_f = true ∧
      oscillationPoint_open dCN_sd_req_f .up 3 = false ∧ oscillationPoint_close dCN_sd_req_f .up 3 = true ∧
      oscillationPoint_price dCN_sd_req_f .up 3 = true) ∧
    -- 7. (seeded, mayIncludeFirst, true)
    (ValidDecomp tCN_sd_may_t = true ∧ IsCanonical tCN_sd_may_t = true ∧
      oscillationPoint_open dCN_sd_may_t .up 3 = false ∧ oscillationPoint_close dCN_sd_may_t .up 3 = true ∧
      oscillationPoint_price dCN_sd_may_t .up 3 = true) ∧
    -- 8. (seeded, mayIncludeFirst, false) —— 卖侧翻转（open=price=.up, close=.down）
    (ValidDecomp tCN_sd_may_f = true ∧ IsCanonical tCN_sd_may_f = true ∧
      oscillationPoint_open dCN_sd_may_f .down 3 = true ∧ oscillationPoint_close dCN_sd_may_f .down 3 = false ∧
      oscillationPoint_price dCN_sd_may_f .down 3 = true) ∧
    -- 9. cleanSplitRule
    (ValidDecomp tClean_osc = true ∧ IsCanonical tClean_osc = true ∧
      oscillationPoint_open dClean_osc .up 3 = false ∧ oscillationPoint_close dClean_osc .up 3 = true ∧
      oscillationPoint_price dClean_osc .up 3 = true) := by decide

/-! #### 4.4 `carryNineRule.default`（含 `searchLead=false`）与 `cleanSplitRule`：33 段规范塔上 `firstPoint` 一买翻转 -/

def pathFP33 : List Int :=
  [ 500, 560, 510, 550, 448,
    480, 456, 490,
    484, 488, 448,
    460, 450, 456, 320,
    344, 328, 336, 200,
    240, 208, 232, 188,
    194, 120, 198,
    195, 196, 128,
    160, 132, 340, 80,
    100 ]

def baseFP33 : AltSeq Int := ⟨segsOfPath pathFP33, by decide⟩
def zigFP33 : Zigzag Int := ⟨baseFP33, by decide⟩
def rowFP33_0 : CutChain baseFP33.items.length :=
  ⟨[0, 4, 7, 10, 14, 18, 22, 25, 28, 32], by decide, by decide, by decide⟩
def rowFP33_1 : CutChain baseFP33.items.length := ⟨[0, 32], by decide, by decide, by decide⟩

def tFP33_def : LevelTower rCN_cb_may_t .firstSegment baseFP33 :=
  ⟨⟨[rowFP33_0, rowFP33_1], by decide⟩, by decide, by decide⟩
def tFP33_nolead : LevelTower rCN_cb_may_f .firstSegment baseFP33 :=
  ⟨⟨[rowFP33_0, rowFP33_1], by decide⟩, by decide, by decide⟩
def tFP33_clean : LevelTower rClean0 .firstSegment baseFP33 :=
  ⟨⟨[rowFP33_0, rowFP33_1], by decide⟩, by decide, by decide⟩

private def mkFPDecomp (r : BlockRule.{0}) (t : LevelTower r .firstSegment baseFP33)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (r.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 9).isSome = true) :
    Option (Decomposition Int) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  if ha : (Center.window? xs 0 3).isSome ∧ (Center.window? xs 5 8).isSome then
    let cA := (Center.window? xs 0 3).get ha.1
    let cB := (Center.window? xs 5 8).get ha.2
    if hfin : (0 < 9 ∧ 9 ≤ xs.length) ∧
        (∀ z ∈ [cA, cB], 0 ≤ z.start ∧ z.stop ≤ 9 ∧ xs.extract z.start z.stop = z.cover) ∧
        ([cA, cB] : List (Center Int)).Pairwise (fun a b => a.stop ≤ b.start) ∧
        (∀ i ∈ List.range 9, 0 ≤ i → i + 3 ≤ 9 → CanSeedCenter xs i = true →
          ([cA, cB] : List (Center Int)).any (fun z => decide (i < z.stop ∧ z.start < i + 3)) = true) then
      let f : Finished xs := ⟨0, 9, hfin.1, [cA, cB], hfin.2.1, hfin.2.2.1, hfin.2.2.2⟩
      let led : StageLedger r 1 xs [0, 9] := {
        validMarks := ⟨by simp, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
        price := fun i => DirectedEndpoints.fromSeg xs[i.val]
        legal := by
          intro p hp
          have heq : p = ((0, 9), 0) := by simpa using hp
          subst heq; simpa using hleg
        completed := [f]
        aligned := by simp [f]
        centers := [cA, cB]
        chronological := hfin.2.2.1
        actual := by
          intro z hz
          have h := hfin.2.1 z hz
          exact ⟨le_trans h.2.1 hfin.1.2, h.2.2⟩
        respectsCuts := by
          intro z hz j hj
          have h := hfin.2.1 z hz
          simp at hj
          rcases hj with rfl | rfl
          · exact Or.inl h.1
          · exact Or.inr h.2.1
        accounts := by
          intro b hb
          simp at hb; subst hb
          have h1 := hfin.2.1 cA (by simp)
          have h2 := hfin.2.1 cB (by simp)
          simp [f, h1.2.1, h2.2.1]
        origin := 9
        originBounded := hfin.1.2
      }
      Decomposition.ofTowerStage? t 1 fun ys ms =>
        if h1 : ys = xs then if h2 : ms = [0, 9] then some (h1 ▸ h2 ▸ led) else none else none
    else none
  else none

def dFP33_def := (mkFPDecomp rCN_cb_may_t tFP33_def (by decide) (by decide) (by decide)).get (by decide)
def dFP33_nolead := (mkFPDecomp rCN_cb_may_f tFP33_nolead (by decide) (by decide) (by decide)).get (by decide)
def dFP33_clean := (mkFPDecomp rClean0 tFP33_clean (by decide) (by decide) (by decide)).get (by decide)

theorem carryNine_default_and_cleanSplit_firstPoint_33segs :
    baseFP33.items.length = 33 ∧
    -- carryNineRule.default
    (ValidDecomp tFP33_def = true ∧ IsCanonical tFP33_def = true ∧
      firstPoint_open dFP33_def trueJudge .up 9 = false ∧
      firstPoint_close dFP33_def trueJudge .up 9 = true ∧
      firstPoint_price dFP33_def trueJudge .up 9 = true ∧
      firstPoint_openClose dFP33_def trueJudge .up 9 = false ∧
      firstPoint_closePrice dFP33_def trueJudge .up 9 = true ∧
      firstPoint_noConnDir dFP33_def trueJudge .up 9 = true) ∧
    -- carryNineRule {default with searchLead := false}
    (ValidDecomp tFP33_nolead = true ∧ IsCanonical tFP33_nolead = true ∧
      firstPoint_open dFP33_nolead trueJudge .up 9 = false ∧
      firstPoint_close dFP33_nolead trueJudge .up 9 = true ∧
      firstPoint_price dFP33_nolead trueJudge .up 9 = true) ∧
    -- cleanSplitRule
    (ValidDecomp tFP33_clean = true ∧ IsCanonical tFP33_clean = true ∧
      firstPoint_open dFP33_clean trueJudge .up 9 = false ∧
      firstPoint_close dFP33_clean trueJudge .up 9 = true ∧
      firstPoint_price dFP33_clean trueJudge .up 9 = true ∧
      firstPoint_noConnDir dFP33_clean trueJudge .up 9 = true) := by decide +kernel

/-! #### 4.5 `carryNineRule` 全部 4 组 `requireEntry` 参数：41 段规范塔上 `firstPoint` 一买翻转 -/

def pathFPReq41 : List Int :=
  [ 600, 660, 640, 650, 500,
    560, 540, 550, 450,
    490, 480, 485, 448,
    470, 465, 468, 448,
    460, 452, 456, 320,
    344, 336, 340, 200,
    240, 225, 230, 188,
    198, 194, 196, 120,
    192, 190, 191, 128,
    185, 180, 340, 80,
    100 ]

def baseFPReq41 : AltSeq Int := ⟨segsOfPath pathFPReq41, by decide⟩
def zigFPReq41 : Zigzag Int := ⟨baseFPReq41, by decide⟩
def rowFPReq41_0 : CutChain baseFPReq41.items.length :=
  ⟨[0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40], by decide, by decide, by decide⟩
def rowFPReq41_1 : CutChain baseFPReq41.items.length := ⟨[0, 40], by decide, by decide, by decide⟩

def tFP41_cb_req_t : LevelTower rCN_cb_req_t .firstSegment baseFPReq41 :=
  ⟨⟨[rowFPReq41_0, rowFPReq41_1], by decide⟩, by decide, by decide⟩
def tFP41_cb_req_f : LevelTower rCN_cb_req_f .firstSegment baseFPReq41 :=
  ⟨⟨[rowFPReq41_0, rowFPReq41_1], by decide⟩, by decide, by decide⟩
def tFP41_sd_req_t : LevelTower rCN_sd_req_t .firstSegment baseFPReq41 :=
  ⟨⟨[rowFPReq41_0, rowFPReq41_1], by decide⟩, by decide, by decide⟩
def tFP41_sd_req_f : LevelTower rCN_sd_req_f .firstSegment baseFPReq41 :=
  ⟨⟨[rowFPReq41_0, rowFPReq41_1], by decide⟩, by decide, by decide⟩

private def mkFPDecompReq (r : BlockRule.{0}) (t : LevelTower r .firstSegment baseFPReq41)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (r.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 10).isSome = true) :
    Option (Decomposition Int) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  if ha : (Center.window? xs 1 4).isSome ∧ (Center.window? xs 6 9).isSome then
    let cA := (Center.window? xs 1 4).get ha.1
    let cB := (Center.window? xs 6 9).get ha.2
    if hfin : (0 < 10 ∧ 10 ≤ xs.length) ∧
        (∀ z ∈ [cA, cB], 0 ≤ z.start ∧ z.stop ≤ 10 ∧ xs.extract z.start z.stop = z.cover) ∧
        ([cA, cB] : List (Center Int)).Pairwise (fun a b => a.stop ≤ b.start) ∧
        (∀ i ∈ List.range 10, 0 ≤ i → i + 3 ≤ 10 → CanSeedCenter xs i = true →
          ([cA, cB] : List (Center Int)).any (fun z => decide (i < z.stop ∧ z.start < i + 3)) = true) then
      let f : Finished xs := ⟨0, 10, hfin.1, [cA, cB], hfin.2.1, hfin.2.2.1, hfin.2.2.2⟩
      let led : StageLedger r 1 xs [0, 10] := {
        validMarks := ⟨by simp, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
        price := fun i => DirectedEndpoints.fromSeg xs[i.val]
        legal := by
          intro p hp
          have heq : p = ((0, 10), 0) := by simpa using hp
          subst heq; simpa using hleg
        completed := [f]
        aligned := by simp [f]
        centers := [cA, cB]
        chronological := hfin.2.2.1
        actual := by
          intro z hz
          have h := hfin.2.1 z hz
          exact ⟨le_trans h.2.1 hfin.1.2, h.2.2⟩
        respectsCuts := by
          intro z hz j hj
          have h := hfin.2.1 z hz
          simp at hj
          rcases hj with rfl | rfl
          · exact Or.inl h.1
          · exact Or.inr h.2.1
        accounts := by
          intro b hb
          simp at hb; subst hb
          have h1 := hfin.2.1 cA (by simp)
          have h2 := hfin.2.1 cB (by simp)
          simp [f, h1.2.1, h2.2.1]
        origin := 10
        originBounded := hfin.1.2
      }
      Decomposition.ofTowerStage? t 1 fun ys ms =>
        if h1 : ys = xs then if h2 : ms = [0, 10] then some (h1 ▸ h2 ▸ led) else none else none
    else none
  else none

def dFP41_cb_req_t := (mkFPDecompReq rCN_cb_req_t tFP41_cb_req_t (by decide) (by decide) (by decide)).get (by decide)
def dFP41_cb_req_f := (mkFPDecompReq rCN_cb_req_f tFP41_cb_req_f (by decide) (by decide) (by decide)).get (by decide)
def dFP41_sd_req_t := (mkFPDecompReq rCN_sd_req_t tFP41_sd_req_t (by decide) (by decide) (by decide)).get (by decide)
def dFP41_sd_req_f := (mkFPDecompReq rCN_sd_req_f tFP41_sd_req_f (by decide) (by decide) (by decide)).get (by decide)

theorem carryNine_requireEntry_all4_firstPoint_41segs :
    baseFPReq41.items.length = 41 ∧
    (ValidDecomp tFP41_cb_req_t = true ∧ IsCanonical tFP41_cb_req_t = true ∧
      firstPoint_open dFP41_cb_req_t trueJudge .up 10 = false ∧
      firstPoint_close dFP41_cb_req_t trueJudge .up 10 = true ∧
      firstPoint_price dFP41_cb_req_t trueJudge .up 10 = true) ∧
    (ValidDecomp tFP41_cb_req_f = true ∧ IsCanonical tFP41_cb_req_f = true ∧
      firstPoint_open dFP41_cb_req_f trueJudge .up 10 = false ∧
      firstPoint_close dFP41_cb_req_f trueJudge .up 10 = true ∧
      firstPoint_price dFP41_cb_req_f trueJudge .up 10 = true) ∧
    (ValidDecomp tFP41_sd_req_t = true ∧ IsCanonical tFP41_sd_req_t = true ∧
      firstPoint_open dFP41_sd_req_t trueJudge .up 10 = false ∧
      firstPoint_close dFP41_sd_req_t trueJudge .up 10 = true ∧
      firstPoint_price dFP41_sd_req_t trueJudge .up 10 = true) ∧
    (ValidDecomp tFP41_sd_req_f = true ∧ IsCanonical tFP41_sd_req_f = true ∧
      firstPoint_open dFP41_sd_req_f trueJudge .up 10 = false ∧
      firstPoint_close dFP41_sd_req_f trueJudge .up 10 = true ∧
      firstPoint_price dFP41_sd_req_f trueJudge .up 10 = true) := by decide +kernel

end RuleWitnesses

#print axioms sameLevel0_firstPoint_false
#print axioms sameLevelSearchLead0_firstPoint_false
#print axioms sameLevelSearchLead1_firstPoint_false
#print axioms sameLevel0_open_eq_close
#print axioms noCap_firstPoint_false
#print axioms searchLead_zigzag_len4_price_eq_close
#print axioms sameLevel0_osc_flat_9segs
#print axioms noCap_osc_13segs
#print axioms sameLevelSearchLead0_osc_10segs
#print axioms carryNine_all8_and_cleanSplit_osc_reachable
#print axioms carryNine_default_and_cleanSplit_firstPoint_33segs
#print axioms carryNine_requireEntry_all4_firstPoint_41segs

end Research2555.Reachability
