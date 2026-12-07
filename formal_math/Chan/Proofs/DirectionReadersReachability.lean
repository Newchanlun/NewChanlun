module

public import Chan.Defs.Level.SameLevel
public import Chan.Defs.Level.SameLevelSearchLead
public import Chan.Defs.Level.NoCap
public import Chan.Defs.Level.Canonical
public import Chan.Defs.Alt.Zigzag
public import Chan.Proofs.CanonicalTowerBase
public import Chan.Proofs.InterfaceLaws
public import Chan.Proofs.SameLevelSearchLead
public import Chan.Proofs.DirectionReadersStructure

/-!
# 方向读取的四条一类点恒假定理、同级别起收恒等与四段前导折线定理（#2555，Refs #2570）

本模块收纳票 #2555 研究稿 `Reachability.lean` 中的六条一般性定理：

1. 四条与读取器无关的一类买卖点恒假定理（对 `Chan.Proofs.DirectionReadersDefs.firstPointWith` 成立，
   代入主干组合 `(readClose, readOpen)` 并结合 `Chan.Proofs.DirectionReadersDefs.firstPointWith_main_eq`
   即得主干 `Chan.Defs.Signal.firstPoint` 恒为 `false`；四条均对任意持证 `Decomposition` 成立，
   不限经塔提取，也不限规范塔）：
   - `Chan.Proofs.DirectionReadersReachability.sameLevel0_firstPoint_false`：
     任意宇宙 `Type u` 的线性序价格、`sameLevelRule 0 sub`、深度 1；
   - `Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead0_firstPoint_false`：
     任意宇宙 `Type u` 的线性序价格、`sameLevelSearchLeadRule 0 sub`、深度 1；
   - `Chan.Proofs.DirectionReadersReachability.sameLevelSearchLead1_firstPoint_false`：
     任意宇宙 `Type u` 的线性序价格、`sameLevelSearchLeadRule 1 sub`、深度 1
     （若最早种子始于 `s`，该完成块终止于 `s + 3`，容不下两个时间不重叠的中枢）；
   - `Chan.Proofs.DirectionReadersReachability.noCap_firstPoint_false`：
     宇宙 `Type` 中的线性序价格、`noCapRule`、任意深度
     （对 `noCapRule`，零枢分类为 `none`，单枢为 `some .consolidation`；至少两枢时首对外缘不严格分离，
     分类为 `none`。三种情况都不是目标趋势；该证明不陈述任意两个非首中枢的外缘相交）。
2. `Chan.Proofs.DirectionReadersReachability.sameLevel0_open_eq_close`：
   对任意合法塔（`ValidDecomp t = true`）在 `sameLevelRule 0 sub` 深度 1 经
   `Chan.Defs.Signal.Decomposition.ofTowerStage?` 提取的分解，任意有效段 `i` 必有
   `readOpen d i = readClose d i`。
3. `Chan.Proofs.DirectionReadersReachability.searchLead_zigzag_len4_price_eq_close`（与 #2487 相关）：
   对任意共端折线 `z : Zigzag P`，在满足长度界 `i + 4 ≤ z.val.items.length`、
   前三段不成核（`CanSeedCenter z.val.items i = false`）、每段真实端价等于折线端点
   （`s.entry = s.zigStart ∧ s.exit = s.zigEnd`）且严格非退化（`s.range.lo < s.range.hi`）的前提下，
   经 `BlockRule.coarsen z.val.items i (i + 4) .firstSegment` 得到的 4 段前导粗化段 `u`，
   其净价方向等于末子段方向（此处指这四个输入段中末段的方向）且与起笔方向相反。
-/

@[expose] public section

namespace Chan.Proofs.DirectionReadersReachability

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws
open Chan.Proofs.SameLevelSearchLead Chan.Proofs.DirectionReadersDefs Chan.Proofs.DirectionReadersStructure

universe u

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

/-- 辅助：规则在 `d.depth` 层 `rank` 恒为 `none` 时，`StageLedger.completed` 必为空，故 `firstPointWith` 恒为 `false`。 -/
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

/-- 来源研究稿 `Research2555/Reachability.lean`（`sameLevel0_firstPoint_false`）。
对任意宇宙 `Type u` 的线性序价格、任意子规则 `sub`、任意离开与连接读取器及任意持证分解 `d`，
若 `d.rule = sameLevelRule 0 sub` 且 `d.depth = 1`，则 `firstPointWith` 恒为 `false`
（该层 `rank` 恒为 `none`，合法账本无完成块）。 -/
theorem sameLevel0_firstPoint_false (sub : BlockRule.{u})
    (rL rC : DirReader P) (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (hrule : d.rule = sameLevelRule 0 sub) (hd : d.depth = 1) :
    firstPointWith rL rC d judge side cut = false := by
  apply firstPointWith_eq_false_of_rank_none
  intro past i j
  rw [hrule, hd]
  rfl

/-- 来源研究稿 `Research2555/Reachability.lean`（`sameLevelSearchLead0_firstPoint_false`）。
对任意宇宙 `Type u` 的线性序价格、任意子规则 `sub`、任意离开与连接读取器及任意持证分解 `d`，
若 `d.rule = sameLevelSearchLeadRule 0 sub` 且 `d.depth = 1`，则 `firstPointWith` 恒为 `false`
（该层 `rank` 恒为 `none`，合法账本无完成块）。 -/
theorem sameLevelSearchLead0_firstPoint_false (sub : BlockRule.{u})
    (rL rC : DirReader P) (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (hrule : d.rule = sameLevelSearchLeadRule 0 sub) (hd : d.depth = 1) :
    firstPointWith rL rC d judge side cut = false := by
  apply firstPointWith_eq_false_of_rank_none
  intro past i j
  rw [hrule, hd]
  rfl

/-- 来源研究稿 `Research2555/Reachability.lean`（`sameLevelSearchLead1_firstPoint_false`）。
对任意宇宙 `Type u` 的线性序价格、任意子规则 `sub`、任意离开与连接读取器及任意持证分解 `d`，
若 `d.rule = sameLevelSearchLeadRule 1 sub` 且 `d.depth = 1`，则对每个合法完成块，若最早种子始于 `s`，
该完成块终止于 `s + 3`，在 `s` 之前不成核、之后仅余 3 段，最多包含一个中枢，故任意读取器下 `firstPointWith` 恒为 `false`。 -/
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

/-- 来源研究稿 `Research2555/Reachability.lean`（`sameLevel0_open_eq_close`）。
对 `sameLevelRule 0 sub` 下任意合法塔（`ValidDecomp t = true`），经
`Chan.Defs.Signal.Decomposition.ofTowerStage?` 在深度 1 提取的分解中，每个底层块长恰为 3，
故所有有效段上 `readOpen d i = readClose d i`。 -/
theorem sameLevel0_open_eq_close (sub : BlockRule.{u}) {base : AltSeq P}
    (t : LevelTower (sameLevelRule 0 sub) .firstSegment base)
    (hvalid : ValidDecomp t = true) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t 1 cert = some d)
    {i : Nat} (hi : i < d.steps.length) :
    readOpen d i = readClose d i := by
  obtain ⟨row, hrow, hri, hri1, _, _, _, _, _, hiff⟩ :=
    tower_open_close_iff_odd t 0 cert d hext hi
  apply hiff.mpr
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

/-- 来源研究稿 `Research2555/Reachability.lean`（`noCap_firstPoint_false`）。
对任意 `P : Type`（宇宙 0）上的线性序价格、任意深度、任意离开与连接读取器 `rL, rC`、
任意 `judge, side, cut` 及 `noCapRule` 下的任意持证分解 `d`（不限从塔取出，也不限规范塔），
`firstPointWith rL rC d judge side cut = false`。
证明要点：对 `noCapRule`，零枢分类为 `none`，单枢为 `some .consolidation`；
至少两枢时，完成块 `[b.first, b.stop)` 的块尾不超过最早种子核 `z0` 的最大连续延伸 `z0.stop`，
首账内中枢 `c0` 的首段包含 `z0.core`，第二账内中枢 `c1` 的首段与 `z0.core` 相交，
且各自首段均位于自身的 `zZone.hull` 内，故首对外缘不严格分离，`classifyTrend b = none`。三种情况都不是目标趋势。 -/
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
      cases hcs : b.centers with
      | nil => simp [classifyTrend, hcs]
      | cons c0 rest =>
        cases rest with
        | nil => simp [classifyTrend, hcs, target]
        | cons c1 rest2 =>
          have hc0_in := b.inside c0 (by simp [hcs])
          have hc1_in := b.inside c1 (by simp [hcs])
          have hord := (List.pairwise_cons.mp (hcs ▸ b.ordered)).1 c1 (by simp)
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

section SearchLeadZigzag

variable {P : Type u} [LinearOrder P]

/-- 来源研究稿 `Research2555/Reachability.lean`（`searchLead_zigzag_len4_price_eq_close`）。
设 `z : Zigzag P` 且 `i + 4 ≤ z.val.items.length`，若前三段不成核（`CanSeedCenter z.val.items i = false`），
每段真实端价等于折线端点（`s.entry = s.zigStart ∧ s.exit = s.zigEnd`）且严格非退化（`s.range.lo < s.range.hi`），
则 4 段前导粗化段 `u` 的净价格方向等于末子段方向（此处指这四个输入段中末段的方向），且与起笔方向 `Seg.dir` 相反。 -/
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

end Chan.Proofs.DirectionReadersReachability
