module

public import Chan.Proofs.SecondPointCandidatesCausality
public import Chan.Proofs.SecondPointCandidatesAgreement
public import Chan.Proofs.DirectionReadersReachability
import Chan.Proofs.InterfaceLaws

/-!
# #2597 二类买卖点候选入口在四条规则上的不可达定理与正深度塔接缝排除（Refs #2604）

本模块收纳 8 条一般性定理（研究稿 `Structure.lean` 第五节 7 条与独审 `Audit2597.lean` 的
`cannotExtract` 1 条，以及其依赖的辅助谓词 `seamBad`）：

1. `completedTurnNoDiv_implies_firstPointWith_true`：在任意宇宙线序价格上，`completedTurnNoDiv` 为真
   蕴含特选读取器与恒真力度下的 `Chan.Proofs.DirectionReadersDefs.firstPointWith` 为真
   （非原 `judge` 下的主干 `firstPoint`）。
2. `noCap_no_trend`：在宇宙 0 线序价格上，`noCapRule` 下任意持证分解的完成块既不分类为 `.uptrend`
   也不分类为 `.downtrend`。
3. `sameLevel0_d1_c0_c3_c1_none`、`sameLevelSearchLead0_d1_c0_c3_c1_none`、
   `sameLevelSearchLead1_d1_c0_c3_c1_none`、`noCap_c0_c3_c1_none`：在 `ℚ` 上、限定深度（前三者为
   `d.depth = 1`，`noCapRule` 任意深度）且动力学上下文满足同规则前提 `hdyn` 时，
   `secondStrength?`、`cfgC3`、`cfgC1a`、`cfgC1b` 恒为 `none`。
   对这四条定理整体而言，至少在 `searchLead 1` 这项不能删除同规则前提 `hdyn`
   （混用 `ruleS` 分析器的反例见 `ChanTest.Fm2597AuditCandidatesWitnesses.hdynMatters`）。
4. `sameRule_c2a_none_on_three_rules`：在 `ℚ` 上、上下分解采用同规则（`sameLevelRule 0` 深度 1、
   `sameLevelSearchLeadRule 0` 深度 1 或 `noCapRule` 任意深度）时，`cfgC2a` 与 `cfgC2aPos` 恒为 `none`。
5. `seamBad` 与 `cannotExtract`：若分解在段 2 与段 3 处违反 `tower_seam_alternates` 的接缝反向条件，
   则该分解不能经 `Decomposition.ofTowerStage?` 从任意 `CoarseDirPolicy.firstSegment` 塔的正深度提取得到。
   本定理不否定分解本身合法，也不排除其他塔分解上出现同类信号。
-/

namespace Chan.Proofs.SecondPointCandidatesRules

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.DirectionReadersDefs
open Chan.Proofs.DirectionReadersStructure Chan.Proofs.DirectionReadersReachability
open Chan.Proofs.SecondPointCandidatesDefs
open Chan.Proofs.SecondPointCandidatesCausality
open Chan.Proofs.SecondPointCandidatesAgreement

universe u

@[expose] public section

/-- 来源独审补证 `Audit2597.lean`（`seamBad`）。
检测 `ℚ` 分解是否至少有 4 段且段 2 的收笔方向与段 3 起笔方向的反向不相等
（用于排除正深度 `firstSegment` 塔提取，见 `cannotExtract`）。 -/
def seamBad (d : Decomposition ℚ) : Bool :=
  decide (3 < d.steps.length) && decide (readClose d 2 ≠ (readOpen d 3).map Dir.flip)

end

public section

private theorem rank_none_implies_completed_nil {P : Type u} [LinearOrder P]
    (d : Decomposition P)
    (hnone : ∀ past i j, d.rule.rank d.depth d.steps past i j = none) :
    d.ledger.completed = [] := by
  cases hc : d.ledger.completed with
  | nil => rfl
  | cons b bs =>
    exfalso
    have hal := d.ledger.aligned
    rw [hc] at hal
    have hne : (d.marks.zip d.marks.tail) ≠ [] := by
      intro hem; rw [hem] at hal; simp at hal
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨k, hk, _⟩ := List.mem_iff_getElem.mp hp
    have hqmem : ((d.marks.zip d.marks.tail).zipIdx)[k]'(by rw [List.length_zipIdx]; exact hk) ∈
        (d.marks.zip d.marks.tail).zipIdx := List.getElem_mem _
    have hleg := d.ledger.legal _ hqmem
    rw [hnone] at hleg
    simp at hleg

private theorem no_trend_completed_implies_completedTurnNoDiv_false {P : Type u} [LinearOrder P]
    (d : Decomposition P) (side : Dir) (cut : Nat)
    (hno : ∀ b ∈ d.ledger.completed,
      classifyTrend b ≠ some .uptrend ∧ classifyTrend b ≠ some .downtrend) :
    completedTurnNoDiv d side cut = false := by
  unfold completedTurnNoDiv
  cases side with
  | up =>
    dsimp only
    rw [Bool.and_eq_false_iff]
    right
    rw [List.any_eq_false]
    intro b hb
    simp [(hno b hb).2]
  | down =>
    dsimp only
    rw [Bool.and_eq_false_iff]
    right
    rw [List.any_eq_false]
    intro b hb
    simp [(hno b hb).1]

private theorem no_trend_completed_implies_oldTrend_none
    (d : Decomposition ℚ) (side : Dir) (turn : Nat)
    (hno : ∀ b ∈ d.ledger.completed,
      classifyTrend b ≠ some .uptrend ∧ classifyTrend b ≠ some .downtrend) :
    oldTrend? d side turn = none := by
  unfold oldTrend?
  have hfind : (d.ledger.completed.zip d.ledger.completed.tail).find? (fun p =>
      decide (p.1.stop = p.2.first ∧ classifyTrend p.1 = some (DivGeometry.trendKind side)) &&
        (classifyTrend p.2).any (fun kind => kind != DivGeometry.trendKind side) &&
        d.steps[p.1.stop - 1]?.any (fun s => s.source.last == turn)) = none := by
    rw [List.find?_eq_none]
    intro p hp
    have hp1 : p.1 ∈ d.ledger.completed := (List.of_mem_zip hp).1
    have hnt := hno p.1 hp1
    have hne : classifyTrend p.1 ≠ some (DivGeometry.trendKind side) := by
      cases side with
      | up => exact hnt.1
      | down => exact hnt.2
    simp [hne]
  change (Option.bind ((d.ledger.completed.zip d.ledger.completed.tail).find? _) _) = none
  rw [hfind]
  rfl

/-- 来源研究稿 `Research2597/Structure.lean`（`completedTurnNoDiv_implies_firstPointWith_true`）。
在任意宇宙线序价格上，`completedTurnNoDiv d side cut = true` 蕴含特选读取器与恒真力度下的
`Chan.Proofs.DirectionReadersDefs.firstPointWith` 返回 `true`（不蕴含原 `judge` 下的主干 `firstPoint`）。 -/
theorem completedTurnNoDiv_implies_firstPointWith_true {P : Type u} [LinearOrder P]
    (d : Decomposition P) (side : Dir) (cut : Nat)
    (h : completedTurnNoDiv d side cut = true) :
    firstPointWith readClose (fun _ _ => some side.flip) d (fun _ _ _ _ => true) side cut = true := by
  unfold completedTurnNoDiv at h
  unfold firstPointWith readClose
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  rw [List.any_eq_true] at h ⊢
  rcases h.2 with ⟨b, hb, hcond⟩
  refine ⟨b, hb, ?_⟩
  simp only [Bool.and_eq_true] at hcond ⊢
  refine ⟨hcond.1, ?_⟩
  have h2 := hcond.2
  cases hrev : b.centers.reverse with
  | nil => simp [hrev] at h2
  | cons z rest =>
    cases rest with
    | nil => simp [hrev] at h2
    | cons prev _ =>
      cases hcl : d.closingDir? (cut - 1) with
      | none => simp [hrev, hcl] at h2
      | some closing =>
        cases hp : d.prices? (cut - 1) with
        | none => simp [hrev, hcl, hp] at h2
        | some pr =>
          rcases pr with ⟨_, lastPrice⟩
          simp only [hrev, hcl, hp, Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
          refine ⟨⟨⟨h2.1.1, h2.1.2.1, h2.1.2.2⟩, h2.2⟩, ?_⟩
          rw [List.any_eq_true]
          have hpos : 0 < z.start - prev.stop := by omega
          have hprevIn : prev ∈ b.centers := by
            have : prev ∈ b.centers.reverse := by rw [hrev]; exact List.mem_cons_of_mem _ List.mem_cons_self
            exact List.mem_reverse.mp this
          have hprevStopLt : prev.stop < d.steps.length := by
            have hbi := b.inside prev hprevIn
            have hzIn : z ∈ b.centers := by
              have : z ∈ b.centers.reverse := by rw [hrev]; exact List.mem_cons_self
              exact List.mem_reverse.mp this
            have hzi := b.inside z hzIn
            have hbb := b.bounded.2
            have hzsz : z.start + 3 ≤ z.stop := by unfold Center.stop Center.cover; simp
            have := hbi.2.1
            omega
          refine ⟨0, List.mem_range.mpr hpos, ?_⟩
          have hget : d.steps[prev.stop + 0]? = some (d.steps[prev.stop]'hprevStopLt) := by
            simp [List.getElem?_eq_getElem hprevStopLt]
          rw [hget]
          simp [h2.1.2.2]

private theorem sameLevel_atDepth_no_trend {P : Type u} [LinearOrder P]
    (atD : Nat) (sub : BlockRule.{u}) (d : Decomposition P)
    (hrule : d.rule = sameLevelRule atD sub) (hd : d.depth = atD) :
    ∀ b ∈ d.ledger.completed,
      classifyTrend b ≠ some .uptrend ∧ classifyTrend b ≠ some .downtrend := by
  intro b hb
  have hlen : b.stop = b.first + 3 := by
    have hmemMap : (b.first, b.stop) ∈ d.ledger.completed.map (fun x => (x.first, x.stop)) :=
      List.mem_map.mpr ⟨b, hb, rfl⟩
    rw [d.ledger.aligned] at hmemMap
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmemMap
    have hqmem := List.getElem_mem (l := (d.marks.zip d.marks.tail).zipIdx) (n := k) (by rw [List.length_zipIdx]; exact hk)
    have hleg := d.ledger.legal _ hqmem
    simp only [List.getElem_zipIdx, hget, hrule, hd, sameLevelRule, Nat.lt_irrefl, ↓reduceIte,
      beq_self_eq_true, Bool.true_and] at hleg
    by_cases heq : b.stop = b.first + 3
    · exact heq
    · simp [heq] at hleg
  cases hcs : b.centers with
  | nil => simp [classifyTrend, hcs]
  | cons c1 rest =>
    cases rest with
    | nil => simp [classifyTrend, hcs]
    | cons c2 rest2 =>
      exfalso
      have hc1 := b.inside c1 (by rw [hcs]; exact List.mem_cons_self)
      have hc2 := b.inside c2 (by rw [hcs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have hord := b.ordered
      rw [hcs, List.pairwise_cons] at hord
      have h12 : c1.stop ≤ c2.start := hord.1 c2 List.mem_cons_self
      have hsz1 : c1.start + 3 ≤ c1.stop := by unfold Center.stop Center.cover; simp
      have hsz2 : c2.start + 3 ≤ c2.stop := by unfold Center.stop Center.cover; simp
      omega

private theorem sameLevelSearchLead_atDepth_no_trend {P : Type u} [LinearOrder P]
    (atD : Nat) (sub : BlockRule.{u}) (d : Decomposition P)
    (hrule : d.rule = sameLevelSearchLeadRule atD sub) (hd : d.depth = atD) :
    ∀ b ∈ d.ledger.completed,
      classifyTrend b ≠ some .uptrend ∧ classifyTrend b ≠ some .downtrend := by
  intro b hb
  cases hcs : b.centers with
  | nil => simp [classifyTrend, hcs]
  | cons c1 rest =>
    cases rest with
    | nil => simp [classifyTrend, hcs]
    | cons c2 rest2 =>
      exfalso
      have hmemMap : (b.first, b.stop) ∈ d.ledger.completed.map (fun x => (x.first, x.stop)) :=
        List.mem_map.mpr ⟨b, hb, rfl⟩
      rw [d.ledger.aligned] at hmemMap
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmemMap
      have hqmem := List.getElem_mem (l := (d.marks.zip d.marks.tail).zipIdx) (n := k) (by rw [List.length_zipIdx]; exact hk)
      have hleg := d.ledger.legal _ hqmem
      simp only [List.getElem_zipIdx, hget, hrule, hd, sameLevelSearchLeadRule, Nat.lt_irrefl,
        ↓reduceIte, beq_self_eq_true] at hleg
      cases hfs : firstSeedFrom d.steps b.first with
      | none => simp [hfs] at hleg
      | some s =>
        simp only [hfs] at hleg
        have hstopEq : b.stop = s + 3 := by
          by_cases he : b.stop = s + 3
          · exact he
          · simp [he] at hleg
        have hc1 := b.inside c1 (by rw [hcs]; exact List.mem_cons_self)
        have hc2 := b.inside c2 (by rw [hcs]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        have hord := b.ordered
        rw [hcs, List.pairwise_cons] at hord
        have h12 : c1.stop ≤ c2.start := hord.1 c2 List.mem_cons_self
        have hsz1 : c1.start + 3 ≤ c1.stop := by unfold Center.stop Center.cover; simp
        have hsz2 : c2.start + 3 ≤ c2.stop := by unfold Center.stop Center.cover; simp
        have hinfo := firstSeedFrom_info hfs
        have hnoEarlier : s ≤ c1.start := by
          by_contra hlt
          have hno := hinfo.2.2 c1.start hc1.1 (by omega)
          have hlen3 : c1.start + 3 ≤ d.steps.length := by have := b.bounded.2; omega
          have hex3 : d.steps.extract c1.start (c1.start + 3) = [c1.a, c1.b, c1.c] := by
            have ht := congrArg (List.take 3) hc1.2.2
            have htk : (d.steps.extract c1.start c1.stop).take 3 = d.steps.extract c1.start (c1.start + 3) := by
              simp only [List.extract, List.take_take]; congr 1; omega
            rw [htk] at ht; simpa [Center.cover] using ht
          have hw : (Center.window? d.steps c1.start (c1.start + 3)).isSome = true := by
            unfold Center.window?
            simp only [show ¬ (c1.start + 3 > d.steps.length) by omega, ↓reduceIte, hex3]
            rw [dite_eq_left c1.seed]
            have hem : ∀ x ∈ ([] : List (Seg P)),
                overlaps (⟨(seedBounds c1.a c1.b c1.c).1, (seedBounds c1.a c1.b c1.c).2, c1.seed⟩ : Bar P) x.range := by simp
            rw [dite_eq_left hem]; rfl
          rw [hw] at hno; contradiction
        omega

private theorem win_start_stop_aux {P : Type u} [LinearOrder P] {xs : List (Seg P)} {s j : Nat} {z : Center P}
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

private theorem zZone_contains_a_aux {P : Type} [LinearOrder P] (z : Center P) :
    z.zZone.hull.lo ≤ z.a.range.lo ∧ z.a.range.hi ≤ z.zZone.hull.hi := by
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
  exact (hfold ⟨z.core, z.core, le_refl _, le_refl _⟩ z.zSegs z.a).1 (by simp [Center.zSegs, Center.cover])

private theorem firstBreakOrExpand?_stop_le_aux {P : Type} [LinearOrder P]
    {xs : List (Seg P)} {seed stop : Nat} {reqThird flag : Bool}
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
                    rw [hnxt] at hlv; cases hlv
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
                    rw [hnxt] at hlv; cases hlv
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

/-- 来源研究稿 `Research2597/Structure.lean`（`noCap_no_trend`）。
在宇宙 0 线序价格上，`noCapRule` 下任意深度持证分解中的完成块既不分类为 `.uptrend` 也不分类为 `.downtrend`。 -/
theorem noCap_no_trend {P : Type} [LinearOrder P] (d : Decomposition P)
    (hrule : d.rule = noCapRule) :
    ∀ b ∈ d.ledger.completed,
      classifyTrend b ≠ some .uptrend ∧ classifyTrend b ≠ some .downtrend := by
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
      obtain ⟨z0, hz0, hstople⟩ := firstBreakOrExpand?_stop_le_aux hft'
      have hinfo := firstSeedFrom_info hf
      have hz0_ss := win_start_stop_aux hz0
      have hz0_stop : z0.stop = seed + extRun (d.steps.take t) seed := hz0_ss.2.1
      cases hcs : b.centers with
      | nil => simp [classifyTrend, hcs]
      | cons c0 rest =>
        cases rest with
        | nil => simp [classifyTrend, hcs]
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
          have hc0z := zZone_contains_a_aux c0
          have hc1z := zZone_contains_a_aux c1
          have hov1 : c1.zZone.hull.lo ≤ c0.zZone.hull.hi := by
            unfold overlaps at hc1_ov_z0
            have h1 : c1.a.range.lo ≤ z0.core.hi := le_trans (le_max_right _ _) (le_trans hc1_ov_z0 (min_le_left _ _))
            exact le_trans hc1z.1 (le_trans h1 (le_trans hz0_in_c0a.2 hc0z.2))
          have hov2 : c0.zZone.hull.lo ≤ c1.zZone.hull.hi := by
            unfold overlaps at hc1_ov_z0
            have h2 : z0.core.lo ≤ c1.a.range.hi := le_trans (le_max_left _ _) (le_trans hc1_ov_z0 (min_le_right _ _))
            exact le_trans hc0z.1 (le_trans hz0_in_c0a.1 (le_trans h2 hc1z.2))
          have hnotUp : ¬ gapUp c0.zZone.hull c1.zZone.hull := by
            unfold gapUp; exact not_lt_of_ge hov1
          have hnotDn : ¬ gapDown c0.zZone.hull c1.zZone.hull := by
            unfold gapDown; exact not_lt_of_ge hov2
          have hcls : classifyTrend b = none := by
            unfold classifyTrend
            rw [hcs]
            simp [hnotUp, hnotDn]
          simp [hcls]

private theorem c1_none_of_no_trend_at_depth
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat)
    (hno : ∀ ctx, dynCtx? = some ctx → ∀ hAll g, ctx.analyse d.depth hAll = some g →
      ∀ b ∈ g.stage.ledger.completed,
        classifyTrend b ≠ some .uptrend ∧ classifyTrend b ≠ some .downtrend) :
    secondStrengthWith cfgC1a d judge consol subCtx? dynCtx? side cut = none ∧
    secondStrengthWith cfgC1b d judge consol subCtx? dynCtx? side cut = none := by
  have hc1a : evalFullAnchor .smallDivTurnExPost d judge subCtx? dynCtx? side cut = false := by
    unfold evalFullAnchor
    by_cases hlt : cut < 3
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      cases hdy : dynCtx? with
      | none => rfl
      | some ctx =>
        cases d.steps[cut - 3]? with
        | none => rfl
        | some prev =>
          exact smallDivTriggersBigTurn_false_of_oldTrend_none ctx.rule ctx.analyse
            ctx.small d.depth ctx.subSince prev.source.last
            (ctx.h.take (prev.source.last + 1)) (ctx.h.drop (prev.source.last + 1) ++ ctx.tail)
            side.flip ctx.subSpec ctx.mode
            (fun g hg => no_trend_completed_implies_oldTrend_none g.stage side.flip prev.source.last
              (hno ctx hdy _ g hg))
  have hc1b : evalFullAnchor .turnNoSameDivExPost d judge subCtx? dynCtx? side cut = false := by
    unfold evalFullAnchor
    by_cases hlt : cut < 3
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      cases hdy : dynCtx? with
      | none => rfl
      | some ctx =>
        cases d.steps[cut - 3]? with
        | none => rfl
        | some prev =>
          exact turnWithoutSameLevelDiv_false_of_oldTrend_none ctx.rule ctx.analyse
            d.depth ctx.bigSince
            (ctx.h.take (prev.source.last + 1)) (ctx.h.drop (prev.source.last + 1) ++ ctx.tail)
            side.flip ctx.bigSpec ctx.mode
            (fun g hg => no_trend_completed_implies_oldTrend_none g.stage side.flip _
              (hno ctx hdy _ g hg))
  exact ⟨by unfold secondStrengthWith cfgC1a; simp [hc1a],
         by unfold secondStrengthWith cfgC1b; simp [hc1b]⟩

/-- 来源研究稿 `Research2597/Structure.lean`（`sameLevel0_d1_c0_c3_c1_none`）。
在 `ℚ` 上、`d.rule = sameLevelRule 0 sub`、`d.depth = 1` 且动力学上下文规则与之相同（`hdyn`）时，
`secondStrength?`、`cfgC3`、`cfgC1a`、`cfgC1b` 均返回 `none`。 -/
theorem sameLevel0_d1_c0_c3_c1_none (sub : BlockRule.{0})
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat)
    (hrule : d.rule = sameLevelRule 0 sub) (hd : d.depth = 1)
    (hdyn : ∀ ctx, dynCtx? = some ctx → ctx.rule = sameLevelRule 0 sub) :
    secondStrength? d judge side cut = none ∧
    secondStrengthCore cfgC3 d judge consol subCtx? side cut = none ∧
    secondStrengthWith cfgC1a d judge consol subCtx? dynCtx? side cut = none ∧
    secondStrengthWith cfgC1b d judge consol subCtx? dynCtx? side cut = none := by
  have hfp : firstPoint d judge side (cut - 2) = false := by
    rw [← firstPointWith_main_eq]
    exact sameLevel0_firstPoint_false sub readClose readOpen d judge side (cut - 2) hrule hd
  have hcomp : d.ledger.completed = [] := by
    apply rank_none_implies_completed_nil d
    intro past i j; rw [hrule, hd]; rfl
  have hc3 : completedTurnNoDiv d side (cut - 2) = false := by
    apply no_trend_completed_implies_completedTurnNoDiv_false
    intro b hb; rw [hcomp] at hb; simp at hb
  have hc1 := c1_none_of_no_trend_at_depth d judge consol subCtx? dynCtx? side cut (by
    intro ctx hdy hAll g _ b hb
    have hgRule : g.stage.rule = sameLevelRule 0 sub := by rw [g.atRule, hdyn ctx hdy]
    have hgDepth : g.stage.depth = 1 := by rw [g.atDepth, hd]
    have hgComp : g.stage.ledger.completed = [] := by
      apply rank_none_implies_completed_nil g.stage
      intro past i j; rw [hgRule, hgDepth]; rfl
    rw [hgComp] at hb; simp at hb)
  refine ⟨main_none_of_not_firstPoint d judge side cut hfp, ?_, hc1.1, hc1.2⟩
  unfold secondStrengthCore cfgC3 evalCoreAnchor; simp [hc3]

/-- 来源研究稿 `Research2597/Structure.lean`（`sameLevelSearchLead0_d1_c0_c3_c1_none`）。
在 `ℚ` 上、`d.rule = sameLevelSearchLeadRule 0 sub`、`d.depth = 1` 且动力学上下文规则与之相同（`hdyn`）时，
`secondStrength?`、`cfgC3`、`cfgC1a`、`cfgC1b` 均返回 `none`。 -/
theorem sameLevelSearchLead0_d1_c0_c3_c1_none (sub : BlockRule.{0})
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat)
    (hrule : d.rule = sameLevelSearchLeadRule 0 sub) (hd : d.depth = 1)
    (hdyn : ∀ ctx, dynCtx? = some ctx → ctx.rule = sameLevelSearchLeadRule 0 sub) :
    secondStrength? d judge side cut = none ∧
    secondStrengthCore cfgC3 d judge consol subCtx? side cut = none ∧
    secondStrengthWith cfgC1a d judge consol subCtx? dynCtx? side cut = none ∧
    secondStrengthWith cfgC1b d judge consol subCtx? dynCtx? side cut = none := by
  have hfp : firstPoint d judge side (cut - 2) = false := by
    rw [← firstPointWith_main_eq]
    exact sameLevelSearchLead0_firstPoint_false sub readClose readOpen d judge side (cut - 2) hrule hd
  have hcomp : d.ledger.completed = [] := by
    apply rank_none_implies_completed_nil d
    intro past i j; rw [hrule, hd]; rfl
  have hc3 : completedTurnNoDiv d side (cut - 2) = false := by
    apply no_trend_completed_implies_completedTurnNoDiv_false
    intro b hb; rw [hcomp] at hb; simp at hb
  have hc1 := c1_none_of_no_trend_at_depth d judge consol subCtx? dynCtx? side cut (by
    intro ctx hdy hAll g _ b hb
    have hgRule : g.stage.rule = sameLevelSearchLeadRule 0 sub := by rw [g.atRule, hdyn ctx hdy]
    have hgDepth : g.stage.depth = 1 := by rw [g.atDepth, hd]
    have hgComp : g.stage.ledger.completed = [] := by
      apply rank_none_implies_completed_nil g.stage
      intro past i j; rw [hgRule, hgDepth]; rfl
    rw [hgComp] at hb; simp at hb)
  refine ⟨main_none_of_not_firstPoint d judge side cut hfp, ?_, hc1.1, hc1.2⟩
  unfold secondStrengthCore cfgC3 evalCoreAnchor; simp [hc3]

/-- 来源研究稿 `Research2597/Structure.lean`（`sameLevelSearchLead1_d1_c0_c3_c1_none`）。
在 `ℚ` 上、`d.rule = sameLevelSearchLeadRule 1 sub`、`d.depth = 1` 且动力学上下文规则与之相同（`hdyn`）时，
`secondStrength?`、`cfgC3`、`cfgC1a`、`cfgC1b` 均返回 `none`。
去掉 `hdyn` 后 `C1a`/`C1b` 可非空（反例见 `ChanTest.Fm2597AuditCandidatesWitnesses.hdynMatters`）。 -/
theorem sameLevelSearchLead1_d1_c0_c3_c1_none (sub : BlockRule.{0})
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat)
    (hrule : d.rule = sameLevelSearchLeadRule 1 sub) (hd : d.depth = 1)
    (hdyn : ∀ ctx, dynCtx? = some ctx → ctx.rule = sameLevelSearchLeadRule 1 sub) :
    secondStrength? d judge side cut = none ∧
    secondStrengthCore cfgC3 d judge consol subCtx? side cut = none ∧
    secondStrengthWith cfgC1a d judge consol subCtx? dynCtx? side cut = none ∧
    secondStrengthWith cfgC1b d judge consol subCtx? dynCtx? side cut = none := by
  have hfp : firstPoint d judge side (cut - 2) = false := by
    rw [← firstPointWith_main_eq]
    exact sameLevelSearchLead1_firstPoint_false sub readClose readOpen d judge side (cut - 2) hrule hd
  have hc3 : completedTurnNoDiv d side (cut - 2) = false :=
    no_trend_completed_implies_completedTurnNoDiv_false d side (cut - 2)
      (sameLevelSearchLead_atDepth_no_trend 1 sub d hrule hd)
  have hc1 := c1_none_of_no_trend_at_depth d judge consol subCtx? dynCtx? side cut (by
    intro ctx hdy hAll g _
    exact sameLevelSearchLead_atDepth_no_trend 1 sub g.stage
      (by rw [g.atRule, hdyn ctx hdy]) (by rw [g.atDepth, hd]))
  refine ⟨main_none_of_not_firstPoint d judge side cut hfp, ?_, hc1.1, hc1.2⟩
  unfold secondStrengthCore cfgC3 evalCoreAnchor; simp [hc3]

/-- 来源研究稿 `Research2597/Structure.lean`（`noCap_c0_c3_c1_none`）。
在 `ℚ` 上、`d.rule = noCapRule`（任意深度）且动力学上下文规则同为 `noCapRule`（`hdyn`）时，
`secondStrength?`、`cfgC3`、`cfgC1a`、`cfgC1b` 均返回 `none`。 -/
theorem noCap_c0_c3_c1_none
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (subCtx? : Option (SubFirstCtx ℚ)) (dynCtx? : Option DynamicsCtx)
    (side : Dir) (cut : Nat)
    (hrule : d.rule = noCapRule)
    (hdyn : ∀ ctx, dynCtx? = some ctx → ctx.rule = noCapRule) :
    secondStrength? d judge side cut = none ∧
    secondStrengthCore cfgC3 d judge consol subCtx? side cut = none ∧
    secondStrengthWith cfgC1a d judge consol subCtx? dynCtx? side cut = none ∧
    secondStrengthWith cfgC1b d judge consol subCtx? dynCtx? side cut = none := by
  have hfp : firstPoint d judge side (cut - 2) = false := by
    rw [← firstPointWith_main_eq]
    exact noCap_firstPoint_false readClose readOpen d judge side (cut - 2) hrule
  have hc3 : completedTurnNoDiv d side (cut - 2) = false := by
    cases h : completedTurnNoDiv d side (cut - 2) with
    | false => rfl
    | true =>
      have h1 := completedTurnNoDiv_implies_firstPointWith_true d side (cut - 2) h
      have h0 := noCap_firstPoint_false readClose (fun _ _ => some side.flip) d (fun _ _ _ _ => true) side (cut - 2) hrule
      rw [h0] at h1; contradiction
  have hc1 := c1_none_of_no_trend_at_depth d judge consol subCtx? dynCtx? side cut (by
    intro ctx hdy hAll g _
    exact noCap_no_trend g.stage (by rw [g.atRule, hdyn ctx hdy]))
  refine ⟨main_none_of_not_firstPoint d judge side cut hfp, ?_, hc1.1, hc1.2⟩
  unfold secondStrengthCore cfgC3 evalCoreAnchor; simp [hc3]

/-- 来源研究稿 `Research2597/Structure.lean`（`sameRule_c2a_none_on_three_rules`）。
在 `ℚ` 上，当次级分解 `ctx.dSub` 与主分解 `d` 沿用同一规则，且满足 `sameLevelRule 0` 深度 1、
`sameLevelSearchLeadRule 0` 深度 1 或 `noCapRule` 任意深度之一时，`cfgC2a` 与 `cfgC2aPos` 返回 `none`。 -/
theorem sameRule_c2a_none_on_three_rules (sub : BlockRule.{0})
    (d : Decomposition ℚ) (judge : StrengthJudge ℚ) (consol : RetestConsolJudge ℚ)
    (ctx : SubFirstCtx ℚ) (side : Dir) (cut : Nat)
    (hcases : (d.rule = sameLevelRule 0 sub ∧ d.depth = 1 ∧ ctx.dSub.rule = sameLevelRule 0 sub) ∨
              (d.rule = sameLevelSearchLeadRule 0 sub ∧ d.depth = 1 ∧ ctx.dSub.rule = sameLevelSearchLeadRule 0 sub) ∨
              (d.rule = noCapRule ∧ ctx.dSub.rule = noCapRule)) :
    secondStrengthCore cfgC2a d judge consol (some ctx) side cut = none ∧
    secondStrengthCore cfgC2aPos d judge consol (some ctx) side cut = none := by
  have hsubFalse : subFirstAnchor d ctx side cut = false := by
    unfold subFirstAnchor
    by_cases hlt : cut < 3
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      by_cases hdep : ctx.dSub.depth < d.depth
      · have hfpSub : firstPoint ctx.dSub ctx.subJudge side ctx.subCut = false := by
          rcases hcases with ⟨_, hd, hrSub⟩ | ⟨_, hd, hrSub⟩ | ⟨_, hrSub⟩
          · have hdSub0 : ctx.dSub.depth = 0 := by omega
            have hnt := sameLevel_atDepth_no_trend 0 sub ctx.dSub hrSub hdSub0
            cases hfp : firstPoint ctx.dSub ctx.subJudge side ctx.subCut with
            | false => rfl
            | true =>
              have hc := firstPoint_implies_completedTurnNoDiv ctx.dSub ctx.subJudge side ctx.subCut hfp
              have h0 := no_trend_completed_implies_completedTurnNoDiv_false ctx.dSub side ctx.subCut hnt
              rw [h0] at hc; contradiction
          · have hdSub0 : ctx.dSub.depth = 0 := by omega
            have hnt := sameLevelSearchLead_atDepth_no_trend 0 sub ctx.dSub hrSub hdSub0
            cases hfp : firstPoint ctx.dSub ctx.subJudge side ctx.subCut with
            | false => rfl
            | true =>
              have hc := firstPoint_implies_completedTurnNoDiv ctx.dSub ctx.subJudge side ctx.subCut hfp
              have h0 := no_trend_completed_implies_completedTurnNoDiv_false ctx.dSub side ctx.subCut hnt
              rw [h0] at hc; contradiction
          · rw [← firstPointWith_main_eq]
            exact noCap_firstPoint_false readClose readOpen ctx.dSub ctx.subJudge side ctx.subCut hrSub
        simp [hfpSub]
      · simp [hdep]
  constructor
  · unfold secondStrengthCore cfgC2a evalCoreAnchor; simp [hsubFalse]
  · unfold secondStrengthCore cfgC2aPos evalCoreAnchor; simp [hsubFalse]

/-- 来源独审补证 `Audit2597.lean`（`cannotExtract`）。
若 `seamBad d = true`，则对任意 `LevelTower r .firstSegment base`、任意自然数 `n` 与认证回调 `cert`，
`Decomposition.ofTowerStage? t (n + 1) cert` 不可能等于 `some d`。
证明直接复用主干 `Chan.Proofs.DirectionReadersStructure.tower_seam_alternates`。 -/
theorem cannotExtract {r : BlockRule.{0}} {base : AltSeq ℚ}
    (t : LevelTower r .firstSegment base) (n : Nat) (cert) (d : Decomposition ℚ)
    (bad : seamBad d = true) :
    Decomposition.ofTowerStage? t (n + 1) cert ≠ some d := by
  intro h
  simp [seamBad] at bad
  exact bad.2 (tower_seam_alternates t n cert d h (i := 2) bad.1)

end

end Chan.Proofs.SecondPointCandidatesRules
