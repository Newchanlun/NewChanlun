import Chan.Defs.Path.History
import Chan.Defs.Level.Canonical
import Chan.Defs.Dynamics.ForceSpec
import Chan.Defs.Dynamics.Divergence
import Chan.Audit.Literal.DynamicsAndAudit

universe u

open Chan.Defs Chan.Defs.Path Chan.Defs.Level Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Signal Chan.Defs.Dynamics

/-! ### 1. Chan.Defs.Path.RevisionCount -/

/-- 原文档串反例：裸结构体可构造 `rewritten = 0` 且 `deepest = some 1`。 -/
theorem ce1_revisionCount_bare :
    ∃ r : Chan.Defs.Path.RevisionCount, r.rewritten = 0 ∧ r.deepest = some 1 :=
  ⟨⟨0, some 1⟩, rfl, rfl⟩

/-- 订正后约定核验：`Chan.Defs.Path.RevisionCount.measure` 在零修订时必有 `deepest = none`。 -/
theorem ok1_revisionCount_measure {A B Key : Type*} [DecidableEq B]
    (h : Chan.Defs.Path.History A) (tail : List A)
    (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : Chan.Defs.Path.History A → Key → Option B)
    (h0 : (Chan.Defs.Path.RevisionCount.measure h tail addresses distinct level readAt).rewritten = 0) :
    (Chan.Defs.Path.RevisionCount.measure h tail addresses distinct level readAt).deepest = none := by
  simp only [Chan.Defs.Path.RevisionCount.measure] at h0 ⊢
  have hnil := List.eq_nil_of_length_eq_zero h0
  rw [hnil]
  rfl

/-! ### 2. Chan.Defs.Level.IsGlobalCanonical -/

/-- 原文档串反例：`Chan.Defs.Level.IsGlobalCanonical` 不检查 `GlobalPrefLaws`，
    可传入恒真关系并通过类型检查，此时该谓词对任意塔都不成立。 -/
theorem ce2_isGlobalCanonical_constTrue {P : Type u} [LinearOrder P]
    {r : Chan.Defs.Level.BlockRule} {dir : Chan.Defs.Level.CoarseDirPolicy}
    {base : Chan.Defs.Alt.AltSeq P} (t : Chan.Defs.Level.LevelTower r dir base) :
    ¬ Chan.Defs.Level.IsGlobalCanonical (fun _ _ => True) t := by
  intro h
  exact h.2 t h.1 trivial

/-! ### 3. 台账 B-3：forceWeaker 的两种显式比较模式 -/

private def specEqForce : ForceSpec :=
  ⟨⟨⟨0, 1, by decide⟩, ⟨1, 2, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 原 B-3 首句反例：前后两段力度读数相等（均为 1）时，
    `ForceCompareMode.nonStrict` 判真而 `ForceCompareMode.strict` 判假。 -/
theorem ce3_forceWeaker_modes_separate :
    Chan.Defs.Dynamics.evalForce specEqForce ([0, 1, 2] : List ℚ) .up .earlier = some 1 ∧
    Chan.Defs.Dynamics.evalForce specEqForce ([0, 1, 2] : List ℚ) .up .later = some 1 ∧
    Chan.Defs.Dynamics.forceWeaker Chan.Defs.Dynamics.ForceCompareMode.nonStrict specEqForce ([0, 1, 2] : List ℚ) .up = true ∧
    Chan.Defs.Dynamics.forceWeaker Chan.Defs.Dynamics.ForceCompareMode.strict specEqForce ([0, 1, 2] : List ℚ) .up = false := by
  decide +kernel

/-! ### 4. 台账 B-19：trendWindowOfDecomp? 接受直接构造的非规范分解 -/

private def ruleAlwaysNone : BlockRule.{0} where
  rank := fun _ _ _ _ _ => none
  confirmed := fun _ _ _ _ _ => false

private def mkBoundSeg (dir : Dir) (lo hi entry exit : ℚ) (first last : Nat)
    (hle : lo ≤ hi) (hfl : first ≤ last)
    (hen : lo ≤ entry ∧ entry ≤ hi) (hex : lo ≤ exit ∧ exit ≤ hi) : Seg ℚ :=
  Seg.ofBounds dir ⟨lo, hi, hle⟩ ⟨first, last, hfl⟩ entry exit hen hex

private def segDirectedEndpoints (s : Seg ℚ) : DirectedEndpoints s where
  entry := s.entry
  exit := s.exit
  bound := ⟨rfl, rfl⟩
  entryInside := s.entryInside
  exitInside := s.exitInside
  directed := by
    cases h : s.priceDir? with
    | none =>
      unfold Seg.priceDir? at h
      split at h
      · cases h
      · split at h
        · cases h
        · exact le_antisymm (not_lt.mp ‹_›) (not_lt.mp ‹_›)
    | some d =>
      cases d
      · unfold Seg.priceDir? at h
        split at h
        · exact le_of_lt ‹_›
        · split at h <;> cases h
      · unfold Seg.priceDir? at h
        split at h
        · cases h
        · split at h
          · exact le_of_lt ‹_›
          · cases h

private def b19Seg0 : Seg ℚ := mkBoundSeg .up   0 2 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
private def b19Seg1 : Seg ℚ := mkBoundSeg .down 1 2 2 1 1 2 (by decide) (by decide) (by decide) (by decide)
private def b19Seg2 : Seg ℚ := mkBoundSeg .up   1 2 1 2 2 3 (by decide) (by decide) (by decide) (by decide)
private def b19Seg3 : Seg ℚ := mkBoundSeg .up   2 5 2 5 3 4 (by decide) (by decide) (by decide) (by decide)
private def b19Seg4 : Seg ℚ := mkBoundSeg .up   5 7 5 7 4 5 (by decide) (by decide) (by decide) (by decide)
private def b19Seg5 : Seg ℚ := mkBoundSeg .down 6 7 7 6 5 6 (by decide) (by decide) (by decide) (by decide)
private def b19Seg6 : Seg ℚ := mkBoundSeg .up   6 7 6 7 6 7 (by decide) (by decide) (by decide) (by decide)

private def b19Prev : Center ℚ := ⟨0, b19Seg0, b19Seg1, b19Seg2, [], by decide, by simp⟩
private def b19Curr : Center ℚ := ⟨4, b19Seg4, b19Seg5, b19Seg6, [], by decide, by simp⟩

private def b19Decomp : Decomposition ℚ where
  depth := 1
  rule := ruleAlwaysNone
  steps := [b19Seg0, b19Seg1, b19Seg2, b19Seg3, b19Seg4, b19Seg5, b19Seg6]
  marks := [0]
  ledger := {
    validMarks := by decide
    price := fun _ => segDirectedEndpoints _
    legal := by simp
    completed := []
    aligned := rfl
    centers := [b19Prev, b19Curr]
    chronological := by decide
    actual := by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨by decide, rfl⟩
      · exact ⟨by decide, rfl⟩
    respectsCuts := by
      intro z hz j hj
      obtain rfl := List.mem_singleton.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> decide
    accounts := by simp
    origin := 0
    originBounded := Nat.zero_le _
  }
  closingDir? := fun _ => none
  closingAtBase := fun h => by cases h

/-- 原 B-19 首句反例：`Chan.Defs.Dynamics.DivGeometry.trendWindowOfDecomp?` 接受直接构造的分解
    （`rule := ruleAlwaysNone`、`depth := 1`、`marks := [0]`，不能从任何合法塔经 `ofTowerStage?` 提取），仍成功返回趋势窗。 -/
theorem ce4_trendWindowOfDecomp_direct :
    (Chan.Defs.Dynamics.DivGeometry.trendWindowOfDecomp? b19Decomp b19Prev b19Curr ⟨7, 8, by decide⟩).isSome = true ∧
    ∀ (dir : CoarseDirPolicy) (base : AltSeq ℚ) (t : LevelTower ruleAlwaysNone dir base)
      (certify : (xs : List (Seg ℚ)) → (marks : List Nat) → Option (StageLedger ruleAlwaysNone 1 xs marks)),
      ValidDecomp t = true → Decomposition.ofTowerStage? t 1 certify ≠ some b19Decomp := by
  refine ⟨by decide +kernel, ?_⟩
  intro dir base t certify hvalid heq
  unfold ValidDecomp at hvalid
  cases hc : t.cuts with
  | nil =>
    have hs : t.stages? = some ([], Stage.bottom base) := by
      unfold LevelTower.stages?
      rw [hc]
      rfl
    unfold Decomposition.ofTowerStage? at heq
    split at heq
    · cases heq
    · rename_i levels top hs'
      rw [hs] at hs'
      cases hs'
      simp at heq
  | cons row rest =>
    unfold LevelTower.stages? at hvalid
    rw [hc] at hvalid
    simp only [realize, bind, Option.bind] at hvalid
    cases hasc : (Stage.bottom base).ascend dir row with
    | none => simp [hasc] at hvalid
    | some p =>
      rcases p with ⟨cuts0, upper⟩
      simp only [hasc] at hvalid
      cases hreal : realize dir upper rest with
      | none => simp [hreal] at hvalid
      | some q =>
        rcases q with ⟨levels, top⟩
        simp only [hreal, List.zipIdx_cons, List.all_cons, Bool.and_eq_true] at hvalid
        have hrow := hvalid.1
        unfold Stage.ascend at hasc
        split at hasc
        · cases hasc
        · rename_i hnot
          have hlen : 2 ≤ row.length := by
            have h1 : ¬ row.length < 2 := fun hlt => hnot (by simp [hlt])
            omega
          have hcuts_len : 2 ≤ cuts0.length := by
            simp only [bind, Option.bind] at hasc
            cases hmap : ((row.map fun j => (Stage.bottom base).raw.idxOf j).zip
                (row.map fun j => (Stage.bottom base).raw.idxOf j).tail).mapM
                (fun p => BlockRule.coarsen (Stage.bottom base).items p.1 p.2 dir) with
            | none => simp [hmap] at hasc
            | some blocks =>
              simp only [hmap, Option.some.injEq, Prod.mk.injEq] at hasc
              rw [← hasc.1]
              simpa using hlen
          rcases cuts0 with _ | ⟨c0, _ | ⟨c1, cs⟩⟩
          · simp at hcuts_len
          · simp at hcuts_len
          · simp [ruleAlwaysNone] at hrow

/-! ### 5. 台账 B-20：NestedDivChain 与 StrictNestedDivChain 两档实际条件 -/

private def hNest : List ℚ := [0, 10, 6, 9, 7, 10, 11]
private def s0N : Seg ℚ := mkBoundSeg .up   0 10 0 10 0 1 (by decide) (by decide) (by decide) (by decide)
private def s1N : Seg ℚ := mkBoundSeg .down 6 10 10 6 1 2 (by decide) (by decide) (by decide) (by decide)
private def s2N : Seg ℚ := mkBoundSeg .up   6 9  6 9  2 3 (by decide) (by decide) (by decide) (by decide)
private def s3N : Seg ℚ := mkBoundSeg .down 7 9  9 7  3 4 (by decide) (by decide) (by decide) (by decide)
private def s4N : Seg ℚ := mkBoundSeg .up   7 10 7 10 4 5 (by decide) (by decide) (by decide) (by decide)
private def zNest : Center ℚ := ⟨1, s1N, s2N, s3N, [], by decide, by simp⟩

private def mkTopDecomp (d : Nat) (hd : d ≠ 0) : Decomposition ℚ where
  depth := d
  rule := ruleAlwaysNone
  steps := [s0N, s1N, s2N, s3N]
  marks := [0]
  ledger := {
    validMarks := by decide
    price := fun _ => segDirectedEndpoints _
    legal := by simp
    completed := []
    aligned := rfl
    centers := [zNest]
    chronological := by decide
    actual := by
      intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact ⟨by decide, rfl⟩
    respectsCuts := by
      intro z hz j hj
      obtain rfl := List.mem_singleton.mp hz
      obtain rfl := List.mem_singleton.mp hj
      decide
    accounts := by simp
    origin := 0
    originBounded := Nat.zero_le _
  }
  closingDir? := fun i => [s0N, s1N, s2N, s3N][i]?.map Seg.dir
  closingAtBase := fun h0 => False.elim (hd h0)

private def mkTopFrame (d : Nat) (hd : d ≠ 0) : DivFrame ruleAlwaysNone d hNest where
  stage := mkTopDecomp d hd
  atRule := rfl
  atDepth := rfl
  observed := by
    intro ⟨i, hi⟩
    dsimp [mkTopDecomp] at hi ⊢
    match i with
    | 0 => exact (by decide : s0N.source.last < hNest.length ∧ DivGeometry.bounds? hNest s0N.source = some (s0N.range.lo, s0N.range.hi) ∧ hNest[s0N.source.first]? = some (segDirectedEndpoints s0N).entry ∧ hNest[s0N.source.last]? = some (segDirectedEndpoints s0N).exit)
    | 1 => exact (by decide : s1N.source.last < hNest.length ∧ DivGeometry.bounds? hNest s1N.source = some (s1N.range.lo, s1N.range.hi) ∧ hNest[s1N.source.first]? = some (segDirectedEndpoints s1N).entry ∧ hNest[s1N.source.last]? = some (segDirectedEndpoints s1N).exit)
    | 2 => exact (by decide : s2N.source.last < hNest.length ∧ DivGeometry.bounds? hNest s2N.source = some (s2N.range.lo, s2N.range.hi) ∧ hNest[s2N.source.first]? = some (segDirectedEndpoints s2N).entry ∧ hNest[s2N.source.last]? = some (segDirectedEndpoints s2N).exit)
    | 3 => exact (by decide : s3N.source.last < hNest.length ∧ DivGeometry.bounds? hNest s3N.source = some (s3N.range.lo, s3N.range.hi) ∧ hNest[s3N.source.first]? = some (segDirectedEndpoints s3N).entry ∧ hNest[s3N.source.last]? = some (segDirectedEndpoints s3N).exit)
    | _ + 4 => omega
  chronological := by dsimp [mkTopDecomp]; decide
  opened := some 4
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl rfl⟩

private def mkSubDecomp (d : Nat) (hd : d ≠ 0) : Decomposition ℚ where
  depth := d
  rule := ruleAlwaysNone
  steps := [s0N, s1N, s2N, s3N, s4N]
  marks := [0]
  ledger := {
    validMarks := by decide
    price := fun _ => segDirectedEndpoints _
    legal := by simp
    completed := []
    aligned := rfl
    centers := []
    chronological := by simp
    actual := by simp
    respectsCuts := by simp
    accounts := by simp
    origin := 0
    originBounded := Nat.zero_le _
  }
  closingDir? := fun i => [s0N, s1N, s2N, s3N, s4N][i]?.map Seg.dir
  closingAtBase := fun h0 => False.elim (hd h0)

private def mkSubFrame (d : Nat) (hd : d ≠ 0) : DivFrame ruleAlwaysNone d hNest where
  stage := mkSubDecomp d hd
  atRule := rfl
  atDepth := rfl
  observed := by
    intro ⟨i, hi⟩
    dsimp [mkSubDecomp] at hi ⊢
    match i with
    | 0 => exact (by decide : s0N.source.last < hNest.length ∧ DivGeometry.bounds? hNest s0N.source = some (s0N.range.lo, s0N.range.hi) ∧ hNest[s0N.source.first]? = some (segDirectedEndpoints s0N).entry ∧ hNest[s0N.source.last]? = some (segDirectedEndpoints s0N).exit)
    | 1 => exact (by decide : s1N.source.last < hNest.length ∧ DivGeometry.bounds? hNest s1N.source = some (s1N.range.lo, s1N.range.hi) ∧ hNest[s1N.source.first]? = some (segDirectedEndpoints s1N).entry ∧ hNest[s1N.source.last]? = some (segDirectedEndpoints s1N).exit)
    | 2 => exact (by decide : s2N.source.last < hNest.length ∧ DivGeometry.bounds? hNest s2N.source = some (s2N.range.lo, s2N.range.hi) ∧ hNest[s2N.source.first]? = some (segDirectedEndpoints s2N).entry ∧ hNest[s2N.source.last]? = some (segDirectedEndpoints s2N).exit)
    | 3 => exact (by decide : s3N.source.last < hNest.length ∧ DivGeometry.bounds? hNest s3N.source = some (s3N.range.lo, s3N.range.hi) ∧ hNest[s3N.source.first]? = some (segDirectedEndpoints s3N).entry ∧ hNest[s3N.source.last]? = some (segDirectedEndpoints s3N).exit)
    | 4 => exact (by decide : s4N.source.last < hNest.length ∧ DivGeometry.bounds? hNest s4N.source = some (s4N.range.lo, s4N.range.hi) ∧ hNest[s4N.source.first]? = some (segDirectedEndpoints s4N).entry ∧ hNest[s4N.source.last]? = some (segDirectedEndpoints s4N).exit)
    | _ + 5 => omega
  chronological := by dsimp [mkSubDecomp]; decide
  opened := some 5
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl rfl⟩

private def analyseNest20 : DivAnalysis ruleAlwaysNone := fun k h =>
  if hk3 : k = 3 ∧ h = hNest then some (hk3.1 ▸ hk3.2 ▸ mkTopFrame 3 (by decide))
  else if hk2 : k = 2 ∧ h = hNest then some (hk2.1 ▸ hk2.2 ▸ mkTopFrame 2 (by decide))
  else if hk1 : k = 1 ∧ h = hNest then some (hk1.1 ▸ hk1.2 ▸ mkTopFrame 1 (by decide))
  else none

private def analyseNest20Strict : DivAnalysis ruleAlwaysNone := fun k h =>
  if hk2 : k = 2 ∧ h = hNest then some (hk2.1 ▸ hk2.2 ▸ mkTopFrame 2 (by decide))
  else if hk1 : k = 1 ∧ h = hNest then some (hk1.1 ▸ hk1.2 ▸ mkSubFrame 1 (by decide))
  else none

private def specNest20 : ForceSpec :=
  ⟨⟨⟨0, 1, by decide⟩, ⟨4, 6, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

/-- 原 B-20 首句反例 1：主链 `Chan.Defs.Dynamics.NestedDivChain` 允许跳层（3 到 1）、
    允许跨度相等（[4, 6] 到 [4, 6]）且不要求降到 0 级；同一链上严格链判假。 -/
theorem ce5a_nested_skips_equal_nonzero :
    Chan.Defs.Dynamics.NestedDivChain ruleAlwaysNone analyseNest20 0 hNest .up specNest20 .strict
      [(3, ⟨4, 6, by decide⟩), (1, ⟨4, 6, by decide⟩)] = true ∧
    Chan.Defs.Dynamics.StrictNestedDivChain ruleAlwaysNone analyseNest20 0 hNest .up specNest20 .strict
      [(3, ⟨4, 6, by decide⟩), (1, ⟨4, 6, by decide⟩)] = false := by
  constructor
  · unfold NestedDivChain DivGeometry.checkedChain DivSegment DivOnline TrendDiv ConsolDiv
    simp only [List.head?_cons, Option.any_some, List.tail_cons, List.all_cons,
      List.all_nil, List.zip_cons_cons, List.zip_nil_right, analyseNest20,
      and_true, Bool.and_true]
    decide +kernel
  · unfold StrictNestedDivChain
    have hfalse : (([(3, (⟨4, 6, by decide⟩ : Span)), (1, (⟨4, 6, by decide⟩ : Span))].zip
        [(3, (⟨4, 6, by decide⟩ : Span)), (1, (⟨4, 6, by decide⟩ : Span))].tail).all
        fun ((k, u), (j, v)) => decide (k = j + 1 ∧ SpanWithin v u ∧ u ≠ v)) = false := by
      decide
    rw [hfalse, Bool.and_false]

/-- 原 B-20 首句反例 2：严格链 `Chan.Defs.Dynamics.StrictNestedDivChain` 要求相邻逐级递降与跨度真包含，
    但同样不要求末项降到 0 级（链 [(2, [4, 6]), (1, [4, 5])] 末层深度为 1 ≠ 0，仍判真）。 -/
theorem ce5b_strict_nonzero_depth :
    Chan.Defs.Dynamics.StrictNestedDivChain ruleAlwaysNone analyseNest20Strict 0 hNest .up specNest20 .strict
      [(2, ⟨4, 6, by decide⟩), (1, ⟨4, 5, by decide⟩)] = true := by
  unfold StrictNestedDivChain DivGeometry.checkedChain DivSegment DivOnline TrendDiv ConsolDiv
  simp only [List.head?_cons, Option.any_some, List.tail_cons, List.all_cons,
    List.all_nil, List.zip_cons_cons, List.zip_nil_right, analyseNest20Strict,
    and_true, Bool.and_true]
  decide +kernel
