import Chan.Defs.Dynamics.Divergence
import Chan.Proofs.RealEndpoints
import Mathlib.Tactic

namespace Research2556.Part3

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry

/-! ## 第 3 处：区间套的右端点 -/

/-- 区间套右端点的四种候选规格（后三种将在内核证明全称等价）。 -/
inductive RightEndPolicy where
  | unconstrained   -- N1: 不要求（主干现行）
  | lastAtNow       -- N2: 下层末项右端点等于当下 h.length - 1
  | allAtNow        -- N3a: 每一层右端点等于当下 h.length - 1
  | pairwiseAligned -- N3b: 相邻两层右端点对齐 u.last = v.last
  deriving DecidableEq

/-- 仅检验右端点附加条件。 -/
def rightEndCheck (policy : RightEndPolicy) (h : List ℚ) (chain : List (Nat × Span)) : Bool :=
  match policy with
  | .unconstrained => true
  | .lastAtNow => chain.getLast?.any (fun (_, s) => s.last + 1 == h.length)
  | .allAtNow => chain.all (fun (_, s) => s.last + 1 == h.length)
  | .pairwiseAligned => (chain.zip chain.tail).all (fun ((_, u), (_, v)) => u.last == v.last)

/-- 将主干 `NestedDivChain` 按右端点策略参数化。 -/
def nestedDivChainWith (policy : RightEndPolicy)
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span)) : Bool :=
  NestedDivChain rule analyse since h side spec mode chain && rightEndCheck policy h chain

/-- 将主干 `StrictNestedDivChain` 按右端点策略参数化。 -/
def strictNestedDivChainWith (policy : RightEndPolicy)
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span)) : Bool :=
  StrictNestedDivChain rule analyse since h side spec mode chain && rightEndCheck policy h chain

/-- 建议派生谓词（当下定位版区间套）：保留现有 `NestedDivChain`，独立附加当下右端点约束。 -/
def PinnedNestedDivChain (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span)) : Bool :=
  nestedDivChainWith .allAtNow rule analyse since h side spec mode chain

/-- 建议派生谓词（当下定位版严格区间套）。 -/
def StrictPinnedNestedDivChain (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span)) : Bool :=
  strictNestedDivChainWith .allAtNow rule analyse since h side spec mode chain

/-- N1 与主干 `NestedDivChain` 逐定义相等（化简 `&& true`）。 -/
theorem nestedDivChainWith_unconstrained_eq
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span)) :
    nestedDivChainWith .unconstrained rule analyse since h side spec mode chain =
    NestedDivChain rule analyse since h side spec mode chain := by
  simp [nestedDivChainWith, rightEndCheck]

/-- N1 与主干 `StrictNestedDivChain` 逐定义相等。 -/
theorem strictNestedDivChainWith_unconstrained_eq
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span)) :
    strictNestedDivChainWith .unconstrained rule analyse since h side spec mode chain =
    StrictNestedDivChain rule analyse since h side spec mode chain := by
  simp [strictNestedDivChainWith, rightEndCheck]

/-! ### 核心引理：顶层 DivSegment 恒以当下 h.length - 1 为右端点 -/

private theorem span?_eq_some_last {a b : Nat} {s : Span} (h : span? a b = some s) :
    s.last = b := by
  unfold span? at h
  split at h
  · cases h; rfl
  · cases h

private theorem window?_eq_some_later {a c : Span} {z : Center ℚ} {w : ForceWindow}
    (h : DivGeometry.window? a c z = some w) : w.later = c := by
  unfold DivGeometry.window? at h
  split at h
  · cases h; rfl
  · cases h

private theorem trendWindowOfDecomp?_later {d : Decomposition ℚ} {prev z : Center ℚ} {c : Span}
    {w : ForceWindow} (h : trendWindowOfDecomp? d prev z c = some w) : w.later = c := by
  unfold trendWindowOfDecomp? at h
  simp only [bind, Option.bind] at h
  by_cases hg : prev.stop < z.start
  · simp only [hg, guard, ↓reduceIte, pure] at h
    cases h1 : d.steps[prev.stop]? with
    | none => rw [h1] at h; cases h
    | some fb =>
      rw [h1] at h; dsimp only at h
      cases h2 : d.steps[z.start - 1]? with
      | none => rw [h2] at h; cases h
      | some lb =>
        rw [h2] at h; dsimp only at h
        cases h3 : span? fb.source.first lb.source.last with
        | none => rw [h3] at h; cases h
        | some b =>
          rw [h3] at h; dsimp only at h
          exact window?_eq_some_later h
  · simp [hg, guard] at h

private theorem trendWindow?_last_eq_now {r k h} {f : DivFrame r k h} {since : Nat} {side : Dir}
    {w : ForceWindow} (hw : trendWindow? f since side = some w) :
    0 < h.length ∧ w.later.last + 1 = h.length := by
  unfold trendWindow? at hw
  simp only [bind, Option.bind] at hw
  by_cases hg : trendSide side (sameScope f.stage since h.length) = true
  · simp only [hg, guard, ↓reduceIte, pure] at hw
    cases hrev : (sameScope f.stage since h.length).reverse with
    | nil => rw [hrev] at hw; cases hw
    | cons z rest =>
      rw [hrev] at hw
      cases rest with
      | nil => cases hw
      | cons prev rest2 =>
        dsimp only at hw
        cases hop : f.opened with
        | none => rw [hop] at hw; cases hw
        | some openAt =>
          rw [hop] at hw; dsimp only at hw
          cases hc : span? ((f.stage.steps[z.stop]?.map (·.source.first)).getD openAt) (h.length - 1) with
          | none => rw [hc] at hw; cases hw
          | some c =>
            rw [hc] at hw; dsimp only at hw
            cases htw : trendWindowOfDecomp? f.stage prev z c with
            | none => rw [htw] at hw; cases hw
            | some w' =>
              rw [htw] at hw; dsimp only at hw
              cases hlast : h.getLast? with
              | none => rw [hlast] at hw; cases hw
              | some now =>
                rw [hlast] at hw; dsimp only at hw
                by_cases hg2 : (progresses h w'.earlier side && progresses h c side && ahead side now (edge side z.core)) = true
                · simp only [hg2, ↓reduceIte, Option.some.injEq] at hw
                  subst hw
                  have hpos : 0 < h.length := by
                    cases h with
                    | nil => simp at hlast
                    | cons _ _ => simp
                  have hlat : w'.later = c := trendWindowOfDecomp?_later htw
                  have hclast : c.last = h.length - 1 := span?_eq_some_last hc
                  rw [hlat, hclast]
                  exact ⟨hpos, by omega⟩
                · simp [hg2] at hw
  · simp [hg, guard] at hw

private theorem consolWindows_last_eq_now {r k h} {f : DivFrame r k h} {since : Nat} {side : Dir}
    {w : ForceWindow} (hw : w ∈ consolWindows f since side) :
    0 < h.length ∧ w.later.last + 1 = h.length := by
  unfold consolWindows consolWindowPair at hw
  cases hs : sameScope f.stage since h.length with
  | nil => simp [hs, Id.run, pure] at hw
  | cons z rest =>
    cases rest with
    | cons _ _ => simp [hs, Id.run, pure] at hw
    | nil =>
      rw [hs] at hw; dsimp only at hw
      cases hop : f.opened with
      | none => simp [hop, Id.run, pure] at hw
      | some j =>
        rw [hop] at hw; dsimp only at hw
        cases hc : span? j (h.length - 1) with
        | none => simp [hc, Id.run, pure] at hw
        | some c =>
          rw [hc] at hw; dsimp only at hw
          cases hbd : bounds? h c with
          | none => simp [hbd, Id.run, pure] at hw
          | some pq =>
            rw [hbd] at hw; dsimp only at hw
            cases hout : h.getLast? with
            | none => simp [hout, Id.run, pure] at hw
            | some out =>
              rw [hout] at hw; dsimp only at hw
              have hpos : 0 < h.length := by
                cases h with
                | nil => simp at hout
                | cons _ _ => simp
              have hclast : c.last = h.length - 1 := span?_eq_some_last hc
              simp only [Id.run, pure] at hw
              split at hw
              · simp only [List.mem_append, Option.mem_toList] at hw
                rcases hw with he | hd
                · simp only [bind, Option.bind, guard, pure] at he
                  split at he
                  · cases he
                  · cases h1 : f.stage.steps[z.start - 1]? with
                    | none => rw [h1] at he; cases he
                    | some a =>
                      rw [h1] at he; dsimp only at he
                      cases h2 : z.cover.getLast? with
                      | none => rw [h2] at he; cases he
                      | some lz =>
                        rw [h2] at he; dsimp only at he
                        split at he
                        · cases he
                        · have hlat := window?_eq_some_later he
                          rw [hlat, hclast]; exact ⟨hpos, by omega⟩
                · simp only [bind, Option.bind, guard, pure] at hd
                  cases h1 : ((List.range f.stage.steps.length).filter fun i =>
                      decide (z.start ≤ i) && leaveAt f.stage z side i).getLast? with
                  | none => rw [h1] at hd; cases hd
                  | some i =>
                    rw [h1] at hd; dsimp only at hd
                    split at hd
                    · cases hd
                    · cases h2 : f.stage.steps[i]? with
                      | none => rw [h2] at hd; cases hd
                      | some a =>
                        rw [h2] at hd; dsimp only at hd
                        have hlat := window?_eq_some_later hd
                        rw [hlat, hclast]; exact ⟨hpos, by omega⟩
              · simp at hw

/-- 核心全称引理：只要 `DivSegment` 在历史 `h` 上为真，则 `h` 非空且跨度右端点精确等于当下 `h.length - 1`。 -/
theorem divSegment_last_eq_now (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (k since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (s : Span)
    (hseg : DivSegment rule analyse k since h side spec mode s = true) :
    0 < h.length ∧ s.last + 1 = h.length := by
  unfold DivSegment DivOnline TrendDiv ConsolDiv at hseg
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hseg
  obtain ⟨rfl, hdiv⟩ := hseg
  rcases hdiv with htrend | hconsol
  · cases hf : analyse k h with
    | none => simp [hf] at htrend
    | some f =>
      rw [hf] at htrend; simp only [Option.any_some] at htrend
      cases htw : trendWindow? f since side with
      | none => simp [htw] at htrend
      | some w =>
        rw [htw] at htrend; simp only [Option.any_some, passes, matchesWindow, Bool.and_eq_true, beq_iff_eq] at htrend
        have hlat : spec.window.later = w.later := htrend.1.1.1.2
        rw [hlat]
        exact trendWindow?_last_eq_now htw
  · cases hf : analyse k h with
    | none => simp [hf] at hconsol
    | some f =>
      rw [hf] at hconsol; simp only [Option.any_some, List.any_eq_true] at hconsol
      obtain ⟨w, hwin, hp⟩ := hconsol
      simp only [passes, matchesWindow, Bool.and_eq_true, beq_iff_eq] at hp
      have hlat : spec.window.later = w.later := hp.1.1.1.2
      rw [hlat]
      exact consolWindows_last_eq_now hwin

/-! ### 链右端点单调性与 N2 ↔ N3a ↔ N3b 全称等价定理 -/

private theorem chain_last_mono {chain : List (Nat × Span)}
    (hspan : (chain.zip chain.tail).all (fun ((_, u), (_, v)) => decide (v.last ≤ u.last)) = true) :
    ∀ {a b : Nat × Span} {rest : List (Nat × Span)},
      chain = a :: rest → b ∈ chain → b.2.last ≤ a.2.last := by
  induction chain with
  | nil => intro _ _ _ h; cases h
  | cons hd tl ih =>
    intro a b rest hcons hmem
    cases hcons
    rcases List.mem_cons.mp hmem with rfl | hbtl
    · exact le_refl _
    · cases tl with
      | nil => simp at hbtl
      | cons hd2 tl2 =>
        simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
          decide_eq_true_eq] at hspan
        have hrec := ih hspan.2 rfl hbtl
        exact le_trans hrec hspan.1

private theorem chain_last_ge_getLast {chain : List (Nat × Span)} {last : Nat × Span}
    (hspan : (chain.zip chain.tail).all (fun ((_, u), (_, v)) => decide (v.last ≤ u.last)) = true)
    (hlast : chain.getLast? = some last) :
    ∀ x ∈ chain, last.2.last ≤ x.2.last := by
  induction chain with
  | nil => simp at hlast
  | cons hd tl ih =>
    intro x hx
    cases tl with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      have := List.mem_singleton.mp hx; subst this; exact le_refl _
    | cons hd2 tl2 =>
      simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        decide_eq_true_eq] at hspan
      have hlast' : (hd2 :: tl2).getLast? = some last := by
        simpa [List.getLast?_cons_cons] using hlast
      rcases List.mem_cons.mp hx with rfl | hxtl
      · have h2 := ih hspan.2 hlast' hd2 List.mem_cons_self
        exact le_trans h2 hspan.1
      · exact ih hspan.2 hlast' x hxtl

private theorem chain_all_last_eq_of_head_and_pairwise {chain : List (Nat × Span)} {target : Nat}
    (hhead : chain.head?.any (fun (_, s) => s.last + 1 == target) = true)
    (hpair : (chain.zip chain.tail).all (fun ((_, u), (_, v)) => u.last == v.last) = true) :
    chain.all (fun (_, s) => s.last + 1 == target) = true := by
  induction chain with
  | nil => simp at hhead
  | cons hd tl ih =>
    simp only [List.head?_cons, Option.any_some, beq_iff_eq] at hhead
    cases tl with
    | nil => simp [hhead]
    | cons hd2 tl2 =>
      simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        beq_iff_eq] at hpair
      have hhead2 : (hd2 :: tl2).head?.any (fun (_, s) => s.last + 1 == target) = true := by
        simp [← hpair.1, hhead]
      have hrec := ih hhead2 hpair.2
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hrec ⊢
      exact ⟨hhead, hrec⟩

private theorem chain_pairwise_of_all_eq {chain : List (Nat × Span)} {target : Nat}
    (hall : chain.all (fun (_, s) => s.last + 1 == target) = true) :
    (chain.zip chain.tail).all (fun ((_, u), (_, v)) => u.last == v.last) = true := by
  induction chain with
  | nil => rfl
  | cons hd tl ih =>
    cases tl with
    | nil => rfl
    | cons hd2 tl2 =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
      simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq]
      exact ⟨by omega, ih (by simp [hall.2])⟩

private theorem chain_rightEnd_equiv_core {chain : List (Nat × Span)} {target : Nat}
    (hhead : chain.head?.any (fun (_, s) => s.last + 1 == target) = true)
    (hspan : (chain.zip chain.tail).all (fun ((_, u), (_, v)) => decide (v.last ≤ u.last)) = true) :
    rightEndCheck .lastAtNow (List.replicate target (0 : ℚ)) chain =
      rightEndCheck .allAtNow (List.replicate target (0 : ℚ)) chain ∧
    rightEndCheck .allAtNow (List.replicate target (0 : ℚ)) chain =
      rightEndCheck .pairwiseAligned (List.replicate target (0 : ℚ)) chain := by
  simp only [rightEndCheck, List.length_replicate]
  have h12 : chain.getLast?.any (fun (_, s) => s.last + 1 == target) =
      chain.all (fun (_, s) => s.last + 1 == target) := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hlast
      cases chain with
      | nil => simp at hhead
      | cons hd tl =>
        simp only [List.head?_cons, Option.any_some, beq_iff_eq] at hhead
        cases hgl : (hd :: tl).getLast? with
        | none => simp [hgl] at hlast
        | some last =>
          rw [hgl] at hlast
          simp only [Option.any_some, beq_iff_eq] at hlast
          apply List.all_eq_true.mpr
          intro x hx
          have hle1 : x.2.last ≤ hd.2.last := chain_last_mono hspan rfl hx
          have hle2 : last.2.last ≤ x.2.last := chain_last_ge_getLast hspan hgl x hx
          simp only [beq_iff_eq]
          omega
    · intro hall
      cases hne : chain with
      | nil => simp [hne] at hhead
      | cons hd tl =>
        rw [hne] at hall
        have hgl_ne : (hd :: tl).getLast?.isSome := by simp
        obtain ⟨last, hgl⟩ := Option.isSome_iff_exists.mp hgl_ne
        have hmem : last ∈ hd :: tl := List.mem_of_getLast? hgl
        rw [hgl]
        simp only [Option.any_some]
        exact List.all_eq_true.mp hall last hmem
  have h23 : chain.all (fun (_, s) => s.last + 1 == target) =
      (chain.zip chain.tail).all (fun ((_, u), (_, v)) => u.last == v.last) := by
    apply Bool.eq_iff_iff.mpr
    exact ⟨chain_pairwise_of_all_eq, chain_all_last_eq_of_head_and_pairwise hhead⟩
  exact ⟨h12, h23⟩

private theorem nested_extract_head_and_mono
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span))
    (hn : NestedDivChain rule analyse since h side spec mode chain = true) :
    chain.head?.any (fun (_, s) => s.last + 1 == h.length) = true ∧
    (chain.zip chain.tail).all (fun ((_, u), (_, v)) => decide (v.last ≤ u.last)) = true := by
  unfold NestedDivChain checkedChain at hn
  simp only [Bool.and_eq_true] at hn
  obtain ⟨⟨hhead, _⟩, hzip⟩ := hn
  constructor
  · cases chain with
    | nil => simp at hhead
    | cons p tl =>
      simp only [List.head?_cons, Option.any_some] at hhead ⊢
      have ⟨_, hlast⟩ := divSegment_last_eq_now rule analyse p.1 since h side spec mode p.2 hhead
      simp [hlast]
  · apply List.all_eq_true.mpr
    intro pair hpair
    have hp := List.all_eq_true.mp hzip pair hpair
    rcases pair with ⟨⟨k, u⟩, ⟨j, v⟩⟩
    simp only [decide_eq_true_eq] at hp ⊢
    exact hp.2.2

/-- 核心定理（普通区间套上的三等价）：在 `NestedDivChain` 之上，
N2（末项等于当下）、N3a（逐层等于当下）与 N3b（相邻右端点对齐）两两逐点全称相等！ -/
theorem nested_n2_n3a_n3b_equiv (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span)) :
    nestedDivChainWith .lastAtNow rule analyse since h side spec mode chain =
      nestedDivChainWith .allAtNow rule analyse since h side spec mode chain ∧
    nestedDivChainWith .allAtNow rule analyse since h side spec mode chain =
      nestedDivChainWith .pairwiseAligned rule analyse since h side spec mode chain := by
  unfold nestedDivChainWith
  cases hn : NestedDivChain rule analyse since h side spec mode chain with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    obtain ⟨hhead, hmono⟩ := nested_extract_head_and_mono rule analyse since h side spec mode chain hn
    have heq := chain_rightEnd_equiv_core hhead hmono
    simpa [rightEndCheck] using heq

/-- 核心定理（严格区间套上的三等价）：在 `StrictNestedDivChain` 之上，
N2、N3a 与 N3b 同样两两逐点全称相等！ -/
theorem strict_nested_n2_n3a_n3b_equiv (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span)) :
    strictNestedDivChainWith .lastAtNow rule analyse since h side spec mode chain =
      strictNestedDivChainWith .allAtNow rule analyse since h side spec mode chain ∧
    strictNestedDivChainWith .allAtNow rule analyse since h side spec mode chain =
      strictNestedDivChainWith .pairwiseAligned rule analyse since h side spec mode chain := by
  unfold strictNestedDivChainWith
  cases hs : StrictNestedDivChain rule analyse since h side spec mode chain with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    have hn : NestedDivChain rule analyse since h side spec mode chain = true := by
      unfold StrictNestedDivChain at hs
      unfold NestedDivChain
      simp only [Bool.and_eq_true] at hs ⊢
      refine ⟨hs.1, List.all_eq_true.mpr fun pair hp => ?_⟩
      have hpair := List.all_eq_true.mp hs.2 pair hp
      rcases pair with ⟨⟨k, u⟩, ⟨j, v⟩⟩
      simp only [decide_eq_true_eq] at hpair ⊢
      exact ⟨by omega, hpair.2.1⟩
    obtain ⟨hhead, hmono⟩ := nested_extract_head_and_mono rule analyse since h side spec mode chain hn
    have heq := chain_rightEnd_equiv_core hhead hmono
    simpa [rightEndCheck] using heq

/-! ### 蕴含、一致域与定位/删项/收缩结构性质 -/

/-- N2/N3 无条件蕴含 N1。 -/
theorem pinned_implies_unconstrained (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span)) :
    PinnedNestedDivChain rule analyse since h side spec mode chain = true →
    NestedDivChain rule analyse since h side spec mode chain = true := by
  intro hp
  unfold PinnedNestedDivChain nestedDivChainWith at hp
  exact (Bool.and_eq_true _ _ |>.mp hp).1

/-- 一致域定理：单层链 `[(k, s)]` 上，N1 与 N2/N3 完全一致。 -/
theorem n1_eq_pinned_of_singleton (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (k : Nat) (s : Span) :
    NestedDivChain rule analyse since h side spec mode [(k, s)] =
    PinnedNestedDivChain rule analyse since h side spec mode [(k, s)] := by
  unfold PinnedNestedDivChain nestedDivChainWith rightEndCheck
  cases hn : NestedDivChain rule analyse since h side spec mode [(k, s)] with
  | false => simp
  | true =>
    obtain ⟨hhead, _⟩ := nested_extract_head_and_mono rule analyse since h side spec mode [(k, s)] hn
    simp only [List.head?_cons, Option.any_some] at hhead
    simp [hhead]

/-- 定位性质定理：在 `PinnedNestedDivChain` 成立时，当下时刻 `h.length - 1` 落在链中每一层跨度内，
且每一层的右端点恰好为当下 `h.length - 1`。 -/
theorem pinned_contains_now (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span))
    (hp : PinnedNestedDivChain rule analyse since h side spec mode chain = true) :
    0 < h.length ∧ ∀ x ∈ chain, x.2.first ≤ h.length - 1 ∧ x.2.last = h.length - 1 := by
  unfold PinnedNestedDivChain nestedDivChainWith rightEndCheck at hp
  simp only [Bool.and_eq_true] at hp
  obtain ⟨hn, hall⟩ := hp
  obtain ⟨hhead, _⟩ := nested_extract_head_and_mono rule analyse since h side spec mode chain hn
  have hpos : 0 < h.length := by
    cases chain with
    | nil => simp at hhead
    | cons p _ =>
      simp only [List.head?_cons, Option.any_some, beq_iff_eq] at hhead
      omega
  refine ⟨hpos, fun x hx => ?_⟩
  have hxlast := List.all_eq_true.mp hall x hx
  simp only [beq_iff_eq] at hxlast
  have hord := x.2.ordered
  exact ⟨by omega, by omega⟩

/-- 严格当下区间套的几何刻画：在 `StrictPinnedNestedDivChain` 成立时，
相邻两层不仅满足 `k = j + 1`，而且因右端点同为当下，真包含等价于左端点严格右移 `u.first < v.first`。 -/
theorem strictPinned_left_strictly_increases (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span))
    (hsp : StrictPinnedNestedDivChain rule analyse since h side spec mode chain = true) :
    ∀ pair ∈ chain.zip chain.tail, pair.1.2.first < pair.2.2.first ∧ pair.1.2.last = pair.2.2.last := by
  unfold StrictPinnedNestedDivChain strictNestedDivChainWith rightEndCheck at hsp
  simp only [Bool.and_eq_true] at hsp
  obtain ⟨hs, hall⟩ := hsp
  have hpair_eq := chain_pairwise_of_all_eq hall
  unfold StrictNestedDivChain at hs
  simp only [Bool.and_eq_true] at hs
  intro pair hmem
  have h1 := List.all_eq_true.mp hs.2 pair hmem
  have h2 := List.all_eq_true.mp hpair_eq pair hmem
  rcases pair with ⟨⟨k, u⟩, ⟨j, v⟩⟩
  simp only [decide_eq_true_eq, beq_iff_eq] at h1 h2
  have hne : u ≠ v := h1.2.2
  have hfirst_le : u.first ≤ v.first := h1.2.1.1
  have hfirst_ne : u.first ≠ v.first := by
    intro heq
    apply hne
    cases u; cases v
    simp only [Span.mk.injEq] at heq h2 ⊢
    exact ⟨heq, h2⟩
  exact ⟨lt_of_le_of_ne hfirst_le hfirst_ne, h2⟩

/-- 删项封闭性：若保留链的首项 `hd`，对任意子列 `sub`（满足相邻层深递减与 `SpanWithin`，
例如删去任意非首项后的链），`PinnedNestedDivChain` 依然保持真值！ -/
theorem pinned_subchain_of_all_mem (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (hd : Nat × Span) (tl sub : List (Nat × Span))
    (hp : PinnedNestedDivChain rule analyse since h side spec mode (hd :: tl) = true)
    (hsub : ∀ x ∈ sub, x ∈ tl)
    (hstep : ((hd :: sub).zip sub).all (fun ((k, u), (j, v)) => decide (j < k ∧ SpanWithin v u)) = true) :
    PinnedNestedDivChain rule analyse since h side spec mode (hd :: sub) = true := by
  unfold PinnedNestedDivChain nestedDivChainWith rightEndCheck NestedDivChain checkedChain at hp ⊢
  simp only [Bool.and_eq_true, List.head?_cons, Option.any_some, List.tail_cons] at hp ⊢
  obtain ⟨⟨⟨hhead, htail_obs⟩, _⟩, hall_now⟩ := hp
  refine ⟨⟨⟨hhead, ?_⟩, hstep⟩, ?_⟩
  · apply List.all_eq_true.mpr
    intro x hx
    exact List.all_eq_true.mp htail_obs x (hsub x hx)
  · simp only [List.all_cons, Bool.and_eq_true] at hall_now ⊢
    refine ⟨hall_now.1, List.all_eq_true.mpr fun x hx => ?_⟩
    exact List.all_eq_true.mp hall_now.2 x (hsub x hx)

/-! ### 分歧见证（N1 vs N2/N3）与第 61 课正文判例数字化求值 -/

def ruleN : BlockRule.{0} where
  rank := fun _ _ _ _ _ => none
  confirmed := fun _ _ _ _ _ => false

def mkSeg3 (d : Dir) (lo hi en ex : ℚ) (f l : Nat)
    (hle : lo ≤ hi) (hfl : f ≤ l) (hen : lo ≤ en ∧ en ≤ hi) (hex : lo ≤ ex ∧ ex ≤ hi) : Seg ℚ :=
  Seg.ofBounds d ⟨lo, hi, hle⟩ ⟨f, l, hfl⟩ en ex hen hex

-- 构造 7 点行情，支持两层区间套对比：
-- 顶层（层 1）背驰段为 [4, 6]（右端点 = 当下 6）
-- 底层（层 0）有两个可观测跨度：
--   (a) 已完成段 [4, 5]（右端点 5 < 6 早于当下） -> N1=true，N2/N3=false
--   (b) 当下待定段 [5, 6]（右端点 6 = 当下，左端点 5 > 4） -> N1/N2/N3 全部在普通与严格两档均为 true（模拟第 61 课 [061:32]）
def hNest : List ℚ := [0, 10, 6, 9, 7, 10, 11]

def nS0 : Seg ℚ := mkSeg3 .up   0  10 0  10 0 1 (by decide) (by decide) (by decide) (by decide)
def nS1 : Seg ℚ := mkSeg3 .down 6  10 10 6  1 2 (by decide) (by decide) (by decide) (by decide)
def nS2 : Seg ℚ := mkSeg3 .up   6  9  6  9  2 3 (by decide) (by decide) (by decide) (by decide)
def nS3 : Seg ℚ := mkSeg3 .down 7  9  9  7  3 4 (by decide) (by decide) (by decide) (by decide)
def nS4 : Seg ℚ := mkSeg3 .up   7  10 7  10 4 5 (by decide) (by decide) (by decide) (by decide)

def nZ1 : Center ℚ := ⟨1, nS1, nS2, nS3, [], by decide, by simp⟩

def nDecomp1 : Decomposition ℚ where
  depth := 1
  rule := ruleN
  steps := [nS0, nS1, nS2, nS3]
  marks := [0]
  closingDir? := fun i => [nS0, nS1, nS2, nS3][i]?.map Seg.dir
  closingAtBase := fun h => by cases h
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg [nS0, nS1, nS2, nS3][i.val]
    legal := by simp
    completed := []
    aligned := rfl
    centers := [nZ1]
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

def nFrame1 : DivFrame ruleN 1 hNest where
  stage := nDecomp1
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 4 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 4
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl rfl⟩

def nDecomp0 : Decomposition ℚ where
  depth := 0
  rule := ruleN
  steps := [nS0, nS1, nS2, nS3, nS4]
  marks := [0]
  closingDir? := fun i => [nS0, nS1, nS2, nS3, nS4][i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  ledger := {
    validMarks := by decide
    price := fun i => DirectedEndpoints.fromSeg [nS0, nS1, nS2, nS3, nS4][i.val]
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

def nFrame0 : DivFrame ruleN 0 hNest where
  stage := nDecomp0
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 5 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 5
  boundary := by
    intro j hj
    obtain rfl := Option.some.inj hj
    exact ⟨by decide, Or.inl rfl⟩

def analyseNest : DivAnalysis ruleN := fun k h =>
  if hk1 : k = 1 ∧ h = hNest then some (hk1.1 ▸ hk1.2 ▸ nFrame1)
  else if hk0 : k = 0 ∧ h = hNest then some (hk0.1 ▸ hk0.2 ▸ nFrame0)
  else none

def specNest : ForceSpec :=
  ⟨⟨⟨0, 1, by decide⟩, ⟨4, 6, by decide⟩, none, by decide⟩,
   ⟨fun _ x => x⟩, .endpointDiff, .interiorOnly⟩

def chainEarlyEnd : List (Nat × Span) := [(1, ⟨4, 6, by decide⟩), (0, ⟨4, 5, by decide⟩)]
def chainPinnedNow : List (Nat × Span) := [(1, ⟨4, 6, by decide⟩), (0, ⟨5, 6, by decide⟩)]

/-- 分歧见证：早于当下结束的下层跨度 `[(1, [4,6]), (0, [4,5])]`（当下为 6），
N1 判真（普通与严格均真），但下层跨度 `[4,5]` 不含当下点 6；N2/N3a/N3b 全部判假。 -/
theorem wit_n1_true_n23_false_early_end :
    nestedDivChainWith .unconstrained   ruleN analyseNest 0 hNest .up specNest .strict chainEarlyEnd = true  ∧
    nestedDivChainWith .lastAtNow       ruleN analyseNest 0 hNest .up specNest .strict chainEarlyEnd = false ∧
    nestedDivChainWith .allAtNow        ruleN analyseNest 0 hNest .up specNest .strict chainEarlyEnd = false ∧
    nestedDivChainWith .pairwiseAligned ruleN analyseNest 0 hNest .up specNest .strict chainEarlyEnd = false ∧
    strictNestedDivChainWith .unconstrained   ruleN analyseNest 0 hNest .up specNest .strict chainEarlyEnd = true  ∧
    strictNestedDivChainWith .allAtNow        ruleN analyseNest 0 hNest .up specNest .strict chainEarlyEnd = false := by
  decide +kernel

/-- 正文判例数字化（对应 [027:44]、[061:32]-[061:34] 当下逐级收缩至同一转折点）：
链 `[(1, [4,6]), (0, [5,6])]` 右端点齐平于当下 6、左端点严格右移 `4 < 5`，
四规格在普通与严格两档全部为真，且当下点 6 落在每一层跨度内。 -/
theorem case_061_32_pinned_chain_all_true :
    nestedDivChainWith .unconstrained   ruleN analyseNest 0 hNest .up specNest .strict chainPinnedNow = true ∧
    nestedDivChainWith .lastAtNow       ruleN analyseNest 0 hNest .up specNest .strict chainPinnedNow = true ∧
    nestedDivChainWith .allAtNow        ruleN analyseNest 0 hNest .up specNest .strict chainPinnedNow = true ∧
    nestedDivChainWith .pairwiseAligned ruleN analyseNest 0 hNest .up specNest .strict chainPinnedNow = true ∧
    strictNestedDivChainWith .unconstrained   ruleN analyseNest 0 hNest .up specNest .strict chainPinnedNow = true ∧
    strictNestedDivChainWith .allAtNow        ruleN analyseNest 0 hNest .up specNest .strict chainPinnedNow = true := by
  decide +kernel

#print axioms nestedDivChainWith_unconstrained_eq
#print axioms strictNestedDivChainWith_unconstrained_eq
#print axioms divSegment_last_eq_now
#print axioms nested_n2_n3a_n3b_equiv
#print axioms strict_nested_n2_n3a_n3b_equiv
#print axioms pinned_implies_unconstrained
#print axioms n1_eq_pinned_of_singleton
#print axioms pinned_contains_now
#print axioms strictPinned_left_strictly_increases
#print axioms pinned_subchain_of_all_mem
#print axioms wit_n1_true_n23_false_early_end
#print axioms case_061_32_pinned_chain_all_true

end Research2556.Part3
