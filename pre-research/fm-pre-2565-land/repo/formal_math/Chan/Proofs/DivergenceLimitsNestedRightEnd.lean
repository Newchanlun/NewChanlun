module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Proofs.RealEndpoints

/-!
# #2556 第 3 处：区间套右端点候选读法与三等价定理

本模块承载票 #2556 第 3 处（区间套下层右端点）的带参数候选定义与一般性定理。

## 候选定义的放置说明

按 `formal_math/verification/runner/run.py` 的导入道规则，`Chan.Proofs.*` 不得导入 `ChanTest.*`。
因此，被一般性定理陈述直接引用的右端点策略与钉在当下候选谓词
（`Chan.Proofs.DivergenceLimitsNestedRightEnd.RightEndPolicy`、
`Chan.Proofs.DivergenceLimitsNestedRightEnd.rightEndCheck`、
`Chan.Proofs.DivergenceLimitsNestedRightEnd.nestedDivChainWith`、
`Chan.Proofs.DivergenceLimitsNestedRightEnd.strictNestedDivChainWith`、
`Chan.Proofs.DivergenceLimitsNestedRightEnd.PinnedNestedDivChain`、
`Chan.Proofs.DivergenceLimitsNestedRightEnd.StrictPinnedNestedDivChain`）
放置在本证明命名空间内，不放进 `Chan/Defs/`，不属于主干受锁声明。

## 教义口径（以 #2556 结论为准）

1. 主干现行 `Chan.Defs.Dynamics.NestedDivChain` 与 `Chan.Defs.Dynamics.StrictNestedDivChain` 不改；
   是否将钉在当下的派生谓词新增至 `Chan/Defs/` 留给 #2296 冻结时定。
2. 顶层 `Chan.Defs.Dynamics.DivSegment` 成立时，`h` 非空且其右端点等于当下 `h.length - 1`。
3. 在主干链谓词成立的前提下，「末项右端等于当下」（N2）、「各项右端都等于当下」（N3a）、
   「相邻右端对齐」（N3b）三种写法逐点等价（空链上主干链谓词为假，合取后三者均为假）。
4. 钉在当下蕴含现行，反向不成立（见证见 `ChanTest.Fm2556NestedAndLimitsWitnesses`）；
   单层链上两者一致。
-/

@[expose] public section

namespace Chan.Proofs.DivergenceLimitsNestedRightEnd

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry

/-- #2556 研究的区间套右端点策略候选读法枚举，未落地为主干定义。
主干现行的是 `Chan.Defs.Dynamics.NestedDivChain` 与 `Chan.Defs.Dynamics.StrictNestedDivChain`
（对应 `.unconstrained`，相等定理见
`Chan.Proofs.DivergenceLimitsNestedRightEnd.nestedDivChainWith_unconstrained_eq` 与
`Chan.Proofs.DivergenceLimitsNestedRightEnd.strictNestedDivChainWith_unconstrained_eq`）。 -/
inductive RightEndPolicy where
  /-- N1：不附加下层右端点要求（对应主干现行）。 -/
  | unconstrained
  /-- N2：要求末项右端点等于当下 `h.length - 1`。 -/
  | lastAtNow
  /-- N3a：要求每一项右端点均等于当下 `h.length - 1`。 -/
  | allAtNow
  /-- N3b：要求相邻两项右端点对齐（`u.last = v.last`）。 -/
  | pairwiseAligned
  deriving DecidableEq

/-- #2556 研究的区间套右端点附加检验函数，未落地为主干定义。
主干现行 `Chan.Defs.Dynamics.NestedDivChain` 与 `Chan.Defs.Dynamics.StrictNestedDivChain`
不附加右端点检验（对应 `.unconstrained` 返回 `true`，相等见
`Chan.Proofs.DivergenceLimitsNestedRightEnd.nestedDivChainWith_unconstrained_eq`）。 -/
def rightEndCheck (policy : RightEndPolicy) (h : List ℚ) (chain : List (Nat × Span)) : Bool :=
  match policy with
  | .unconstrained => true
  | .lastAtNow => chain.getLast?.any (fun (_, s) => s.last + 1 == h.length)
  | .allAtNow => chain.all (fun (_, s) => s.last + 1 == h.length)
  | .pairwiseAligned => (chain.zip chain.tail).all (fun ((_, u), (_, v)) => u.last == v.last)

/-- #2556 研究的参数化普通区间套候选谓词，未落地为主干定义。
主干现行的是 `Chan.Defs.Dynamics.NestedDivChain`；其与 `.unconstrained` 分支相等，
见 `Chan.Proofs.DivergenceLimitsNestedRightEnd.nestedDivChainWith_unconstrained_eq`。 -/
def nestedDivChainWith (policy : RightEndPolicy)
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span)) : Bool :=
  NestedDivChain rule analyse since h side spec mode chain && rightEndCheck policy h chain

/-- #2556 研究的参数化严格区间套候选谓词，未落地为主干定义。
主干现行的是 `Chan.Defs.Dynamics.StrictNestedDivChain`；其与 `.unconstrained` 分支相等，
见 `Chan.Proofs.DivergenceLimitsNestedRightEnd.strictNestedDivChainWith_unconstrained_eq`。 -/
def strictNestedDivChainWith (policy : RightEndPolicy)
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span)) : Bool :=
  StrictNestedDivChain rule analyse since h side spec mode chain && rightEndCheck policy h chain

/-- #2556 研究提出的钉在当下版普通区间套候选派生谓词，未落地为主干定义。
主干现行的是不约束下层右端点的 `Chan.Defs.Dynamics.NestedDivChain`（对应 `.unconstrained`，
见 `Chan.Proofs.DivergenceLimitsNestedRightEnd.nestedDivChainWith_unconstrained_eq`）。 -/
def PinnedNestedDivChain (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span)) : Bool :=
  nestedDivChainWith .allAtNow rule analyse since h side spec mode chain

/-- #2556 研究提出的钉在当下版严格区间套候选派生谓词，未落地为主干定义。
主干现行的是不约束下层右端点的 `Chan.Defs.Dynamics.StrictNestedDivChain`（对应 `.unconstrained`，
见 `Chan.Proofs.DivergenceLimitsNestedRightEnd.strictNestedDivChainWith_unconstrained_eq`）。 -/
def StrictPinnedNestedDivChain (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span)) : Bool :=
  strictNestedDivChainWith .allAtNow rule analyse since h side spec mode chain

/-- N1（`.unconstrained`）与主干现行 `Chan.Defs.Dynamics.NestedDivChain` 相等。 -/
theorem nestedDivChainWith_unconstrained_eq
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span)) :
    nestedDivChainWith .unconstrained rule analyse since h side spec mode chain =
    NestedDivChain rule analyse since h side spec mode chain := by
  simp [nestedDivChainWith, rightEndCheck]

/-- N1（`.unconstrained`）与主干现行 `Chan.Defs.Dynamics.StrictNestedDivChain` 相等。 -/
theorem strictNestedDivChainWith_unconstrained_eq
    (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span)) :
    strictNestedDivChainWith .unconstrained rule analyse since h side spec mode chain =
    StrictNestedDivChain rule analyse since h side spec mode chain := by
  simp [strictNestedDivChainWith, rightEndCheck]

/-! ### 顶层 `DivSegment` 右端点引理 -/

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

/-- 当 `Chan.Defs.Dynamics.DivSegment` 在历史 `h` 上为真时，`h` 非空且跨度右端点满足 `s.last + 1 = h.length`。 -/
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

/-! ### 链右端点单调性与 N2、N3a、N3b 逐点等价定理 -/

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

/-- 普通区间套上的三等价定理：与主干 `Chan.Defs.Dynamics.NestedDivChain` 合取后，
N2（`.lastAtNow`）、N3a（`.allAtNow`）与 N3b（`.pairwiseAligned`）对任意 `chain` 逐点相等。 -/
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

/-- 严格区间套上的三等价定理：与主干 `Chan.Defs.Dynamics.StrictNestedDivChain` 合取后，
N2（`.lastAtNow`）、N3a（`.allAtNow`）与 N3b（`.pairwiseAligned`）对任意 `chain` 逐点相等。 -/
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

/-! ### 蕴含、单层一致域与定位相关性质 -/

/-- 钉在当下版 `Chan.Proofs.DivergenceLimitsNestedRightEnd.PinnedNestedDivChain` 无条件蕴含主干现行
`Chan.Defs.Dynamics.NestedDivChain`。 -/
theorem pinned_implies_unconstrained (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) (chain : List (Nat × Span)) :
    PinnedNestedDivChain rule analyse since h side spec mode chain = true →
    NestedDivChain rule analyse since h side spec mode chain = true := by
  intro hp
  unfold PinnedNestedDivChain nestedDivChainWith at hp
  exact (Bool.and_eq_true _ _ |>.mp hp).1

/-- 单层一致域：在单元素链 `[(k, s)]` 上，现行 `Chan.Defs.Dynamics.NestedDivChain` 与
`Chan.Proofs.DivergenceLimitsNestedRightEnd.PinnedNestedDivChain` 相等。 -/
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

/-- 当 `Chan.Proofs.DivergenceLimitsNestedRightEnd.PinnedNestedDivChain` 成立时，`h` 非空，
且链中每一项的跨度均包含当下 `h.length - 1` 并以其为右端点。 -/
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

/-- 必要坐标性质：当 `Chan.Proofs.DivergenceLimitsNestedRightEnd.StrictPinnedNestedDivChain` 成立时，
相邻两项满足左端严格递增且右端齐平。该坐标性质是必要结论，单凭坐标性质本身不构成合格链的充分条件。 -/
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

/-- 保留首项的子链封闭性：对于普通钉在当下链 `hd :: tl`，若 `sub` 的成员均来自 `tl`
且 `hd :: sub` 满足相邻层深递减与 `Chan.Defs.Dynamics.SpanWithin`，则 `hd :: sub` 仍满足
`Chan.Proofs.DivergenceLimitsNestedRightEnd.PinnedNestedDivChain`（未推广至严格档任意删中间一级）。 -/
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

end Chan.Proofs.DivergenceLimitsNestedRightEnd
