module
public import Causal
namespace ExactReview
open Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Signal.Collide Chan.Proofs.RhythmTimelineBasics Chan.Proofs.RhythmBasics
variable {P : Type _} [LinearOrder P]
public section

/-! ## 换观察起点 -/

/-- 换起点有值当且仅当切点不超过段表长度。 -/
theorem reorigin?_isSome_iff (d : Decomposition P) (o : Nat) :
    (d.reorigin? o).isSome = true ↔ o ≤ d.steps.length := by
  exact Seal.ri d o

/-- 换起点之后观察起点就是所给切点，段表、深度、规则、切点表、收笔方向读取与中枢表不变。 -/
theorem reorigin?_fields (d : Decomposition P) (o : Nat) {e : Decomposition P}
    (h : d.reorigin? o = some e) :
    e.origin = o ∧ e.steps = d.steps ∧ e.depth = d.depth ∧ e.rule = d.rule ∧
      e.marks = d.marks ∧ e.closingDir? = d.closingDir? ∧
      e.ledger.centers = d.ledger.centers := by
  exact Seal.fields d o h

/-- 先换到 `o` 再换到 `k`，与直接换到 `k` 相同。 -/
theorem reorigin?_reorigin? (d : Decomposition P) (o k : Nat) {e : Decomposition P}
    (h : d.reorigin? o = some e) : e.reorigin? k = d.reorigin? k := by
  exact Seal.absorb d o k h

/-- 换到分解自己的观察起点，得到分解本身。 -/
theorem reorigin?_origin (d : Decomposition P) : d.reorigin? d.origin = some d := by
  exact Seal.selfRestore d

/-! ## 第一类买卖点的读取 -/

/-- 第一类买卖点的读取不依赖分解上预设的观察起点。 -/
theorem firstPointAt_reorigin (d : Decomposition P) (judge : StrengthJudge P) (o : Nat)
    {e : Decomposition P} (h : d.reorigin? o = some e) (side : Dir) (k : Nat) :
    firstPointAt e judge side k = firstPointAt d judge side k := by
  exact Seal.firstReset d judge o h side k

/-- 在分解自己的观察起点上，`firstPointAt` 与主干 `firstPoint` 相同。 -/
theorem firstPointAt_origin (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) :
    firstPointAt d judge side d.origin = firstPoint d judge side d.origin := by
  exact Seal.atOrigin d judge side

/-- 同一个切点不会同时是第一类买点和第一类卖点。 -/
theorem firstPointAt_sides_exclusive (d : Decomposition P) (judge : StrengthJudge P) (k : Nat) :
    ¬ (firstPointAt d judge .up k = true ∧ firstPointAt d judge .down k = true) := by
  exact Seal.exclusive d judge k

/-- 是第一类买卖点的切点不超过段表长度。 -/
theorem firstPointAt_le_length (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (k : Nat)
    (h : firstPointAt d judge side k = true) : k ≤ d.steps.length := by
  exact Seal.bounded d judge side k h

/-! ## 决定阶段的起点 -/

/-- 两种策略选出的起点都不晚于观察切点，观察切点不越界，且选出的起点是某一侧的第一类买卖点。 -/
theorem rhythmAnchor?_spec (policy : RhythmPolicy) (d : Decomposition P) (judge : StrengthJudge P)
    (cut o : Nat) (h : rhythmAnchor? policy d judge cut = some o) :
    o ≤ cut ∧ cut ≤ d.steps.length ∧
      (firstPointAt d judge .up o = true ∨ firstPointAt d judge .down o = true) := by
  exact R.spec d judge policy h

/-- 最近点策略给出 `o` 当且仅当：观察切点不越界，`o` 不晚于观察切点，`o` 是某一侧的第一类买卖点，
且 `o` 之后到观察切点为止没有别的第一类买卖点。 -/
theorem rhythmAnchor?_latestPoint_eq_some_iff (d : Decomposition P) (judge : StrengthJudge P)
    (cut o : Nat) :
    rhythmAnchor? .latestPoint d judge cut = some o ↔
      cut ≤ d.steps.length ∧ o ≤ cut ∧
      (firstPointAt d judge .up o = true ∨ firstPointAt d judge .down o = true) ∧
      ∀ k, o < k → k ≤ cut →
        firstPointAt d judge .up k = false ∧ firstPointAt d judge .down k = false := by
  exact Seal.anchor d judge cut o

/-- 最近活动策略给出 `o` 当且仅当观察切点不越界、`o` 不晚于观察切点，并且下列两种情形之一成立：
`o` 开启的构造在观察切点仍在进行，且 `o` 之后到观察切点为止没有别的切点开启的构造仍在进行；
或者不晚于观察切点没有任何切点开启的构造仍在进行，而最近点策略给出 `o`。 -/
theorem rhythmAnchor?_latestActive_eq_some_iff (d : Decomposition P) (judge : StrengthJudge P)
    (cut o : Nat) :
    rhythmAnchor? .latestActive d judge cut = some o ↔
      cut ≤ d.steps.length ∧ o ≤ cut ∧
      ((originActive d judge o cut = true ∧
          ∀ k, o < k → k ≤ cut → originActive d judge k cut = false) ∨
        ((∀ k, k ≤ cut → originActive d judge k cut = false) ∧
          rhythmAnchor? .latestPoint d judge cut = some o)) := by
  by_cases hc : cut ≤ d.steps.length
  · rw [R.formula _ _ _ hc]
    cases hl : R.live d judge cut with
    | none =>
      have h := (R.liveNone _ _ _).mp hl
      simp only [Option.none_or,hc,true_and]
      constructor
      · intro ha
        exact ⟨(R.spec _ _ _ ha).1,Or.inr ⟨h,ha⟩⟩
      · rintro ⟨ho,⟨hv,_⟩ | ⟨_,ha⟩⟩
        · have hh := h o ho; simp_all
        · exact ha
    | some k =>
      have hh := (Seal.findLast _ _ _).mp hl
      simp only [Option.some_or,Option.some.injEq,hc,true_and]
      constructor
      · rintro rfl; exact ⟨hh.1,Or.inl hh.2⟩
      · rintro ⟨ho,⟨hv,hn⟩ | ⟨hf,_⟩⟩
        · have h' := (Seal.findLast _ _ _).mpr ⟨ho,hv,hn⟩
          exact Option.some.inj (hl.symm.trans h')
        · have := hf k hh.1; simp_all
  · simp [rhythmAnchor?,show d.steps.length < cut by omega,hc]

/-- 开启的构造仍在进行的切点是第一类买卖点，且不晚于观察切点。 -/
theorem originActive_imp_firstPointAt (d : Decomposition P) (judge : StrengthJudge P) (o cut : Nat)
    (h : originActive d judge o cut = true) :
    o ≤ cut ∧ (firstPointAt d judge .up o = true ∨ firstPointAt d judge .down o = true) := by
  exact ⟨(R.liveInfo _ _ h).1,R.liveHit _ _ h⟩

/-- 两种策略下，选起点无值当且仅当：观察切点越界，或不晚于观察切点没有任何第一类买卖点。 -/
theorem rhythmAnchor?_eq_none_iff (policy : RhythmPolicy) (d : Decomposition P)
    (judge : StrengthJudge P) (cut : Nat) :
    rhythmAnchor? policy d judge cut = none ↔
      d.steps.length < cut ∨
      ∀ k, k ≤ cut →
        firstPointAt d judge .up k = false ∧ firstPointAt d judge .down k = false := by
  rw [R.noneAcross]; exact Seal.noAnchor d judge cut

/-- 两种策略下，在一个第一类买卖点上，决定阶段的起点就是它自己。 -/
theorem rhythmAnchor?_self (policy : RhythmPolicy) (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (k : Nat) (h : firstPointAt d judge side k = true) :
    rhythmAnchor? policy d judge k = some k := by
  exact R.self d judge policy side k h

/-- 最近点策略选出的起点随观察切点前进不后退。 -/
theorem rhythmAnchor?_latestPoint_mono (d : Decomposition P) (judge : StrengthJudge P)
    {c c' o o' : Nat} (hc : c ≤ c') (h : rhythmAnchor? .latestPoint d judge c = some o)
    (h' : rhythmAnchor? .latestPoint d judge c' = some o') : o ≤ o' := by
  exact Seal.monoAnchor d judge hc h h'

/-- 两种策略下，选出的起点不依赖分解上预设的观察起点。 -/
theorem rhythmAnchor?_reorigin (policy : RhythmPolicy) (d : Decomposition P)
    (judge : StrengthJudge P) (o : Nat) {e : Decomposition P} (h : d.reorigin? o = some e)
    (cut : Nat) : rhythmAnchor? policy e judge cut = rhythmAnchor? policy d judge cut := by
  unfold Decomposition.reorigin? at h
  split at h <;> cases h
  rfl

/-! ## 整段走势上的阶段 -/

/-- 两种策略下，整段读数不依赖分解上预设的观察起点。 -/
theorem rhythmTimeline?_reorigin (policy : RhythmPolicy) (d : Decomposition P)
    (judge : StrengthJudge P) (o : Nat) {e : Decomposition P} (h : d.reorigin? o = some e)
    (cut : Nat) : rhythmTimeline? policy e judge cut = rhythmTimeline? policy d judge cut := by
  unfold Decomposition.reorigin? at h
  split at h <;> cases h
  rfl

/-- 与固定起点读取器一致：策略选出 `o` 时，整段读数等于把观察起点换到 `o` 后主干 `rhythmAt?` 的读数。 -/
theorem rhythmTimeline?_eq_rhythmAt? (policy : RhythmPolicy) (d : Decomposition P)
    (judge : StrengthJudge P) (cut o : Nat) {e : Decomposition P}
    (ha : rhythmAnchor? policy d judge cut = some o) (he : d.reorigin? o = some e) :
    rhythmTimeline? policy d judge cut = rhythmAt? e judge cut := by
  exact R.fixed d judge policy ha he

/-- 两种策略下，整段读数有值当且仅当选出的起点有值。 -/
theorem rhythmTimeline?_isSome_iff (policy : RhythmPolicy) (d : Decomposition P)
    (judge : StrengthJudge P) (cut : Nat) :
    (rhythmTimeline? policy d judge cut).isSome = true ↔
      (rhythmAnchor? policy d judge cut).isSome = true := by
  rw [R.has]

/-- 覆盖：两种策略下，从任何一个第一类买卖点起到段表末尾，每个切点都有阶段。 -/
theorem rhythmTimeline?_isSome_of_le (policy : RhythmPolicy) (d : Decomposition P)
    (judge : StrengthJudge P) (side : Dir) {k cut : Nat}
    (hk : firstPointAt d judge side k = true) (hkc : k ≤ cut) (hc : cut ≤ d.steps.length) :
    (rhythmTimeline? policy d judge cut).isSome = true := by
  rw [R.has,Option.isSome_iff_ne_none]
  intro hn
  rcases (rhythmAnchor?_eq_none_iff _ _ _ _).mp hn with hn|hn
  · omega
  · have hh := hn k hkc; cases side <;> simp_all

/-- 两种策略下，在第一类买点上读底。 -/
theorem rhythmTimeline?_at_firstBuy (policy : RhythmPolicy) (d : Decomposition P)
    (judge : StrengthJudge P) (k : Nat) (h : firstPointAt d judge .up k = true) :
    rhythmTimeline? policy d judge k = some .bottom := by
  have sa := R.self d judge policy .up k h
  have sl := R.self d judge .latestPoint .up k h
  have same : rhythmTimeline? policy d judge k = rhythmTimeline? .latestPoint d judge k := by
    simp [rhythmTimeline?,sa,sl]
  exact same.trans (Seal.atHit d judge .up k h)

/-- 两种策略下，在第一类卖点上读顶。 -/
theorem rhythmTimeline?_at_firstSell (policy : RhythmPolicy) (d : Decomposition P)
    (judge : StrengthJudge P) (k : Nat) (h : firstPointAt d judge .down k = true) :
    rhythmTimeline? policy d judge k = some .top := by
  have sa := R.self d judge policy .down k h
  have sl := R.self d judge .latestPoint .down k h
  have same : rhythmTimeline? policy d judge k = rhythmTimeline? .latestPoint d judge k := by
    simp [rhythmTimeline?,sa,sl]
  exact same.trans (Seal.atHit d judge .down k h)

/-- 段表里只有一个第一类买卖点时，两种策略的整段读数都与把观察起点设在它上面的主干 `rhythmAt?` 逐点相同。 -/
theorem rhythmTimeline?_single (policy : RhythmPolicy) (d : Decomposition P)
    (judge : StrengthJudge P) (o : Nat) {e : Decomposition P} (he : d.reorigin? o = some e)
    (hit : firstPointAt d judge .up o = true ∨ firstPointAt d judge .down o = true)
    (uniq : ∀ k, firstPointAt d judge .up k = true ∨ firstPointAt d judge .down k = true → k = o)
    (cut : Nat) : rhythmTimeline? policy d judge cut = rhythmAt? e judge cut := by
  have hn : NoOverlap d judge cut := by
    intro a b s t hab _ ha hb
    have f (k) (t : Dir) (h : firstPointAt d judge t k = true) : k = o := by
      apply uniq; cases t <;> simp_all
    have := f a s ha; have := f b t hb; omega
  have hl := (Seal.ri d o).mp (by simp [he])
  have hh := he
  simp [Decomposition.reorigin?,hl] at hh
  subst e
  have hL := single d judge o hl (by simpa [event] using hit)
    (fun k hk => uniq k (by simpa [event] using hk)) cut
  cases policy
  · exact hL
  · exact (R.lineAgree _ _ _ hn).symm.trans hL

/-- 只依赖不晚于观察切点的第一类买卖点：同一份分解上两个力度判定，只要到观察切点为止两侧的第一类买卖点相同，
两种策略的整段读数就都相同。 -/
theorem rhythmTimeline?_congr_judge (policy : RhythmPolicy) (d : Decomposition P)
    (judge judge' : StrengthJudge P) (cut : Nat)
    (h : ∀ k, k ≤ cut → ∀ s, firstPointAt d judge s k = firstPointAt d judge' s k) :
    rhythmTimeline? policy d judge cut = rhythmTimeline? policy d judge' cut := by
  exact R.causal policy d d judge judge' rfl rfl rfl (fun _ => rfl) cut h

/-- 两种策略下，相邻两个切点选出同一个起点且都有阶段时，阶段的变化落在 `rhythmStep` 内：
底可以保持或转入中间，顶可以保持或转入中间，中间只能保持。 -/
theorem rhythmTimeline_step_of_anchor_eq (policy : RhythmPolicy) (d : Decomposition P)
    (judge : StrengthJudge P) {c o : Nat} (hc : c + 1 ≤ d.steps.length)
    (h0 : rhythmAnchor? policy d judge c = some o)
    (h1 : rhythmAnchor? policy d judge (c + 1) = some o)
    {a b : Rhythm} (ha : rhythmTimeline? policy d judge c = some a)
    (hb : rhythmTimeline? policy d judge (c + 1) = some b) : rhythmStep a b = true := by
  cases he : d.reorigin? o with
  | none => simp [rhythmTimeline?,h0,he] at ha
  | some e =>
    rw [R.fixed _ _ _ h0 he] at ha
    rw [R.fixed _ _ _ h1 he] at hb
    exact rhythm_step _ _ ha hb

/-- 最近点策略下，观察切点前进一格而没有遇到新的第一类买卖点、且前后都有阶段时，阶段的变化落在 `rhythmStep` 内。 -/
theorem rhythmTimeline_latestPoint_step (d : Decomposition P) (judge : StrengthJudge P) {c : Nat}
    (hc : c + 1 ≤ d.steps.length)
    (hnew : firstPointAt d judge .up (c + 1) = false ∧ firstPointAt d judge .down (c + 1) = false)
    {a b : Rhythm} (ha : rhythmTimeline? .latestPoint d judge c = some a)
    (hb : rhythmTimeline? .latestPoint d judge (c + 1) = some b) : rhythmStep a b = true := by
  exact Seal.step d judge hc hnew ha hb

/-! ## 与按构造过程的划分的关系 -/

/-- 两种策略下，读底时确有一次底部构造在进行。 -/
theorem bottom_imp_active (policy : RhythmPolicy) (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) (h : rhythmTimeline? policy d judge cut = some .bottom) :
    constructionActive d judge .up cut = true := by
  exact R.supported d judge policy .up cut h

/-- 两种策略下，读顶时确有一次顶部构造在进行。 -/
theorem top_imp_active (policy : RhythmPolicy) (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) (h : rhythmTimeline? policy d judge cut = some .top) :
    constructionActive d judge .down cut = true := by
  exact R.supported d judge policy .down cut h

/-- 最近活动策略读中间，当且仅当观察切点不越界、不晚于观察切点已有第一类买卖点、且两侧都没有构造在进行。 -/
theorem latestActive_eq_middle_iff (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmTimeline? .latestActive d judge cut = some .middle ↔
      (rhythmAnchor? .latestPoint d judge cut).isSome = true ∧
      constructionActive d judge .up cut = false ∧
      constructionActive d judge .down cut = false := by
  exact R.mid d judge cut

/-- 最近活动策略的读数在每个观察切点都忠实于按构造过程的划分。 -/
theorem faithful_latestActive (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    FaithfulAt d judge cut (rhythmTimeline? .latestActive d judge cut) := by
  exact R.faithful d judge cut

/-- 一致域之一：两侧不同时有构造在进行时，任何忠实于按构造过程的划分的读数都等于最近活动策略的读数。 -/
theorem faithful_unique_of_not_both_active (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat)
    (h : ¬ (constructionActive d judge .up cut = true ∧ constructionActive d judge .down cut = true))
    {r : Option Rhythm} (hr : FaithfulAt d judge cut r) :
    r = rhythmTimeline? .latestActive d judge cut := by
  exact R.unique d judge cut h hr

/-- 没有重叠的构造时，底部构造与顶部构造不同时在进行。 -/
theorem not_both_active_of_noOverlap (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : NoOverlap d judge cut) :
    ¬ (constructionActive d judge .up cut = true ∧ constructionActive d judge .down cut = true) := by
  exact Seal.notBoth d judge cut h

/-- 一致域之二：没有重叠的构造时，两种策略选出同一个起点。 -/
theorem rhythmAnchor?_policy_eq_of_noOverlap (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) (h : NoOverlap d judge cut) :
    rhythmAnchor? .latestPoint d judge cut = rhythmAnchor? .latestActive d judge cut := by
  exact R.agree d judge cut h

/-- 一致域之二：没有重叠的构造时，两种策略的整段读数相同。 -/
theorem rhythmTimeline?_policy_eq_of_noOverlap (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) (h : NoOverlap d judge cut) :
    rhythmTimeline? .latestPoint d judge cut = rhythmTimeline? .latestActive d judge cut := by
  exact R.lineAgree d judge cut h

/-- 没有重叠的构造时，最近点策略的读数也忠实于按构造过程的划分。 -/
theorem faithful_latestPoint_of_noOverlap (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) (h : NoOverlap d judge cut) :
    FaithfulAt d judge cut (rhythmTimeline? .latestPoint d judge cut) := by
  exact Seal.faithful d judge cut h

end

end ExactReview
