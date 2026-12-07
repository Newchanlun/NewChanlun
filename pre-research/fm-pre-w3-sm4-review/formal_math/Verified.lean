module
public import Repr
namespace Chan.Proofs.RhythmTimelineBasics
open Chan.Defs.Alt Chan.Defs.Signal Chan.Proofs.RhythmBasics Chan.Defs.Signal.Collide
universe u
variable {P : Type u} [LinearOrder P]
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

/-- 任一策略选出的起点都不晚于观察切点，观察切点不越界，且选出的起点是某一侧的第一类买卖点。 -/
theorem rhythmAnchor?_spec (policy : RhythmPolicy P) (d : Decomposition P) (judge : StrengthJudge P)
    (cut o : Nat) (h : rhythmAnchor? policy d judge cut = some o) :
    o ≤ cut ∧ cut ≤ d.steps.length ∧
      (firstPointAt d judge .up o = true ∨ firstPointAt d judge .down o = true) := by
  exact T.spec d judge policy h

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
  rw [T.defaultEq]; exact ExactReview.old3Anchor?_latestActive_eq_some_iff d judge cut o

/-- 开启的构造仍在进行的切点是第一类买卖点，且不晚于观察切点。 -/
theorem originActive_imp_firstPointAt (d : Decomposition P) (judge : StrengthJudge P) (o cut : Nat)
    (h : originActive d judge o cut = true) :
    o ≤ cut ∧ (firstPointAt d judge .up o = true ∨ firstPointAt d judge .down o = true) := by
  exact ⟨(R.liveInfo _ _ h).1,R.liveHit _ _ h⟩

/-- 活动策略下，有仍在进行的切点时，选出的起点仍在进行。 -/
theorem rhythmAnchor?_active_originActive (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut o k : Nat)
    (h : rhythmAnchor? (.active choose) d judge cut = some o)
    (hk : k ≤ cut) (hact : originActive d judge k cut = true) :
    originActive d judge o cut = true := by
  exact T.valid d judge choose h hk hact

/-- 活动策略下，观察切点不是第一类买卖点、且选择函数在归零的分解上给出的切点不晚于观察切点并仍在进行时，
选出的起点就是选择函数给出的切点。 -/
theorem rhythmAnchor?_active_of_choose (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut o : Nat) {e : Decomposition P}
    (hcut : cut ≤ d.steps.length)
    (hnew : firstPointAt d judge .up cut = false ∧ firstPointAt d judge .down cut = false)
    (he : d.reorigin? 0 = some e) (hc : choose e judge cut = some o)
    (ho : o ≤ cut) (hact : originActive d judge o cut = true) :
    rhythmAnchor? (.active choose) d judge cut = some o := by
  have eq : e = T.zero d := by simpa [Decomposition.reorigin?,T.zero,reset] using he.symm
  subst e
  exact T.pass d judge choose cut o (by simp [R.hit,hnew.1,hnew.2]) hc hact

/-- 任一策略下，选起点无值当且仅当：观察切点越界，或不晚于观察切点没有任何第一类买卖点。 -/
theorem rhythmAnchor?_eq_none_iff (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (cut : Nat) :
    rhythmAnchor? policy d judge cut = none ↔
      d.steps.length < cut ∨
      ∀ k, k ≤ cut →
        firstPointAt d judge .up k = false ∧ firstPointAt d judge .down k = false := by
  rw [T.noneAcross]; exact Seal.noAnchor d judge cut

/-- 任一策略下，在一个第一类买卖点上，决定阶段的起点就是它自己。 -/
theorem rhythmAnchor?_self (policy : RhythmPolicy P) (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (k : Nat) (h : firstPointAt d judge side k = true) :
    rhythmAnchor? policy d judge k = some k := by
  exact T.self d judge policy side k h

/-- 最近点策略选出的起点随观察切点前进不后退。 -/
theorem rhythmAnchor?_latestPoint_mono (d : Decomposition P) (judge : StrengthJudge P)
    {c c' o o' : Nat} (hc : c ≤ c') (h : rhythmAnchor? .latestPoint d judge c = some o)
    (h' : rhythmAnchor? .latestPoint d judge c' = some o') : o ≤ o' := by
  exact Seal.monoAnchor d judge hc h h'

/-- 任一策略下，选出的起点不依赖分解上预设的观察起点。 -/
theorem rhythmAnchor?_reorigin (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (o : Nat) {e : Decomposition P} (h : d.reorigin? o = some e)
    (cut : Nat) : rhythmAnchor? policy e judge cut = rhythmAnchor? policy d judge cut := by
  unfold Decomposition.reorigin? at h
  split at h <;> cases h
  rfl

/-! ## 整段走势上的阶段 -/

/-- 任一策略下，整段读数不依赖分解上预设的观察起点。 -/
theorem rhythmTimeline?_reorigin (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (o : Nat) {e : Decomposition P} (h : d.reorigin? o = some e)
    (cut : Nat) : rhythmTimeline? policy e judge cut = rhythmTimeline? policy d judge cut := by
  unfold Decomposition.reorigin? at h
  split at h <;> cases h
  rfl

/-- 与固定起点读取器一致：策略选出 `o` 时，整段读数等于把观察起点换到 `o` 后主干 `rhythmAt?` 的读数。 -/
theorem rhythmTimeline?_eq_rhythmAt? (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (cut o : Nat) {e : Decomposition P}
    (ha : rhythmAnchor? policy d judge cut = some o) (he : d.reorigin? o = some e) :
    rhythmTimeline? policy d judge cut = rhythmAt? e judge cut := by
  exact T.fixed d judge policy ha he

/-- 任一策略下，整段读数有值当且仅当选出的起点有值。 -/
theorem rhythmTimeline?_isSome_iff (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (cut : Nat) :
    (rhythmTimeline? policy d judge cut).isSome = true ↔
      (rhythmAnchor? policy d judge cut).isSome = true := by
  rw [T.has]

/-- 覆盖：任一策略下，从任何一个第一类买卖点起到段表末尾，每个切点都有阶段。 -/
theorem rhythmTimeline?_isSome_of_le (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (side : Dir) {k cut : Nat}
    (hk : firstPointAt d judge side k = true) (hkc : k ≤ cut) (hc : cut ≤ d.steps.length) :
    (rhythmTimeline? policy d judge cut).isSome = true := by
  rw [T.has,Option.isSome_iff_ne_none]
  intro hn
  rcases (rhythmAnchor?_eq_none_iff _ _ _ _).mp hn with hn|hn
  · omega
  · have hh := hn k hkc; cases side <;> simp_all

/-- 任一策略下，在第一类买点上读底。 -/
theorem rhythmTimeline?_at_firstBuy (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (k : Nat) (h : firstPointAt d judge .up k = true) :
    rhythmTimeline? policy d judge k = some .bottom := by
  have sa := T.self d judge policy .up k h
  have sl := T.self d judge .latestPoint .up k h
  have same : rhythmTimeline? policy d judge k = rhythmTimeline? .latestPoint d judge k := by
    simp [rhythmTimeline?,sa,sl]
  exact same.trans (Seal.atHit d judge .up k h)

/-- 任一策略下，在第一类卖点上读顶。 -/
theorem rhythmTimeline?_at_firstSell (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (k : Nat) (h : firstPointAt d judge .down k = true) :
    rhythmTimeline? policy d judge k = some .top := by
  have sa := T.self d judge policy .down k h
  have sl := T.self d judge .latestPoint .down k h
  have same : rhythmTimeline? policy d judge k = rhythmTimeline? .latestPoint d judge k := by
    simp [rhythmTimeline?,sa,sl]
  exact same.trans (Seal.atHit d judge .down k h)

/-- 段表里只有一个第一类买卖点时，任一策略的整段读数都与把观察起点设在它上面的主干 `rhythmAt?` 逐点相同。 -/
theorem rhythmTimeline?_single (policy : RhythmPolicy P) (d : Decomposition P)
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
  · exact (T.lineAgree d judge _ cut hn).symm.trans hL

/-- 只依赖不晚于观察切点的第一类买卖点（最近点策略）：两份分解的段表、中枢表、深度与端点价格读取相同时，
只要到观察切点为止两侧的第一类买卖点相同（力度判定可以不同），最近点策略的整段读数就相同。 -/
theorem rhythmTimeline?_latestPoint_congr_prefix (a b : Decomposition P)
    (judge judge' : StrengthJudge P) (hs : a.steps = b.steps)
    (hz : a.ledger.centers = b.ledger.centers) (hn : a.depth = b.depth)
    (hp : ∀ i, a.prices? i = b.prices? i) (cut : Nat)
    (h : ∀ k, k ≤ cut → ∀ s, firstPointAt a judge s k = firstPointAt b judge' s k) :
    rhythmTimeline? .latestPoint a judge cut = rhythmTimeline? .latestPoint b judge' cut := by
  exact R.causal .latestPoint a b judge judge' hs hz hn hp cut h

/-- 只依赖不晚于观察切点的第一类买卖点（最近活动策略）：前提同上，最近活动策略的整段读数相同。 -/
theorem rhythmTimeline?_latestActive_congr_prefix (a b : Decomposition P)
    (judge judge' : StrengthJudge P) (hs : a.steps = b.steps)
    (hz : a.ledger.centers = b.ledger.centers) (hn : a.depth = b.depth)
    (hp : ∀ i, a.prices? i = b.prices? i) (cut : Nat)
    (h : ∀ k, k ≤ cut → ∀ s, firstPointAt a judge s k = firstPointAt b judge' s k) :
    rhythmTimeline? .latestActive a judge cut = rhythmTimeline? .latestActive b judge' cut := by
  rw [T.lineDefault,T.lineDefault]; exact R.causal .latestActive a b judge judge' hs hz hn hp cut h

/-- 任一策略下，相邻两个切点选出同一个起点且都有阶段时，阶段的变化落在 `rhythmStep` 内：
底可以保持或转入中间，顶可以保持或转入中间，中间只能保持。 -/
theorem rhythmTimeline_step_of_anchor_eq (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) {c o : Nat} (hc : c + 1 ≤ d.steps.length)
    (h0 : rhythmAnchor? policy d judge c = some o)
    (h1 : rhythmAnchor? policy d judge (c + 1) = some o)
    {a b : Rhythm} (ha : rhythmTimeline? policy d judge c = some a)
    (hb : rhythmTimeline? policy d judge (c + 1) = some b) : rhythmStep a b = true := by
  cases he : d.reorigin? o with
  | none => simp [rhythmTimeline?,h0,he] at ha
  | some e =>
    rw [T.fixed _ _ _ h0 he] at ha
    rw [T.fixed _ _ _ h1 he] at hb
    exact rhythm_step _ _ ha hb

/-- 最近点策略下，观察切点前进一格而没有遇到新的第一类买卖点、且前后都有阶段时，阶段的变化落在 `rhythmStep` 内。 -/
theorem rhythmTimeline_latestPoint_step (d : Decomposition P) (judge : StrengthJudge P) {c : Nat}
    (hc : c + 1 ≤ d.steps.length)
    (hnew : firstPointAt d judge .up (c + 1) = false ∧ firstPointAt d judge .down (c + 1) = false)
    {a b : Rhythm} (ha : rhythmTimeline? .latestPoint d judge c = some a)
    (hb : rhythmTimeline? .latestPoint d judge (c + 1) = some b) : rhythmStep a b = true := by
  exact Seal.step d judge hc hnew ha hb

/-! ## 与按构造过程的划分的关系 -/

/-- 任一策略下，读底时确有一次底部构造在进行。 -/
theorem bottom_imp_active (policy : RhythmPolicy P) (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) (h : rhythmTimeline? policy d judge cut = some .bottom) :
    constructionActive d judge .up cut = true := by
  exact T.supported d judge policy .up cut h

/-- 任一策略下，读顶时确有一次顶部构造在进行。 -/
theorem top_imp_active (policy : RhythmPolicy P) (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) (h : rhythmTimeline? policy d judge cut = some .top) :
    constructionActive d judge .down cut = true := by
  exact T.supported d judge policy .down cut h

/-- 活动策略读中间，当且仅当观察切点不越界、不晚于观察切点已有第一类买卖点、且两侧都没有构造在进行。 -/
theorem active_eq_middle_iff (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmTimeline? (.active choose) d judge cut = some .middle ↔
      (rhythmAnchor? .latestPoint d judge cut).isSome = true ∧
      constructionActive d judge .up cut = false ∧
      constructionActive d judge .down cut = false := by
  exact T.mid d judge choose cut

/-- 活动策略的读数在每个观察切点都忠实于按构造过程的划分，不论选择函数是什么。 -/
theorem faithful_active (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    FaithfulAt d judge cut (rhythmTimeline? (.active choose) d judge cut) := by
  exact T.faithful d judge choose cut

/-- 两侧都有构造在进行时，活动策略读底或读顶。 -/
theorem active_bottom_or_top_of_both_active
    (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (hu : constructionActive d judge .up cut = true)
    (hd : constructionActive d judge .down cut = true) :
    rhythmTimeline? (.active choose) d judge cut = some .bottom ∨
      rhythmTimeline? (.active choose) d judge cut = some .top := by
  obtain ⟨s,_,hs⟩ := T.endLive d judge choose cut .up hu
  cases s <;> simp_all

/-- 两侧都有构造在进行时，`FaithfulAt` 对读数不作任何限制。 -/
theorem faithfulAt_of_both_active (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (hu : constructionActive d judge .up cut = true)
    (hd : constructionActive d judge .down cut = true) (r : Option Rhythm) :
    FaithfulAt d judge cut r := by
  obtain ⟨k,hk,hp,e,he,hi⟩ := (Seal.memberAct _ _ _ _).mp hu
  have hv : originActive d judge k cut = true := by simp [originActive,he,hi]
  have hc := (R.liveInfo _ _ hv).2.1
  have hn : rhythmAnchor? .latestPoint d judge cut ≠ none := by
    intro hh; rcases (Seal.noAnchor _ _ _).mp hh with h|h
    · omega
    · have := (h k hk).1; simp_all
  simp [FaithfulAt,hu,hd,hn]

/-- 一致域之一：两侧不同时有构造在进行时，任何忠实于按构造过程的划分的读数都等于活动策略的读数，不论选择函数是什么。 -/
theorem faithful_unique_of_not_both_active
    (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : ¬ (constructionActive d judge .up cut = true ∧ constructionActive d judge .down cut = true))
    {r : Option Rhythm} (hr : FaithfulAt d judge cut r) :
    r = rhythmTimeline? (.active choose) d judge cut := by
  exact T.unique d judge choose cut h hr

/-- 表示定理：固定分解与力度判定。一列读数若在每个切点都忠实于按构造过程的划分，在第一类买点上读底、
在第一类卖点上读顶，且两侧都有构造在进行时读底或读顶，那么它就是某个选择函数下活动策略的读数。 -/
theorem active_representation (d : Decomposition P) (judge : StrengthJudge P)
    (r : Nat → Option Rhythm)
    (hf : ∀ cut, FaithfulAt d judge cut (r cut))
    (hbuy : ∀ k, firstPointAt d judge .up k = true → r k = some .bottom)
    (hsell : ∀ k, firstPointAt d judge .down k = true → r k = some .top)
    (hboth : ∀ cut, constructionActive d judge .up cut = true →
      constructionActive d judge .down cut = true → r cut = some .bottom ∨ r cut = some .top) :
    ∃ choose : Decomposition P → StrengthJudge P → Nat → Option Nat,
      ∀ cut, rhythmTimeline? (.active choose) d judge cut = r cut := by
  exact T.repr d judge r hf hbuy hsell hboth

/-- 没有重叠的构造时，底部构造与顶部构造不同时在进行。 -/
theorem not_both_active_of_noOverlap (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : NoOverlap d judge cut) :
    ¬ (constructionActive d judge .up cut = true ∧ constructionActive d judge .down cut = true) := by
  exact Seal.notBoth d judge cut h

/-- 一致域之二：没有重叠的构造时，最近点策略与活动策略选出同一个起点，不论选择函数是什么。 -/
theorem rhythmAnchor?_policy_eq_of_noOverlap
    (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) (h : NoOverlap d judge cut) :
    rhythmAnchor? .latestPoint d judge cut = rhythmAnchor? (.active choose) d judge cut := by
  exact T.agree d judge choose cut h

/-- 一致域之二：没有重叠的构造时，最近点策略与活动策略的整段读数相同，不论选择函数是什么。 -/
theorem rhythmTimeline?_policy_eq_of_noOverlap
    (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) (h : NoOverlap d judge cut) :
    rhythmTimeline? .latestPoint d judge cut = rhythmTimeline? (.active choose) d judge cut := by
  exact T.lineAgree d judge choose cut h

/-- 没有重叠的构造时，最近点策略的读数也忠实于按构造过程的划分。 -/
theorem faithful_latestPoint_of_noOverlap (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) (h : NoOverlap d judge cut) :
    FaithfulAt d judge cut (rhythmTimeline? .latestPoint d judge cut) := by
  exact Seal.faithful d judge cut h

end

end Chan.Proofs.RhythmTimelineBasics
