module

public import Chan.Proofs.RhythmTimelineBasics
public import ChanTest.RhythmTimelineWitnesses

namespace Frozen2621

open Chan.Defs.Alt Chan.Defs.Signal Chan.Proofs.RhythmBasics

universe u
variable {P : Type u} [LinearOrder P]

@[expose] public section

/-- 观察切点 `cut` 处，是否有某个不晚于 `cut` 的该侧第一类买卖点，它开启的构造在 `cut` 处仍在构造过程之内。 -/
def constructionActive (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat) : Bool :=
  (List.range (cut + 1)).any fun o =>
    firstPointAt d judge side o &&
      (d.reorigin? o).any fun e => inConstruction e judge side cut

/-- 切点 `o` 开启的构造（买侧或卖侧）在观察切点 `cut` 处是否仍在构造过程之内；`o` 超出段表长度时为 `false`。 -/
def originActive (d : Decomposition P) (judge : StrengthJudge P) (o cut : Nat) : Bool :=
  (d.reorigin? o).any fun e => inConstruction e judge .up cut || inConstruction e judge .down cut

/-- 到观察切点 `cut` 为止没有重叠的构造：任意两个先后出现的第一类买卖点，较早那个开启的构造在较晚那个出现的切点上已经不在构造过程之内。 -/
def NoOverlap (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) : Prop :=
  ∀ o o' : Nat, ∀ s s' : Dir, o < o' → o' ≤ cut →
    firstPointAt d judge s o = true → firstPointAt d judge s' o' = true →
    ∀ e, d.reorigin? o = some e → inConstruction e judge s o' = false

/-- 一个读数 `r` 在观察切点 `cut` 处忠实于按构造过程的划分。
越界时 `r` 必须无值。界内仅买侧活动时读底，仅卖侧活动时读顶；两侧都不活动时，已有第一类买卖点读中间，否则无值。两侧都活动时不限制 `r`。 -/
def FaithfulAt (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) (r : Option Rhythm) : Prop :=
  (constructionActive d judge .up cut = true → constructionActive d judge .down cut = false →
      r = some .bottom) ∧
  (constructionActive d judge .down cut = true → constructionActive d judge .up cut = false →
      r = some .top) ∧
  (constructionActive d judge .up cut = false → constructionActive d judge .down cut = false →
      (rhythmAnchor? .latestPoint d judge cut).isSome = true → r = some .middle) ∧
  (rhythmAnchor? .latestPoint d judge cut = none → r = none)


end

public section
example : @constructionActive.{u} = @Chan.Proofs.RhythmTimelineBasics.constructionActive.{u} := rfl
example : @originActive.{u} = @Chan.Proofs.RhythmTimelineBasics.originActive.{u} := rfl
example : @NoOverlap.{u} = @Chan.Proofs.RhythmTimelineBasics.NoOverlap.{u} := rfl
example : @FaithfulAt.{u} = @Chan.Proofs.RhythmTimelineBasics.FaithfulAt.{u} := rfl

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (o : Nat),
  (d.reorigin? o).isSome = true ↔ o ≤ d.steps.length := @Chan.Proofs.RhythmTimelineBasics.reorigin?_isSome_iff

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (o : Nat) {e : Decomposition P}
    (h : d.reorigin? o = some e),
  e.origin = o ∧ e.steps = d.steps ∧ e.depth = d.depth ∧ e.rule = d.rule ∧
      e.marks = d.marks ∧ e.closingDir? = d.closingDir? ∧
      e.ledger.centers = d.ledger.centers := @Chan.Proofs.RhythmTimelineBasics.reorigin?_fields

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (o k : Nat) {e : Decomposition P}
    (h : d.reorigin? o = some e),
  e.reorigin? k = d.reorigin? k := @Chan.Proofs.RhythmTimelineBasics.reorigin?_reorigin?

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P),
  d.reorigin? d.origin = some d := @Chan.Proofs.RhythmTimelineBasics.reorigin?_origin

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P) (o : Nat)
    {e : Decomposition P} (h : d.reorigin? o = some e) (side : Dir) (k : Nat),
  firstPointAt e judge side k = firstPointAt d judge side k := @Chan.Proofs.RhythmTimelineBasics.firstPointAt_reorigin

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P) (side : Dir),
  firstPointAt d judge side d.origin = firstPoint d judge side d.origin := @Chan.Proofs.RhythmTimelineBasics.firstPointAt_origin

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P) (k : Nat),
  ¬ (firstPointAt d judge .up k = true ∧ firstPointAt d judge .down k = true) := @Chan.Proofs.RhythmTimelineBasics.firstPointAt_sides_exclusive

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (k : Nat)
    (h : firstPointAt d judge side k = true),
  k ≤ d.steps.length := @Chan.Proofs.RhythmTimelineBasics.firstPointAt_le_length

example : ∀ {P : Type u} [LinearOrder P] (policy : RhythmPolicy P) (d : Decomposition P) (judge : StrengthJudge P)
    (cut o : Nat) (h : rhythmAnchor? policy d judge cut = some o),
  o ≤ cut ∧ cut ≤ d.steps.length ∧
      (firstPointAt d judge .up o = true ∨ firstPointAt d judge .down o = true) := @Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_spec

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P)
    (cut o : Nat),
  rhythmAnchor? .latestPoint d judge cut = some o ↔
      cut ≤ d.steps.length ∧ o ≤ cut ∧
      (firstPointAt d judge .up o = true ∨ firstPointAt d judge .down o = true) ∧
      ∀ k, o < k → k ≤ cut →
        firstPointAt d judge .up k = false ∧ firstPointAt d judge .down k = false := @Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_latestPoint_eq_some_iff

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P)
    (cut o : Nat),
  rhythmAnchor? .latestActive d judge cut = some o ↔
      cut ≤ d.steps.length ∧ o ≤ cut ∧
      ((originActive d judge o cut = true ∧
          ∀ k, o < k → k ≤ cut → originActive d judge k cut = false) ∨
        ((∀ k, k ≤ cut → originActive d judge k cut = false) ∧
          rhythmAnchor? .latestPoint d judge cut = some o)) := @Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_latestActive_eq_some_iff

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P) (o cut : Nat)
    (h : originActive d judge o cut = true),
  o ≤ cut ∧ (firstPointAt d judge .up o = true ∨ firstPointAt d judge .down o = true) := @Chan.Proofs.RhythmTimelineBasics.originActive_imp_firstPointAt

example : ∀ {P : Type u} [LinearOrder P] (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut o k : Nat)
    (h : rhythmAnchor? (.active choose) d judge cut = some o)
    (hk : k ≤ cut) (hact : originActive d judge k cut = true),
  originActive d judge o cut = true := @Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_active_originActive

example : ∀ {P : Type u} [LinearOrder P] (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut o : Nat) {e : Decomposition P}
    (hcut : cut ≤ d.steps.length)
    (hnew : firstPointAt d judge .up cut = false ∧ firstPointAt d judge .down cut = false)
    (he : d.reorigin? 0 = some e) (hc : choose e judge cut = some o)
    (ho : o ≤ cut) (hact : originActive d judge o cut = true),
  rhythmAnchor? (.active choose) d judge cut = some o := @Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_active_of_choose

example : ∀ {P : Type u} [LinearOrder P] (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) {e : Decomposition P}
    (he : d.reorigin? 0 = some e)
    (bad : ∀ o, choose e judge cut = some o → cut < o ∨ originActive d judge o cut = false),
  rhythmAnchor? (.active choose) d judge cut = rhythmAnchor? .latestActive d judge cut := @Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_active_fallback

example : ∀ {P : Type u} [LinearOrder P] (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (cut : Nat),
  rhythmAnchor? policy d judge cut = none ↔
      d.steps.length < cut ∨
      ∀ k, k ≤ cut →
        firstPointAt d judge .up k = false ∧ firstPointAt d judge .down k = false := @Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_eq_none_iff

example : ∀ {P : Type u} [LinearOrder P] (policy : RhythmPolicy P) (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (k : Nat) (h : firstPointAt d judge side k = true),
  rhythmAnchor? policy d judge k = some k := @Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_self

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P)
    {c c' o o' : Nat} (hc : c ≤ c') (h : rhythmAnchor? .latestPoint d judge c = some o)
    (h' : rhythmAnchor? .latestPoint d judge c' = some o'),
  o ≤ o' := @Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_latestPoint_mono

example : ∀ {P : Type u} [LinearOrder P] (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (o : Nat) {e : Decomposition P} (h : d.reorigin? o = some e)
    (cut : Nat),
  rhythmAnchor? policy e judge cut = rhythmAnchor? policy d judge cut := @Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_reorigin

example : ∀ {P : Type u} [LinearOrder P] (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (o : Nat) {e : Decomposition P} (h : d.reorigin? o = some e)
    (cut : Nat),
  rhythmTimeline? policy e judge cut = rhythmTimeline? policy d judge cut := @Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_reorigin

example : ∀ {P : Type u} [LinearOrder P] (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (cut o : Nat) {e : Decomposition P}
    (ha : rhythmAnchor? policy d judge cut = some o) (he : d.reorigin? o = some e),
  rhythmTimeline? policy d judge cut = rhythmAt? e judge cut := @Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_eq_rhythmAt?

example : ∀ {P : Type u} [LinearOrder P] (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (cut : Nat),
  (rhythmTimeline? policy d judge cut).isSome = true ↔
      (rhythmAnchor? policy d judge cut).isSome = true := @Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_isSome_iff

example : ∀ {P : Type u} [LinearOrder P] (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (side : Dir) {k cut : Nat}
    (hk : firstPointAt d judge side k = true) (hkc : k ≤ cut) (hc : cut ≤ d.steps.length),
  (rhythmTimeline? policy d judge cut).isSome = true := @Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_isSome_of_le

example : ∀ {P : Type u} [LinearOrder P] (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (k : Nat) (h : firstPointAt d judge .up k = true),
  rhythmTimeline? policy d judge k = some .bottom := @Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_at_firstBuy

example : ∀ {P : Type u} [LinearOrder P] (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (k : Nat) (h : firstPointAt d judge .down k = true),
  rhythmTimeline? policy d judge k = some .top := @Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_at_firstSell

example : ∀ {P : Type u} [LinearOrder P] (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) (o : Nat) {e : Decomposition P} (he : d.reorigin? o = some e)
    (hit : firstPointAt d judge .up o = true ∨ firstPointAt d judge .down o = true)
    (uniq : ∀ k, firstPointAt d judge .up k = true ∨ firstPointAt d judge .down k = true → k = o)
    (cut : Nat),
  rhythmTimeline? policy d judge cut = rhythmAt? e judge cut := @Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_single

example : ∀ {P : Type u} [LinearOrder P] (a b : Decomposition P)
    (judge judge' : StrengthJudge P) (hs : a.steps = b.steps)
    (hz : a.ledger.centers = b.ledger.centers) (hn : a.depth = b.depth)
    (hp : ∀ i, a.prices? i = b.prices? i) (cut : Nat)
    (h : ∀ k, k ≤ cut → ∀ s, firstPointAt a judge s k = firstPointAt b judge' s k),
  rhythmTimeline? .latestPoint a judge cut = rhythmTimeline? .latestPoint b judge' cut := @Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_latestPoint_congr_prefix

example : ∀ {P : Type u} [LinearOrder P] (a b : Decomposition P)
    (judge judge' : StrengthJudge P) (hs : a.steps = b.steps)
    (hz : a.ledger.centers = b.ledger.centers) (hn : a.depth = b.depth)
    (hp : ∀ i, a.prices? i = b.prices? i) (cut : Nat)
    (h : ∀ k, k ≤ cut → ∀ s, firstPointAt a judge s k = firstPointAt b judge' s k),
  rhythmTimeline? .latestActive a judge cut = rhythmTimeline? .latestActive b judge' cut := @Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_latestActive_congr_prefix

example : ∀ {P : Type u} [LinearOrder P] (policy : RhythmPolicy P) (d : Decomposition P)
    (judge : StrengthJudge P) {c o : Nat} (hc : c + 1 ≤ d.steps.length)
    (h0 : rhythmAnchor? policy d judge c = some o)
    (h1 : rhythmAnchor? policy d judge (c + 1) = some o)
    {a b : Rhythm} (ha : rhythmTimeline? policy d judge c = some a)
    (hb : rhythmTimeline? policy d judge (c + 1) = some b),
  rhythmStep a b = true := @Chan.Proofs.RhythmTimelineBasics.rhythmTimeline_step_of_anchor_eq

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P) {c : Nat}
    (hc : c + 1 ≤ d.steps.length)
    (hnew : firstPointAt d judge .up (c + 1) = false ∧ firstPointAt d judge .down (c + 1) = false)
    {a b : Rhythm} (ha : rhythmTimeline? .latestPoint d judge c = some a)
    (hb : rhythmTimeline? .latestPoint d judge (c + 1) = some b),
  rhythmStep a b = true := @Chan.Proofs.RhythmTimelineBasics.rhythmTimeline_latestPoint_step

example : ∀ {P : Type u} [LinearOrder P] (policy : RhythmPolicy P) (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) (h : rhythmTimeline? policy d judge cut = some .bottom),
  constructionActive d judge .up cut = true := @Chan.Proofs.RhythmTimelineBasics.bottom_imp_active

example : ∀ {P : Type u} [LinearOrder P] (policy : RhythmPolicy P) (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) (h : rhythmTimeline? policy d judge cut = some .top),
  constructionActive d judge .down cut = true := @Chan.Proofs.RhythmTimelineBasics.top_imp_active

example : ∀ {P : Type u} [LinearOrder P] (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat),
  rhythmTimeline? (.active choose) d judge cut = some .middle ↔
      (rhythmAnchor? .latestPoint d judge cut).isSome = true ∧
      constructionActive d judge .up cut = false ∧
      constructionActive d judge .down cut = false := @Chan.Proofs.RhythmTimelineBasics.active_eq_middle_iff

example : ∀ {P : Type u} [LinearOrder P] (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat),
  FaithfulAt d judge cut (rhythmTimeline? (.active choose) d judge cut) := @Chan.Proofs.RhythmTimelineBasics.faithful_active

example : ∀ {P : Type u} [LinearOrder P] (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (hu : constructionActive d judge .up cut = true)
    (hd : constructionActive d judge .down cut = true),
  rhythmTimeline? (.active choose) d judge cut = some .bottom ∨
      rhythmTimeline? (.active choose) d judge cut = some .top := @Chan.Proofs.RhythmTimelineBasics.active_bottom_or_top_of_both_active

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (hu : constructionActive d judge .up cut = true)
    (hd : constructionActive d judge .down cut = true) (r : Option Rhythm),
  FaithfulAt d judge cut r := @Chan.Proofs.RhythmTimelineBasics.faithfulAt_of_both_active

example : ∀ {P : Type u} [LinearOrder P] (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : ¬ (constructionActive d judge .up cut = true ∧ constructionActive d judge .down cut = true))
    {r : Option Rhythm} (hr : FaithfulAt d judge cut r),
  r = rhythmTimeline? (.active choose) d judge cut := @Chan.Proofs.RhythmTimelineBasics.faithful_unique_of_not_both_active

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P)
    (r : Nat → Option Rhythm)
    (hf : ∀ cut, FaithfulAt d judge cut (r cut))
    (hbuy : ∀ k, firstPointAt d judge .up k = true → r k = some .bottom)
    (hsell : ∀ k, firstPointAt d judge .down k = true → r k = some .top)
    (hboth : ∀ cut, constructionActive d judge .up cut = true →
      constructionActive d judge .down cut = true → r cut = some .bottom ∨ r cut = some .top),
  ∃ choose : Decomposition P → StrengthJudge P → Nat → Option Nat,
      ∀ cut, rhythmTimeline? (.active choose) d judge cut = r cut := @Chan.Proofs.RhythmTimelineBasics.active_representation

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P)
    (r : Nat → Option Rhythm),
  (∃ choose : Decomposition P → StrengthJudge P → Nat → Option Nat,
        ∀ cut, rhythmTimeline? (.active choose) d judge cut = r cut) ↔
      (∀ cut, FaithfulAt d judge cut (r cut)) ∧
      (∀ k, firstPointAt d judge .up k = true → r k = some .bottom) ∧
      (∀ k, firstPointAt d judge .down k = true → r k = some .top) ∧
      (∀ cut, constructionActive d judge .up cut = true →
        constructionActive d judge .down cut = true →
        r cut = some .bottom ∨ r cut = some .top) := @Chan.Proofs.RhythmTimelineBasics.active_representation_iff

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : NoOverlap d judge cut),
  ¬ (constructionActive d judge .up cut = true ∧ constructionActive d judge .down cut = true) := @Chan.Proofs.RhythmTimelineBasics.not_both_active_of_noOverlap

example : ∀ {P : Type u} [LinearOrder P] (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) (h : NoOverlap d judge cut),
  rhythmAnchor? .latestPoint d judge cut = rhythmAnchor? (.active choose) d judge cut := @Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_policy_eq_of_noOverlap

example : ∀ {P : Type u} [LinearOrder P] (choose : Decomposition P → StrengthJudge P → Nat → Option Nat)
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) (h : NoOverlap d judge cut),
  rhythmTimeline? .latestPoint d judge cut = rhythmTimeline? (.active choose) d judge cut := @Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_policy_eq_of_noOverlap

example : ∀ {P : Type u} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) (h : NoOverlap d judge cut),
  FaithfulAt d judge cut (rhythmTimeline? .latestPoint d judge cut) := @Chan.Proofs.RhythmTimelineBasics.faithful_latestPoint_of_noOverlap

end
end Frozen2621

#print axioms Chan.Proofs.RhythmTimelineBasics.reorigin?_isSome_iff
#print axioms Chan.Proofs.RhythmTimelineBasics.reorigin?_fields
#print axioms Chan.Proofs.RhythmTimelineBasics.reorigin?_reorigin?
#print axioms Chan.Proofs.RhythmTimelineBasics.reorigin?_origin
#print axioms Chan.Proofs.RhythmTimelineBasics.firstPointAt_reorigin
#print axioms Chan.Proofs.RhythmTimelineBasics.firstPointAt_origin
#print axioms Chan.Proofs.RhythmTimelineBasics.firstPointAt_sides_exclusive
#print axioms Chan.Proofs.RhythmTimelineBasics.firstPointAt_le_length
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_spec
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_latestPoint_eq_some_iff
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_latestActive_eq_some_iff
#print axioms Chan.Proofs.RhythmTimelineBasics.originActive_imp_firstPointAt
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_active_originActive
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_active_of_choose
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_active_fallback
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_eq_none_iff
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_self
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_latestPoint_mono
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_reorigin
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_reorigin
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_eq_rhythmAt?
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_isSome_iff
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_isSome_of_le
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_at_firstBuy
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_at_firstSell
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_single
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_latestPoint_congr_prefix
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_latestActive_congr_prefix
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmTimeline_step_of_anchor_eq
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmTimeline_latestPoint_step
#print axioms Chan.Proofs.RhythmTimelineBasics.bottom_imp_active
#print axioms Chan.Proofs.RhythmTimelineBasics.top_imp_active
#print axioms Chan.Proofs.RhythmTimelineBasics.active_eq_middle_iff
#print axioms Chan.Proofs.RhythmTimelineBasics.faithful_active
#print axioms Chan.Proofs.RhythmTimelineBasics.active_bottom_or_top_of_both_active
#print axioms Chan.Proofs.RhythmTimelineBasics.faithfulAt_of_both_active
#print axioms Chan.Proofs.RhythmTimelineBasics.faithful_unique_of_not_both_active
#print axioms Chan.Proofs.RhythmTimelineBasics.active_representation
#print axioms Chan.Proofs.RhythmTimelineBasics.active_representation_iff
#print axioms Chan.Proofs.RhythmTimelineBasics.not_both_active_of_noOverlap
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_policy_eq_of_noOverlap
#print axioms Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_policy_eq_of_noOverlap
#print axioms Chan.Proofs.RhythmTimelineBasics.faithful_latestPoint_of_noOverlap
#print axioms ChanTest.RhythmTimelineWitnesses.overlap
#print axioms ChanTest.RhythmTimelineWitnesses.directSwitch
#print axioms ChanTest.RhythmTimelineWitnesses.settledOverOlder
#print axioms ChanTest.RhythmTimelineWitnesses.stranded
#print axioms ChanTest.RhythmTimelineWitnesses.split24
#print axioms ChanTest.RhythmTimelineWitnesses.Four.points
#print axioms ChanTest.RhythmTimelineWitnesses.Four.split35
#print axioms ChanTest.RhythmTimelineWitnesses.custom
#print axioms ChanTest.RhythmTimelineWitnesses.union17
#print axioms ChanTest.RhythmTimelineWitnesses.union29
