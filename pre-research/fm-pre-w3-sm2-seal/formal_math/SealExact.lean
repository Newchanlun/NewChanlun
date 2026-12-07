module
public import DomainProof
namespace SealExact
open Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Signal.Collide Chan.Proofs.RhythmTimelineBasics Chan.Proofs.RhythmBasics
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
    e.origin = o ∧ e.steps = d.steps ∧ e.depth = d.depth ∧ e.marks = d.marks ∧
      e.closingDir? = d.closingDir? ∧ e.ledger.centers = d.ledger.centers := by 
  exact ⟨(Seal.fields d o h).1,(Seal.fields d o h).2.1,(Seal.fields d o h).2.2.1,(Seal.fields d o h).2.2.2.2⟩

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

/-- `rhythmAnchor?` 给出 `o` 当且仅当：观察切点不越界，`o` 不晚于观察切点，`o` 是某一侧的第一类买卖点，
且 `o` 之后到观察切点为止没有别的第一类买卖点。 -/
theorem rhythmAnchor?_eq_some_iff (d : Decomposition P) (judge : StrengthJudge P) (cut o : Nat) :
    rhythmAnchor? d judge cut = some o ↔
      cut ≤ d.steps.length ∧ o ≤ cut ∧
      (firstPointAt d judge .up o = true ∨ firstPointAt d judge .down o = true) ∧
      ∀ k, o < k → k ≤ cut →
        firstPointAt d judge .up k = false ∧ firstPointAt d judge .down k = false := by 
  exact Seal.anchor d judge cut o

/-- `rhythmAnchor?` 无值当且仅当：观察切点越界，或不晚于观察切点没有任何第一类买卖点。 -/
theorem rhythmAnchor?_eq_none_iff (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAnchor? d judge cut = none ↔
      d.steps.length < cut ∨
      ∀ k, k ≤ cut →
        firstPointAt d judge .up k = false ∧ firstPointAt d judge .down k = false := by 
  exact Seal.noAnchor d judge cut

/-- 在一个第一类买卖点上，决定阶段的起点就是它自己。 -/
theorem rhythmAnchor?_self (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (k : Nat)
    (h : firstPointAt d judge side k = true) : rhythmAnchor? d judge k = some k := by 
  exact Seal.selfAnchor d judge side k h

/-- 决定阶段的起点随观察切点前进不后退。 -/
theorem rhythmAnchor?_mono (d : Decomposition P) (judge : StrengthJudge P) {c c' o o' : Nat}
    (hc : c ≤ c') (h : rhythmAnchor? d judge c = some o) (h' : rhythmAnchor? d judge c' = some o') :
    o ≤ o' := by 
  exact Seal.monoAnchor d judge hc h h'

/-- 决定阶段的起点不依赖分解上预设的观察起点。 -/
theorem rhythmAnchor?_reorigin (d : Decomposition P) (judge : StrengthJudge P) (o : Nat)
    {e : Decomposition P} (h : d.reorigin? o = some e) (cut : Nat) :
    rhythmAnchor? e judge cut = rhythmAnchor? d judge cut := by 
  exact Seal.resetAnchor d judge o h cut

/-! ## 整段走势上的阶段 -/

/-- 整段读数不依赖分解上预设的观察起点。 -/
theorem rhythmTimeline?_reorigin (d : Decomposition P) (judge : StrengthJudge P) (o : Nat)
    {e : Decomposition P} (h : d.reorigin? o = some e) (cut : Nat) :
    rhythmTimeline? e judge cut = rhythmTimeline? d judge cut := by 
  exact Seal.resetLine d judge o h cut

/-- 与固定起点读取器一致：`rhythmAnchor?` 给出 `o` 时，整段读数等于把观察起点换到 `o` 后主干 `rhythmAt?` 的读数。 -/
theorem rhythmTimeline?_eq_rhythmAt? (d : Decomposition P) (judge : StrengthJudge P) (cut o : Nat)
    {e : Decomposition P} (ha : rhythmAnchor? d judge cut = some o) (he : d.reorigin? o = some e) :
    rhythmTimeline? d judge cut = rhythmAt? e judge cut := by 
  exact Seal.lineFixed d judge cut o ha he

/-- 整段读数有值当且仅当决定阶段的起点有值。 -/
theorem rhythmTimeline?_isSome_iff (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    (rhythmTimeline? d judge cut).isSome = true ↔ (rhythmAnchor? d judge cut).isSome = true := by 
  exact Seal.some_iff d judge cut

/-- 覆盖：从任何一个第一类买卖点起到段表末尾，每个切点都有阶段。 -/
theorem rhythmTimeline?_isSome_of_le (d : Decomposition P) (judge : StrengthJudge P) (side : Dir)
    {k cut : Nat} (hk : firstPointAt d judge side k = true) (hkc : k ≤ cut)
    (hc : cut ≤ d.steps.length) : (rhythmTimeline? d judge cut).isSome = true := by 
  apply covered _ _ k cut _ hkc hc; cases side <;> simp_all [event]

/-- 在第一类买点上读底。 -/
theorem rhythmTimeline?_at_firstBuy (d : Decomposition P) (judge : StrengthJudge P) (k : Nat)
    (h : firstPointAt d judge .up k = true) : rhythmTimeline? d judge k = some .bottom := by 
  exact Seal.atHit d judge .up k h

/-- 在第一类卖点上读顶。 -/
theorem rhythmTimeline?_at_firstSell (d : Decomposition P) (judge : StrengthJudge P) (k : Nat)
    (h : firstPointAt d judge .down k = true) : rhythmTimeline? d judge k = some .top := by 
  exact Seal.atHit d judge .down k h

/-- 段表里只有一个第一类买卖点时，整段读数与把观察起点设在它上面的主干 `rhythmAt?` 逐点相同。 -/
theorem rhythmTimeline?_single (d : Decomposition P) (judge : StrengthJudge P) (o : Nat)
    {e : Decomposition P} (he : d.reorigin? o = some e)
    (hit : firstPointAt d judge .up o = true ∨ firstPointAt d judge .down o = true)
    (uniq : ∀ k, firstPointAt d judge .up k = true ∨ firstPointAt d judge .down k = true → k = o)
    (cut : Nat) : rhythmTimeline? d judge cut = rhythmAt? e judge cut := by 
  have hl := (Seal.ri d o).mp (by simp [he])
  have hh := he
  simp [Decomposition.reorigin?,hl] at hh
  subst e
  apply single d judge o hl
  · simpa [event] using hit
  · intro k hk
    exact uniq k (by simpa [event] using hk)

/-- 只依赖不晚于观察切点的第一类买卖点：同一份分解上两个力度判定，只要到观察切点为止两侧的第一类买卖点相同，
整段读数就相同。 -/
theorem rhythmTimeline?_congr_judge (d : Decomposition P) (judge judge' : StrengthJudge P) (cut : Nat)
    (h : ∀ k, k ≤ cut → ∀ s, firstPointAt d judge s k = firstPointAt d judge' s k) :
    rhythmTimeline? d judge cut = rhythmTimeline? d judge' cut := by 
  exact timeline_prefix d judge judge' cut h

/-- 观察切点前进一格而没有遇到新的第一类买卖点时，阶段的变化落在 `rhythmStep` 内：
底可以保持或转入中间，顶可以保持或转入中间，中间只能保持。 -/
theorem rhythmTimeline_step (d : Decomposition P) (judge : StrengthJudge P) {c : Nat}
    (hc : c + 1 ≤ d.steps.length)
    (hnew : firstPointAt d judge .up (c + 1) = false ∧ firstPointAt d judge .down (c + 1) = false)
    {a b : Rhythm} (ha : rhythmTimeline? d judge c = some a)
    (hb : rhythmTimeline? d judge (c + 1) = some b) : rhythmStep a b = true := by 
  exact Seal.step d judge hc hnew ha hb

/-! ## 与按构造过程的划分的关系 -/

/-- 读底时确有一次底部构造在进行。 -/
theorem bottom_imp_active (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : rhythmTimeline? d judge cut = some .bottom) :
    constructionActive d judge .up cut = true := by 
  exact Seal.globalEnd d judge .up cut h

/-- 读顶时确有一次顶部构造在进行。 -/
theorem top_imp_active (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : rhythmTimeline? d judge cut = some .top) :
    constructionActive d judge .down cut = true := by 
  exact Seal.globalEnd d judge .down cut h

/-- 没有重叠的构造时，底部构造与顶部构造不同时在进行。 -/
theorem not_both_active_of_noOverlap (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : NoOverlap d judge cut) :
    ¬ (constructionActive d judge .up cut = true ∧ constructionActive d judge .down cut = true) := by 
  exact Seal.notBoth d judge cut h

/-- 没有重叠的构造时，整段读数忠实于按构造过程的划分。 -/
theorem faithful_of_noOverlap (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : NoOverlap d judge cut) : FaithfulAt d judge cut (rhythmTimeline? d judge cut) := by 
  exact Seal.faithful d judge cut h

/-- 一致域：没有重叠的构造时，任何忠实于按构造过程的划分的读数都等于整段读数。 -/
theorem faithful_unique_of_noOverlap (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (h : NoOverlap d judge cut) {r : Option Rhythm} (hr : FaithfulAt d judge cut r) :
    r = rhythmTimeline? d judge cut := by 
  exact Seal.uniqueRead d judge cut h hr

end

end SealExact
