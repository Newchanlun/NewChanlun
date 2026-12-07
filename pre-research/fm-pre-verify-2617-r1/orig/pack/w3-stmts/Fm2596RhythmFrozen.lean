module

public import Chan.Defs.Signal.Rhythm

@[expose] public section

namespace Chan.Proofs.RhythmBasics

open Chan.Defs.Signal Chan.Defs.Alt

universe u
variable {P : Type u} [LinearOrder P]

/-! ## 辅助定义 -/

/-- 固定分解与力度判定、观察切点前进一格时允许的阶段变化：
底可以保持或转入中间，顶可以保持或转入中间，中间只能保持。 -/
def rhythmStep : Rhythm → Rhythm → Bool
  | .bottom, .bottom => true
  | .bottom, .middle => true
  | .top, .top => true
  | .top, .middle => true
  | .middle, .middle => true
  | _, _ => false

/-- 该侧的第三类买卖点判定：上侧读第三类买点或类第三类买点，下侧读第三类卖点或类第三类卖点。 -/
def thirdOn (d : Decomposition P) (side : Dir) (k : Nat) : Bool :=
  match side with
  | .up => isThirdBuy d k || isPseudoThirdBuy d k
  | .down => isThirdSell d k || isPseudoThirdSell d k

/-! ## 构造的结局 -/

theorem constructionOutcome?_eq_none_iff (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) :
    constructionOutcome? d judge side cut = none ↔
      cut < d.origin ∨ d.steps.length < cut ∨ firstPoint d judge side d.origin = false := by
  sorry

theorem constructionOutcome?_origin (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (h : firstPoint d judge side d.origin = true) :
    constructionOutcome? d judge side d.origin = some .forming := by sorry

/-- 结局一旦不是「在构造中」，观察切点再往后（不超出段表）结局不变。 -/
theorem constructionOutcome?_settled (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) {c c' : Nat} (hcc : c ≤ c') (hc' : c' ≤ d.steps.length)
    {o : ConstructionOutcome} (ho : o ≠ .forming)
    (h : constructionOutcome? d judge side c = some o) :
    constructionOutcome? d judge side c' = some o := by sorry

theorem inConstruction_iff (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) :
    inConstruction d judge side cut = true ↔
      constructionOutcome? d judge side cut = some .forming := by sorry

/-- 观察切点在构造过程之内时，起点与它之间的每个切点也在构造过程之内。 -/
theorem inConstruction_of_le (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) {c c' : Nat} (hoc : d.origin ≤ c) (hcc : c ≤ c')
    (h : inConstruction d judge side c' = true) :
    inConstruction d judge side c = true := by sorry

/-- 结局为完成时，起点与观察切点之间有一个切点是同侧的第三类买卖点。 -/
theorem completed_imp_third (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat)
    (h : constructionOutcome? d judge side cut = some .completed) :
    ∃ k, d.origin ≤ k ∧ k ≤ cut ∧ thirdOn d side k = true := by sorry

/-- 结局为失败时，起点与观察切点之间有一个切点是反侧的第三类买卖点。 -/
theorem failed_imp_third (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat)
    (h : constructionOutcome? d judge side cut = some .failed) :
    ∃ k, d.origin ≤ k ∧ k ≤ cut ∧ thirdOn d side.flip k = true := by sorry

/-- 同一分解、同一力度判定、同一观察切点上，底部构造与顶部构造不同时有值。 -/
theorem constructionOutcome?_sides_exclusive (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) :
    ¬ ((constructionOutcome? d judge .up cut).isSome ∧
        (constructionOutcome? d judge .down cut).isSome) := by sorry

/-! ## 三阶段 -/

theorem rhythmAt?_eq_bottom_iff (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAt? d judge cut = some .bottom ↔ inConstruction d judge .up cut = true := by sorry

theorem rhythmAt?_eq_top_iff (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAt? d judge cut = some .top ↔ inConstruction d judge .down cut = true := by sorry

theorem rhythmAt?_eq_middle_iff (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAt? d judge cut = some .middle ↔
      ∃ (side : Dir) (o : ConstructionOutcome),
        constructionOutcome? d judge side cut = some o ∧ o ≠ .forming := by sorry

theorem rhythmAt?_eq_none_iff (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAt? d judge cut = none ↔
      constructionOutcome? d judge .up cut = none ∧
        constructionOutcome? d judge .down cut = none := by sorry

theorem rhythmAt?_origin_bottom_iff (d : Decomposition P) (judge : StrengthJudge P) :
    rhythmAt? d judge d.origin = some .bottom ↔ firstPoint d judge .up d.origin = true := by
  sorry

theorem rhythmAt?_origin_top_iff (d : Decomposition P) (judge : StrengthJudge P) :
    rhythmAt? d judge d.origin = some .top ↔ firstPoint d judge .down d.origin = true := by
  sorry

/-- 观察切点处有阶段时，往后直到段表末尾的每个切点也有阶段。 -/
theorem rhythmAt?_isSome_of_le (d : Decomposition P) (judge : StrengthJudge P)
    {c c' : Nat} (hcc : c ≤ c') (hc' : c' ≤ d.steps.length)
    (h : (rhythmAt? d judge c).isSome) : (rhythmAt? d judge c').isSome := by sorry

/-- 三阶段的状态机：固定分解与力度判定，观察切点前进一格，阶段变化落在 `rhythmStep` 内。 -/
theorem rhythm_step (d : Decomposition P) (judge : StrengthJudge P) {c : Nat}
    {a b : Rhythm} (ha : rhythmAt? d judge c = some a)
    (hb : rhythmAt? d judge (c + 1) = some b) : rhythmStep a b = true := by sorry

/-- 进入中间之后，往后直到段表末尾的每个切点都是中间。 -/
theorem rhythm_middle_absorbing (d : Decomposition P) (judge : StrengthJudge P)
    {c c' : Nat} (hcc : c ≤ c') (hc' : c' ≤ d.steps.length)
    (h : rhythmAt? d judge c = some .middle) : rhythmAt? d judge c' = some .middle := by sorry

end Chan.Proofs.RhythmBasics
