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

example (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) :
    constructionOutcome? d judge side cut = none ↔
      cut < d.origin ∨ d.steps.length < cut ∨ firstPoint d judge side d.origin = false := by decide

example (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (h : firstPoint d judge side d.origin = true) :
    constructionOutcome? d judge side d.origin = some .forming := by decide

/-- 结局一旦不是「在构造中」，观察切点再往后（不超出段表）结局不变。 -/
example (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) {c c' : Nat} (hcc : c ≤ c') (hc' : c' ≤ d.steps.length)
    {o : ConstructionOutcome} (ho : o ≠ .forming)
    (h : constructionOutcome? d judge side c = some o) :
    constructionOutcome? d judge side c' = some o := by decide

example (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat) :
    inConstruction d judge side cut = true ↔
      constructionOutcome? d judge side cut = some .forming := by decide

/-- 观察切点在构造过程之内时，起点与它之间的每个切点也在构造过程之内。 -/
example (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) {c c' : Nat} (hoc : d.origin ≤ c) (hcc : c ≤ c')
    (h : inConstruction d judge side c' = true) :
    inConstruction d judge side c = true := by decide

/-- 结局为完成时，起点与观察切点之间有一个切点是同侧的第三类买卖点。 -/
example (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat)
    (h : constructionOutcome? d judge side cut = some .completed) :
    ∃ k, d.origin ≤ k ∧ k ≤ cut ∧ thirdOn d side k = true := by decide

/-- 结局为失败时，起点与观察切点之间有一个切点是反侧的第三类买卖点。 -/
example (d : Decomposition P) (judge : StrengthJudge P)
    (side : Dir) (cut : Nat)
    (h : constructionOutcome? d judge side cut = some .failed) :
    ∃ k, d.origin ≤ k ∧ k ≤ cut ∧ thirdOn d side.flip k = true := by decide

/-- 同一分解、同一力度判定、同一观察切点上，底部构造与顶部构造不同时有值。 -/
example (d : Decomposition P) (judge : StrengthJudge P)
    (cut : Nat) :
    ¬ ((constructionOutcome? d judge .up cut).isSome ∧
        (constructionOutcome? d judge .down cut).isSome) := by decide

/-! ## 三阶段 -/

example (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAt? d judge cut = some .bottom ↔ inConstruction d judge .up cut = true := by decide

example (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAt? d judge cut = some .top ↔ inConstruction d judge .down cut = true := by decide

example (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAt? d judge cut = some .middle ↔
      ∃ (side : Dir) (o : ConstructionOutcome),
        constructionOutcome? d judge side cut = some o ∧ o ≠ .forming := by decide

example (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    rhythmAt? d judge cut = none ↔
      constructionOutcome? d judge .up cut = none ∧
        constructionOutcome? d judge .down cut = none := by decide

example (d : Decomposition P) (judge : StrengthJudge P) :
    rhythmAt? d judge d.origin = some .bottom ↔ firstPoint d judge .up d.origin = true := by decide

example (d : Decomposition P) (judge : StrengthJudge P) :
    rhythmAt? d judge d.origin = some .top ↔ firstPoint d judge .down d.origin = true := by decide

/-- 观察切点处有阶段时，往后直到段表末尾的每个切点也有阶段。 -/
example (d : Decomposition P) (judge : StrengthJudge P)
    {c c' : Nat} (hcc : c ≤ c') (hc' : c' ≤ d.steps.length)
    (h : (rhythmAt? d judge c).isSome) : (rhythmAt? d judge c').isSome := by decide

/-- 三阶段的状态机：固定分解与力度判定，观察切点前进一格，阶段变化落在 `rhythmStep` 内。 -/
example (d : Decomposition P) (judge : StrengthJudge P) {c : Nat}
    {a b : Rhythm} (ha : rhythmAt? d judge c = some a)
    (hb : rhythmAt? d judge (c + 1) = some b) : rhythmStep a b = true := by decide

/-- 进入中间之后，往后直到段表末尾的每个切点都是中间。 -/
example (d : Decomposition P) (judge : StrengthJudge P)
    {c c' : Nat} (hcc : c ≤ c') (hc' : c' ≤ d.steps.length)
    (h : rhythmAt? d judge c = some .middle) : rhythmAt? d judge c' = some .middle := by decide

end Chan.Proofs.RhythmBasics
