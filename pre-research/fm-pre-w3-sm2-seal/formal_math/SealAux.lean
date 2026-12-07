module

public import Chan.Defs.Signal.RhythmTimeline
public import Chan.Proofs.RhythmBasics

namespace Chan.Proofs.RhythmTimelineBasics

open Chan.Defs.Alt Chan.Defs.Signal Chan.Proofs.RhythmBasics

universe u
variable {P : Type u} [LinearOrder P]

@[expose] public section

/-- 观察切点 `cut` 处，是否有某个不晚于 `cut` 的该侧第一类买卖点，它开启的构造在 `cut` 处仍在构造过程之内。 -/
def constructionActive (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat) : Bool :=
  (List.range (cut + 1)).any fun o =>
    firstPointAt d judge side o &&
      (d.reorigin? o).any fun e => inConstruction e judge side cut

/-- 到观察切点 `cut` 为止没有重叠的构造：任意两个先后出现的第一类买卖点，较早那个开启的构造在较晚那个出现的切点上已经不在构造过程之内。 -/
def NoOverlap (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) : Prop :=
  ∀ o o' : Nat, ∀ s s' : Dir, o < o' → o' ≤ cut →
    firstPointAt d judge s o = true → firstPointAt d judge s' o' = true →
    ∀ e, d.reorigin? o = some e → inConstruction e judge s o' = false

/-- 一个读数 `r` 在观察切点 `cut` 处忠实于按构造过程的划分：只有底部构造在进行时读底，只有顶部构造在进行时读顶，
已有第一类买卖点而没有构造在进行时读中间，还没有第一类买卖点时无值。两侧都有构造在进行时不作要求。 -/
def FaithfulAt (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) (r : Option Rhythm) : Prop :=
  (constructionActive d judge .up cut = true → constructionActive d judge .down cut = false →
      r = some .bottom) ∧
  (constructionActive d judge .down cut = true → constructionActive d judge .up cut = false →
      r = some .top) ∧
  (constructionActive d judge .up cut = false → constructionActive d judge .down cut = false →
      (rhythmAnchor? d judge cut).isSome = true → r = some .middle) ∧
  (rhythmAnchor? d judge cut = none → r = none)

end
end Chan.Proofs.RhythmTimelineBasics
