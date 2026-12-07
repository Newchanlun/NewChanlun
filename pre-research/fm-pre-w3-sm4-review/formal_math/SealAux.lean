module

public import Legacy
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
end Chan.Proofs.RhythmTimelineBasics
