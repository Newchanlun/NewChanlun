module

public import Chan.Audit.Literal.DynamicsAndAudit
public import Chan.Defs.Base.Instance
public import Chan.Defs.Dynamics.ForceSpec

/-!
# #2630 B-31：一次局部力度比较与全局加强模型
-/

@[expose] public section

namespace Chan.Audit.Math.Fm84B31

open Chan.Audit.Literal Chan.Defs Chan.Defs.Alt Chan.Defs.Base
open Chan.Defs.Dynamics Chan.Defs.Order Chan.Defs.Path

/-- B-31：D0 结论依次使用同刻力度单调、同刻方向对称、跨时刻不变。 -/
theorem strengthenedPullbackClosure : m19bD0_strengthenedPullbackClosure := by
  intro m t1 t2 fb fc hb hf
  exact (m.timeInvariant t1 t2 .up fc).mp ((m.symmetric t1 fc).mpr
    (m.monotone t1 .down fb fc hf hb))

def path : List ℚ := [14, 10, 14, 12, 14, 5, 13, 12, 16, 15]
def bars := path.map fun p => (⟨p,p,le_rfl⟩ : Bar ℚ)
def xs := ((klineOverlapBase (P := ℚ) ⟨.up⟩).build bars).seq.items
def center := Center.window? xs 0 3
def inputs : Option (ForceSpec × Bar ℚ) := do
  let z ← center
  let down ← xs[4]?
  let up ← xs[7]?
  if h : down.source.last ≤ up.source.first then
    some (⟨⟨down.source, up.source, none, h⟩, ⟨fun _ p => p⟩, .endpointDiff, .interiorOnly⟩, z.core)
  else none

def observations : Option (ℚ × ℚ × Bool × Bool) := do
  let (spec, core) ← inputs
  let down ← evalForce spec path .down .earlier
  let up ← evalForce spec path .up .later
  let returned := fun (span : Span) (n : Nat) =>
    (path.extract (span.last + 1) n).any fun p => decide (core.lo ≤ p ∧ p ≤ core.hi)
  return (down, up, returned spec.window.earlier (spec.window.later.first + 1),
    returned spec.window.later path.length)

/-- B-31：指定行情上，中枢核为 [12,14]。向下离开力度为 9，后续样本回核；向上离开力度为 4，余下的价格段从 16 到 15，终点仍在核外。 -/
theorem pairwiseFiniteSeparation :
    (center.map fun z => (z.core.lo, z.core.hi)) = some (12, 14) ∧
    (xs[4]?.map fun s => (s.priceDir?, s.exit)) = some (some .down, 5) ∧
    (xs[7]?.map fun s => (s.priceDir?, s.exit)) = some (some .up, 16) ∧
    observations = some (9, 4, true, false) := by decide +kernel

def extendedPrice (t : Nat) : ℚ := path[t]?.getD 15

/-- B-31：把有限行情的末价 15 延续下去，向上离开之后的各点始终高于核上沿。 -/
theorem pairwiseUpperSuffixOutside (t : Nat) (ht : 8 < t) :
    14 < extendedPrice t := by
  by_cases h : t = 9
  · subst t
    decide +kernel
  · have hlen : path.length ≤ t := by change 10 ≤ t; omega
    rw [extendedPrice, List.getElem?_eq_none hlen]
    decide +kernel

end Chan.Audit.Math.Fm84B31
