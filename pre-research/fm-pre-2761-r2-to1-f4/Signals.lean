import Geometry

namespace FinF4
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Option.Ratio ChanLab.Tower ChanLab.Signal
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

structure Readout where
  phase : Option Phase
  geometry : Bool
  third : Bool
  thirdBuy : Bool
  thirdSell : Bool
  pseudoBuy : Bool
  pseudoSell : Bool
  osc : Bool
  oscBuy : Bool
  oscSell : Bool
  confirmedBuy : Bool
  confirmedSell : Bool
  deriving DecidableEq

def obs (d : Decomposition ℚ) (cut : Nat) (side : Dir) : Readout :=
  ⟨phaseAt d cut, thirdGeometry d side cut, thirdPoint d side cut, isThirdBuy d cut,
  isThirdSell d cut, isPseudoThirdBuy d cut, isPseudoThirdSell d cut,
  oscillationPoint d side cut, isOscillationBuy d cut, isOscillationSell d cut,
  isConfirmedOscillationBuy d cut, isConfirmedOscillationSell d cut⟩
abbrev dec0 (b : Book) (pol : CenterPolicy) (o : Nat) :=
  decompAtDepth0? pol RRule.{0} o b.xs
def obsAt (b : Book) (pol : CenterPolicy) (o c : Nat) (s : Dir) :=
  (dec0 b pol o).map (fun d => obs d c s)

private theorem outOfRange (d : Decomposition ℚ) (c : Nat) (side : Dir)
    (h : d.steps.length + 2 ≤ c) :
    obs d c side = ⟨none,false,false,false,false,false,false,false,false,false,false,false⟩ := by
  have hc : d.steps.length < c := by omega
  have hp : phaseAt d c = none := by simp [phaseAt, hc]
  have hprice : d.prices? (c-2) = none := by
    simp [Decomposition.prices?, show ¬c-2 < d.steps.length by omega]
  have geo : ∀ s, thirdGeometry d s c = false := by
    intro s
    cases hr : d.recent d.origin c <;> simp [thirdGeometry, hprice,hr]
  simp [obs, hp, geo, thirdPoint, isThirdBuy, isThirdSell, isPseudoThirdBuy, isPseudoThirdSell,
    oscillationPoint, isOscillationBuy, isOscillationSell, isConfirmedOscillationBuy,
    isConfirmedOscillationSell]

private theorem decompLen (b : Book) (pol : CenterPolicy) (o : Nat) (d : Decomposition ℚ)
    (h : dec0 b pol o = some d) : d.steps.length = 4 := by
  unfold dec0 decompAtDepth0? at h
  dsimp only at h
  split at h
  · contradiction
  · injection h with hd; subst d; exact len b

private theorem invalidOrigin (b : Book) (pol : CenterPolicy) (o : Nat) (h : 4 < o) :
    dec0 b pol o = none := by
  unfold dec0 decompAtDepth0? certifyStage
  simp [show ¬o ≤ b.xs.length by rw [len]; omega]

/-- 界内确实生成分解；相等的信号不是“两边都没有账本”。 -/
theorem certified (b : Book) (pol : CenterPolicy) :
    ∀ o : Fin 5, (dec0 b pol o.val).isSome = true := by
  cases b <;> cases pol <;> decide +kernel

/-- 起点 0 的五个有效切点：初三次尚未成核；成核后从震荡进入离开。 -/
theorem phases (b : Book) (pol : CenterPolicy) :
    (dec0 b pol 0).map (fun d => (List.range 5).map (phaseAt d)) =
      some [some .transition, some .transition, some .transition, some .oscillation, some .departure] := by
  cases b <;> cases pol <;> decide +kernel

private theorem boundedObs (b : Book) (pol : CenterPolicy) (side : Dir) :
    ∀ o : Fin 5, ∀ c : Fin 6, obsAt b pol o.val c.val side = obsAt .sa pol o.val c.val side := by
  cases b <;> cases pol <;> cases side <;> decide +kernel

theorem fullIso (a b : Book) : StructIso RRule.{0} a.xs b.xs := by
  refine ⟨(len a).trans (len b).symm, dirEq a b, ?_, ?_, ?_, ?_, ?_⟩
  · intro k p i; rw [row, row]
  · intro k; rw [confirmed, confirmed]
  · intro s j; rw [window, window]
  · intro pol pos hi; rw [centers, centers]
  · intro pol o
    by_cases ho : o < 5
    · have bounded : ∀ c : Fin 6, ∀ side, obsAt a pol o c.val side = obsAt b pol o c.val side :=
        fun c s => (boundedObs a pol s ⟨o,ho⟩ c).trans (boundedObs b pol s ⟨o,ho⟩ c).symm
      generalize h1 : decompAtDepth0? pol RRule.{0} o a.xs = z1
      generalize h2 : decompAtDepth0? pol RRule.{0} o b.xs = z2
      change dec0 a pol o = z1 at h1
      change dec0 b pol o = z2 at h2
      cases z1 with
      | none =>
        cases z2 with
        | none => trivial
        | some d2 => have hh := bounded 0 .up; simp [obsAt,h1,h2] at hh
      | some d1 =>
        cases z2 with
        | none => have hh := bounded 0 .up; simp [obsAt,h1,h2] at hh
        | some d2 =>
          intro cut side
          have hobs : obs d1 cut side = obs d2 cut side := by
            by_cases hc : cut < 6
            · have hh := bounded ⟨cut,hc⟩ side
              simpa only [obsAt,h1,h2,Option.map_some,Option.some.injEq] using hh
            · have l1 := decompLen a pol o d1 h1
              have l2 := decompLen b pol o d2 h2
              rw [outOfRange _ _ _ (by omega), outOfRange _ _ _ (by omega)]
          simpa only [obs,Readout.mk.injEq] using hobs
    · have h1 := invalidOrigin a pol o (by omega)
      have h2 := invalidOrigin b pol o (by omega)
      unfold dec0 at h1 h2
      rw [h1,h2]; trivial
end FinF4
