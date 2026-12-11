import Coordinates
namespace Reversal
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Tower ChanLab.Signal
set_option maxRecDepth 200000
set_option maxHeartbeats 0

-- 与既验 NT17 的通用结构引理相同；完全不导入其旧行情或既有反例。
/-- 一类点的必要结构：该切点为结束边界，且末枢在此前已闭合。 -/
def tailRoom (d : Decomposition ℚ) (k : Nat) : Bool :=
  d.ledger.completed.any fun b => decide (b.stop = k) && b.centers.reverse.head?.any (fun z => decide (z.stop < k))

private theorem firstOff {d : Decomposition ℚ} {k : Nat} (hr : tailRoom d k = false)
    (J : StrengthJudge ℚ) (s : Dir) : firstPoint d J s k = false := by
  unfold tailRoom at hr
  unfold firstPoint
  apply Bool.and_eq_false_iff.mpr; right
  apply List.any_eq_false.mpr
  intro b hb
  have h := List.any_eq_false.mp hr b hb
  by_cases he : b.stop = k
  · simp only [he,decide_true,Bool.true_and] at h
    cases hc : b.centers.reverse with
    | nil => simp
    | cons z rest =>
      have hz : ¬ z.stop < k := by simpa [hc] using h
      cases rest <;> cases d.closingDir? (k-1) <;> cases d.prices? (k-1) <;> simp [hz]
  · simp [he]

def noShape (d : Decomposition ℚ) (k : Nat) : Bool :=
  !tailRoom d k && !tailRoom d (k-2) && decide (phaseAt d k ≠ some .departure)

private theorem checked : ∀ o : Fin 142,
    (book 0 o).all (noShape · 71) = true ∧
    (book 1 o).all (noShape · 8) = true ∧
    (book 2 o).all (noShape · 1) = true := by decide +kernel

theorem noSignal (J : StrengthJudge ℚ) (side : Dir) {m o k : Nat} {d : Decomposition ℚ}
    (hd : dec m o = some d) (hk : coord m k = some 71) :
    firstPoint d J side k = false ∧ secondStrength? d J side k = none ∧ thirdPoint d side k = false := by
  rw [readBook] at hd
  have hlen := certifiedLength hd
  have horg := (certifiedBound hd).1
  obtain ⟨h0,h1,h2⟩ := checked ⟨o, by omega⟩
  have hn : noShape d k = true := by
    rcases locations hk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa [hd] using h0
    · simpa [hd] using h1
    · simpa [hd] using h2
  simp only [noShape, Bool.and_eq_true, Bool.not_eq_true',decide_eq_true_eq] at hn
  have hprior := firstOff hn.1.2 J side
  exact ⟨firstOff hn.1.1 J side, by simp [secondStrength?,hprior], by simp [thirdPoint,hn.2]⟩

def SignalAt (J : StrengthJudge ℚ) (p : Nat) : Prop :=
  ∃ (m o k : Nat) (d : Decomposition ℚ) (s : Dir), dec m o = some d ∧ coord m k = some p ∧
    (firstPoint d J s k = true ∨ (secondStrength? d J s k).isSome = true ∨ thirdPoint d s k = true)

theorem invisible (J : StrengthJudge ℚ) : ¬ SignalAt J 71 := by
  rintro ⟨m,o,k,d,s,hd,hk,hs⟩
  obtain ⟨a,b,c⟩ := noSignal J s hd hk
  simp [a,b,c] at hs
end Reversal
