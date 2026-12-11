module

public import ChanLab.Proved.Signal.NT17Reversal.Tower

/-! # NT-17 的结构性无信号
只在成功返回的同层账上调用正式三个入口，不把别处的信号移到反转点。 -/

@[expose] public section

namespace ChanLab.Signal.NT17Reversal

open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Tower ChanLab.Signal
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- 一类点的必要结构：该切点为结束边界，且末枢在此前已闭合。 -/
def tailRoom (d : Decomposition ℚ) (k : Nat) : Bool :=
  d.ledger.completed.any fun b => decide (b.stop = k) && b.centers.reverse.head?.any (fun z => decide (z.stop < k))

def noShape (d : Decomposition ℚ) (k : Nat) : Bool :=
  !tailRoom d k && !tailRoom d (k-2) && decide (phaseAt d k ≠ some .departure)

/-- p 按底摆界编号；存在任一成功账、方向及映到 p 的层内切点，能给出三类信号之一。 -/
def SignalAt (J : StrengthJudge ℚ) (p : Nat) : Prop :=
  ∃ (m o k : Nat) (d : Decomposition ℚ) (s : Dir), decomposition? m o = some d ∧ rawCut? m k = some p ∧
    (firstPoint d J s k = true ∨ (secondStrength? d J s k).isSome = true ∨ thirdPoint d s k = true)

/-- 对任何认证账，三个结构门均关时，两侧三个入口都与力度无关。 -/
theorem noPointsOfNoShape (J : StrengthJudge ℚ) (side : Dir) {d : Decomposition ℚ} {k : Nat}
    (hn : noShape d k = true) :
    firstPoint d J side k = false ∧ secondStrength? d J side k = none ∧ thirdPoint d side k = false := by
  have firstOff {d : Decomposition ℚ} {k : Nat} (hr : tailRoom d k = false)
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
  simp only [noShape, Bool.and_eq_true, Bool.not_eq_true',decide_eq_true_eq] at hn
  have hprior := firstOff hn.1.2 J side
  exact ⟨firstOff hn.1.1 J side, by simp [secondStrength?,hprior], by simp [thirdPoint,hn.2]⟩

/-- 在这三行段界中，只有三个层内切点映到 71。 -/
theorem locations71 {m k : Nat} (h : (rawCuts m)[k]? = some 71) :
    (m = 0 ∧ k = 71) ∨ (m = 1 ∧ k = 8) ∨ (m = 2 ∧ k = 1) := by
  obtain ⟨hb,hv⟩ := List.getElem?_eq_some_iff.mp h
  rcases m with _ | _ | _ | m
  · exact Or.inl ⟨rfl,by simpa [rawCuts] using hv⟩
  · have chk : ∀ i : Fin lowerCuts.length, lowerCuts[i.val]? = some 71 → i.val = 8 := by decide +kernel
    exact Or.inr (Or.inl ⟨rfl,chk ⟨k,hb⟩ h⟩)
  · have chk : ∀ i : Fin 3, [0,71,141][i.val]? = some 71 → i.val = 1 := by decide +kernel
    exact Or.inr (Or.inr ⟨rfl,chk ⟨k,hb⟩ h⟩)
  · simp [rawCuts] at hb

/-- 任意力度、任一侧、任意成功取账的层与起点，只检查映回 71 的切点。 -/
theorem noSignal (J : StrengthJudge ℚ) (side : Dir) {m o k : Nat} {d : Decomposition ℚ}
    (hd : decomposition? m o = some d) (hk : rawCut? m k = some 71) :
    firstPoint d J side k = false ∧ secondStrength? d J side k = none ∧ thirdPoint d side k = false := by
  have checked : ∀ o : Fin 142,
      (stageBook? 0 o).all (noShape · 71) = true ∧
      (stageBook? 1 o).all (noShape · 8) = true ∧
      (stageBook? 2 o).all (noShape · 1) = true := by decide +kernel
  have actual : canonicalTower? rule coarseDir base = some tower := canonical_tower.1
  have readBook : decomposition? m o = stageBook? m o := by simp [decompAtDepth?,actual]
  rw [readBook] at hd
  obtain ⟨⟨horg,_⟩,hlen⟩ := book_bounds hd
  obtain ⟨h0,h1,h2⟩ := checked ⟨o, by omega⟩
  apply noPointsOfNoShape
  rw [stage_coordinates.1] at hk
  rcases locations71 hk with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simpa [hd] using h0
  · simpa [hd] using h1
  · simpa [hd] using h2

end ChanLab.Signal.NT17Reversal
