import NT17

namespace NT17
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal
open Chan.Defs.Dynamics ChanLab.Signal ChanLab.Tower
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- 与 ofTowerStage? 源码相同的分支：顶层也是合法层，只有更深层才返回 none。 -/
theorem coord_eq_selected {r : BlockRule} {c : CoarseDirPolicy} {b : AltSeq ℚ}
    (tower : LevelTower r c b) (m k : Nat) : coordAt tower m k =
    (tower.stages?.bind fun (ls,top) =>
      (if m == ls.length then some (top,[0]) else ls[m]?).bind (fun x => x.1.raw[k]?)) := by
  unfold coordAt rawRows
  cases hs : tower.stages? with
  | none => simp
  | some data =>
    rcases data with ⟨ls,top⟩
    simp only [Option.bind_some]
    by_cases h : m < ls.length
    · have hn : ¬ m = ls.length := by omega
      simp [hn, List.getElem?_append_left (by simpa using h : m < (ls.map (fun x => x.1.raw)).length),
        List.getElem?_eq_getElem h]
    · by_cases he : m = ls.length
      · subst m; simp
      · have hbound : (ls.map (fun x => x.1.raw) ++ [top.raw]).length ≤ m := by simp; omega
        simp [he, List.getElem?_eq_none (by omega : ls.length ≤ m), List.getElem?_eq_none hbound]

def anySignalAt (J : StrengthJudge ℚ) (p : Nat) : Prop :=
  ∃ (m : Nat) (side : Dir) (o : Nat) (d : Decomposition ℚ) (k : Nat),
    dec m o = some d ∧ coordAt t m k = some p ∧
    (firstPoint d J side k = true ∨ (secondStrength? d J side k).isSome = true ∨ thirdPoint d side k = true)

theorem invisible (J : StrengthJudge ℚ) : ¬ anySignalAt J 8 := by
  rintro ⟨m,s,o,d,k,hd,hk,hs⟩
  obtain ⟨h1,h2,h3⟩ := noSignal J s hd hk
  simp [h1,h2,h3] at hs

def riseFall (J : StrengthJudge ℚ) (endRaw : Nat) : Prop :=
  ∀ (n o : Nat) (d : Decomposition ℚ), dec n o = some d →
    ∀ b ∈ d.ledger.completed,
    (classifyTrend b = some .uptrend ∨ classifyTrend b = some .downtrend) →
    ∀ p, (coordAt t n b.first = some p ∨ coordAt t n b.stop = some p) →
      p ≠ 0 → p < endRaw → anySignalAt J p

/-- 对未定义的 confirmedEnd 不加公理。任一在此输入上大于 8 的底层确认界都被同一实返块反驳。 -/
theorem refutes (J : StrengthJudge ℚ) (endRaw : Nat) (after : 8 < endRaw) : ¬ riseFall J endRaw := by
  intro purported
  apply invisible J
  have hb : b0 ∈ d0.ledger.completed := List.head_mem hasBlocks
  have hdown := blockRead.2.2.2.1
  have hk : coordAt t 0 b0.stop = some 8 := by rw [blockRead.2.2.1]; decide +kernel
  exact purported 0 0 d0 observed b0 hb (Or.inr hdown) 8 (Or.inr hk) (by decide) after

/-- 指定已确认行的真实末界，直接消费 divJudge、实际历史和三类点。 -/
theorem NT17_counterexample (recipe : ForceRecipe) (mode : ForceCompareMode) :
    canonicalTower? R dir base = some t ∧ ValidDecomp t = true ∧ IsCanonical t = true ∧
    (confirmedRow R 0 base.items).getLast? = some 16 ∧
    8 ∈ confirmedRow R 0 base.items ∧ 0 < 8 ∧ 8 < 16 ∧
    dec 0 0 = some d0 ∧ b0 ∈ d0.ledger.completed ∧ classifyTrend b0 = some .downtrend ∧
    coordAt t 0 b0.stop = some 8 ∧ ¬ riseFall (divJudge recipe mode history) 16 :=
  ⟨actualTower,validCanonical.1,validCanonical.2,by rw [confirmations.1]; rfl,
    by rw [confirmations.1]; decide, by decide, by decide, observed, List.head_mem hasBlocks,
    blockRead.2.2.2.1, by rw [blockRead.2.2.1]; decide +kernel, refutes _ _ (by decide)⟩

#print axioms rawTrace
#print axioms ticks
#print axioms laterTrend
#print axioms blockRead
#print axioms ruleRead
#print axioms confirmations
#print axioms coord_eq_selected
#print axioms noHigher
#print axioms observedIndexing
#print axioms noSignal
#print axioms refutes
#print axioms NT17_counterexample
end NT17
