import Chan.Proxy.Macd

namespace K0AndDerivationCheck
open Chan.Proxy

def coarseClose (k : Nat) (price : Nat → ℚ) : Nat → ℚ :=
  fun m => price (k * m + (k - 1))

def fineZero : Nat → ℚ :=
  fun _ => 0

def fineLeadPulse (k : Nat) : Nat → ℚ :=
  fun t => if t < k - 1 then 1 else 0

private lemma ofPeriod_seed (n : ℕ+) (s : EmaSeed) : (EmaParams.ofPeriod n s).seed = s := rfl

private lemma mix_self (a c : ℚ) : (1 - a) * c + a * c = c := by
  rw [← add_mul, sub_add_cancel, one_mul]

private lemma macd_const_eq_zero (fast slow sig : ℕ+) (hOrder : fast < slow) (c : ℚ) (t : ℕ) :
    macdSeq (MacdParams.firstValue fast slow sig hOrder) (fun _ => c) t = ⟨0, 0, 0⟩ := by
  unfold macdSeq MacdParams.firstValue
  dsimp only [EmaParams.init, ofPeriod_seed]
  rw [sub_self]
  have hrec : ∀ n : ℕ,
      Nat.rec (motive := fun _ => ℚ × ℚ × ℚ) (c, c, 0)
        (fun _ state =>
          let pf := EmaParams.ofPeriod fast .firstValue
          let ps := EmaParams.ofPeriod slow .firstValue
          let pd := EmaParams.ofPeriod sig .firstValue
          let f := (1 - pf.alpha) * state.1 + pf.alpha * c
          let s := (1 - ps.alpha) * state.2.1 + ps.alpha * c
          (f, s, (1 - pd.alpha) * state.2.2 + pd.alpha * (f - s))) n = (c, c, 0) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only
      rw [ih]
      simp only [mix_self, sub_self, mul_zero, add_zero]
  rw [hrec t]
  simp

theorem k0_counterexample (fast slow sig : ℕ+) (hOrder : fast < slow) :
    ∃ q : MacdParams, ∀ price : ℕ → ℚ, ∀ m : ℕ,
      macdSeq (MacdParams.firstValue fast slow sig hOrder) price (0 * m + (0 - 1)) =
        macdSeq q (coarseClose 0 price) m := by
  refine ⟨MacdParams.firstValue fast slow sig hOrder, fun price m => ?_⟩
  have hcc : coarseClose 0 price = fun _ => price 0 := by
    funext n
    simp [coarseClose]
  rw [hcc, macd_const_eq_zero fast slow sig hOrder (price 0) m]
  unfold macdSeq MacdParams.firstValue
  simp [EmaParams.init, ofPeriod_seed]

theorem derive_appended
    (h1 : ∀ k, 2 ≤ k → ∀ m, coarseClose k fineZero m = coarseClose k (fineLeadPulse k) m)
    (h2 : ∀ k, 2 ≤ k → ∀ (fast slow sig : ℕ+) (hOrder : fast < slow),
      let p := MacdParams.firstValue fast slow sig hOrder
      (macdSeq p fineZero (k - 1)).dif = 0 ∧ (macdSeq p (fineLeadPulse k) (k - 1)).dif < 0)
    (k : Nat) (hk : 2 ≤ k) (fast slow sig : ℕ+) (hOrder : fast < slow) (q : MacdParams) :
    ¬ ∀ price : ℕ → ℚ, ∀ m : ℕ,
      macdSeq (MacdParams.firstValue fast slow sig hOrder) price (k * m + (k - 1)) =
        macdSeq q (coarseClose k price) m := by
  intro hall
  have hcc : coarseClose k fineZero = coarseClose k (fineLeadPulse k) :=
    funext (h1 k hk)
  have heq0 := hall fineZero 0
  have heq1 := hall (fineLeadPulse k) 0
  simp only [Nat.mul_zero, Nat.zero_add] at heq0 heq1
  have hsame : macdSeq (MacdParams.firstValue fast slow sig hOrder) fineZero (k - 1) =
      macdSeq (MacdParams.firstValue fast slow sig hOrder) (fineLeadPulse k) (k - 1) := by
    rw [heq0, heq1, hcc]
  have hdif : (macdSeq (MacdParams.firstValue fast slow sig hOrder) fineZero (k - 1)).dif =
      (macdSeq (MacdParams.firstValue fast slow sig hOrder) (fineLeadPulse k) (k - 1)).dif :=
    congrArg MacdPoint.dif hsame
  obtain ⟨hz, hlt⟩ := h2 k hk fast slow sig hOrder
  rw [hz] at hdif
  rw [← hdif] at hlt
  exact lt_irrefl 0 hlt

end K0AndDerivationCheck
