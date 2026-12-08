module

public import Chan.Audit.Literal.DynamicsAndAudit
public import Chan.Proxy.Macd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# #2630 B-25：细周期调参不等于粗周期下采样
-/

@[expose] public section

namespace Chan.Audit.Math.Fm84M14

open Chan.Audit.Literal

/-- B-25：两点行情 [0, 1]，周期倍数 2，细档 (3, 4, 3)，粗档 (1, 2, 2)；收盘时柱号不同。 -/
theorem twoPricesDifferentSigns :
    ¬ m14_seriesSignAgree (m14_downsample 2 (m14_macdHistSeries 3 4 3 [0, 1]))
      (m14_macdHistSeries 1 2 2 (m14_downsample 2 [0, 1])) := by decide +kernel

/-- B-25：同一收盘取样在主干首值播种的代理实现也给出细档正柱、粗档零柱。 -/
theorem proxyOnTwoPrices :
    0 < (Chan.Proxy.macdSeq (Chan.Proxy.MacdParams.firstValue 3 4 3 (by decide))
      (fun t => (([0, 1] : List ℚ)[t]?).getD 1) 1).hist ∧
    (Chan.Proxy.macdSeq (Chan.Proxy.MacdParams.firstValue 1 2 2 (by decide))
      (fun t => (((m14_downsample 2 [0, 1]).map (fun (z : Int) => (z : ℚ)))[t]?).getD 1) 0).hist = 0 :=
  by decide +kernel

private def value (a : ExactRat) : ℚ := (a.num : ℚ) / (↑(a.denPred + 1) : ℚ)

private theorem value_int (z : Int) : value (ExactRat.ofInt z) = (z : ℚ) := by
  simp [value, ExactRat.ofInt]

private theorem value_sub (a b : ExactRat) :
    value (a.sub b) = value a - value b := by
  have ha : 0 < a.denPred + 1 := by omega
  have hb : 0 < b.denPred + 1 := by omega
  have hab : 1 ≤ (a.denPred + 1) * (b.denPred + 1) := Nat.mul_pos ha hb
  unfold value
  change (↑(a.num * Int.ofNat (b.denPred+1) - b.num * Int.ofNat (a.denPred+1)) : ℚ) /
    ↑((a.denPred+1)*(b.denPred+1)-1+1) =
      ↑a.num / ↑(a.denPred+1) - ↑b.num / ↑(b.denPred+1)
  rw [Nat.sub_add_cancel hab]
  simp only [Int.cast_sub, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_add,
    Int.cast_one, Int.cast_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have ha' : (↑a.denPred + 1 : ℚ) ≠ 0 := by positivity
  have hb' : (↑b.denPred + 1 : ℚ) ≠ 0 := by positivity
  field_simp

private def step (n : Nat) (p x : ℚ) : ℚ :=
  (2 * x + ((n : ℚ) - 1) * p) / ((n : ℚ) + 1)

private theorem value_step (n : Nat) (hn : 1 ≤ n) (p x : ExactRat) :
    value (m14_emaStep n p x) = step n (value p) (value x) := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : 0 < n+1 := by omega
  have hp : 0 < p.denPred + 1 := by omega
  have hx : 0 < x.denPred + 1 := by omega
  have hmul : 1 ≤ (n+1) * (p.denPred+1) * (x.denPred+1) :=
    Nat.mul_pos (Nat.mul_pos hn1 hp) hx
  unfold m14_emaStep
  rw [ite_eq_right hn0]
  unfold value step
  change (↑((2*x.num)*Int.ofNat (p.denPred+1) +
    Int.ofNat (n-1)*p.num*Int.ofNat (x.denPred+1)) : ℚ) /
    ↑((n+1)*(p.denPred+1)*(x.denPred+1)-1+1) = _
  rw [Nat.sub_add_cancel hmul]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.ofNat_eq_natCast,
    Int.cast_natCast, Int.cast_sub, Int.cast_one, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hn,
    Nat.cast_one]
  have hn' : (↑n + 1 : ℚ) ≠ 0 := by positivity
  have hp' : (↑p.denPred + 1 : ℚ) ≠ 0 := by positivity
  have hx' : (↑x.denPred + 1 : ℚ) ≠ 0 := by positivity
  field_simp

private def run (n : Nat) (p : ℚ) : List ℚ → List ℚ
  | [] => []
  | x :: xs => let q := step n p x; q :: run n q xs

private theorem values_run (n : Nat) (hn : 1 ≤ n) (xs : List ExactRat) (p : ExactRat) :
    (m14_emaLoop n p xs).map value = run n (value p) (xs.map value) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [m14_emaLoop, List.map_cons, run, ih, value_step n hn]

private def ema (n : Nat) : List ℚ → List ℚ
  | [] => []
  | x :: xs => x :: run n x xs

private theorem values_ema (n : Nat) (hn : 1 ≤ n) (xs : List ExactRat) :
    (m14_emaSeries n xs).map value = ema n (xs.map value) := by
  cases xs with
  | nil => rfl
  | cons x xs => simp only [m14_emaSeries, List.map_cons, ema, values_run n hn]

private theorem values_sub (xs ys : List ExactRat) :
    (m14_zipSub xs ys).map value = List.zipWith (· - ·) (xs.map value) (ys.map value) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [m14_zipSub, List.map_cons, List.zipWith, ih, value_sub]

private def pulse (n : Nat) (x : ℚ) := List.replicate n 0 ++ [x]

private theorem run_pulse (n m : Nat) (x : ℚ) :
    run n 0 (pulse m x) = pulse m (step n 0 x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hzero : step n 0 0 = 0 := by simp [step]
    simpa only [pulse, List.replicate_succ, List.cons_append, run, hzero] using
      congrArg (List.cons (0 : ℚ)) ih

private theorem ema_pulse (n m : Nat) (x : ℚ) :
    ema n (pulse (m+1) x) = pulse (m+1) (step n 0 x) := by
  simpa only [pulse, List.replicate_succ, List.cons_append, ema] using
    congrArg (List.cons (0 : ℚ)) (run_pulse n m x)

private theorem zip_pulse (m : Nat) (a b : ℚ) :
    List.zipWith (· - ·) (pulse m a) (pulse m b) = pulse m (a-b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simpa only [pulse, List.replicate_succ, List.cons_append, List.zipWith, sub_self] using
      congrArg (List.cons (0 : ℚ)) ih

private theorem sample_pulse {A : Type} (m s : Nat) (a b : A) :
    m14_downsampleLoop (s+m) s (List.replicate m a ++ [b]) = [b] := by
  induction m generalizing s with
  | zero => simp [m14_downsampleLoop]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, m14_downsampleLoop]
    have hne : s ≠ s+(m+1) := by omega
    rw [ite_eq_right hne]
    have hidx : s+(m+1) = s+1+m := by omega
    rw [hidx]
    exact ih (s+1)

private theorem sample_map {A B : Type} (f : A → B) (k s : Nat) (xs : List A) :
    (m14_downsampleLoop k s xs).map f = m14_downsampleLoop k s (xs.map f) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [m14_downsampleLoop, List.map_cons]
    split <;> simp [ih]

private theorem impulseDisagrees (m f g d : Nat) (hf : 1 ≤ f) (hfg : f < g) (hd : 1 < d)
    (F G D : Nat) :
    let ps : List Int := List.replicate (m+1) 0 ++ [1]
    ¬ m14_seriesSignAgree
      (m14_downsample (m+2) (m14_macdHistSeries f g d ps))
      (m14_macdHistSeries F G D (m14_downsample (m+2) ps)) := by
  intro ps agree
  have hg : 1 ≤ g := by omega
  have hd1 : 1 ≤ d := by omega
  have hsum : m+2 = 1+(m+1) := by omega
  have hz : m+2 ≠ 0 := by omega
  have hsample : m14_downsample (m+2) ps = [1] := by
    rw [m14_downsample, ite_eq_right hz, hsum]
    exact sample_pulse (m+1) 1 0 1
  have hprices : (ps.map ExactRat.ofInt).map value = pulse (m+1) 1 := by
    simp [ps, pulse, value_int]
  let q := step f 0 1 - step g 0 1
  let out := q - step d 0 q
  have hfine : (m14_macdHistSeries f g d ps).map value = pulse (m+1) out := by
    simp only [m14_macdHistSeries, values_sub, values_ema f hf, values_ema g hg,
      values_ema d hd1, hprices, ema_pulse, zip_pulse, q, out]
  have hlast : (m14_downsample (m+2) (m14_macdHistSeries f g d ps)).map value = [out] := by
    rw [m14_downsample, ite_eq_right hz, sample_map, hfine, hsum]
    exact sample_pulse (m+1) 1 0 out
  have hq : 0 < q := by
    have hden : (f : ℚ) + 1 < (g : ℚ) + 1 := by exact_mod_cast Nat.add_lt_add_right hfg 1
    have hfpos : 0 < (f : ℚ) + 1 := by positivity
    simpa [q, step, sub_pos] using
      (div_lt_div_of_pos_left (show (0 : ℚ) < 2 by decide) hfpos hden)
  have hout : 0 < out := by
    have hden : (2 : ℚ) < (d : ℚ) + 1 := by exact_mod_cast Nat.succ_lt_succ hd
    have hpos : 0 < (d : ℚ) + 1 := by positivity
    have hmul : (d : ℚ) + 1 > 2 := hden
    have hnz : 0 < q * ((d : ℚ) + 1 - 2) := mul_pos hq (sub_pos.mpr hmul)
    change 0 < q - step d 0 q
    rw [step, mul_zero, add_zero, sub_pos, div_lt_iff₀ hpos]
    nlinarith only [hnz]
  rw [hsample] at agree
  change m14_seriesSignAgree _ [ExactRat.ofInt 0] at agree
  generalize he : m14_downsample (m+2) (m14_macdHistSeries f g d ps) = ys at agree hlast
  cases ys with
  | nil => simp at hlast
  | cons y ys =>
    have hval : value y = out := (List.cons.inj hlast).1
    have hy : 0 < y.num := by
      have hpos : 0 < value y := hval ▸ hout
      have hden : (0 : ℚ) < ↑y.denPred + 1 := by positivity
      rw [value, Nat.cast_add, Nat.cast_one] at hpos
      exact_mod_cast (div_pos_iff_of_pos_right hden).mp hpos
    have hlt : ExactRat.lt (ExactRat.ofInt 0) y := by
      simpa [ExactRat.lt, ExactRat.ofInt] using hy
    exact (by decide : ¬ ExactRat.lt (ExactRat.ofInt 0) (ExactRat.ofInt 0))
      (agree.1.1.mp hlt)

/-- B-25：对所有合法粗档及细档，末点脉冲使粗档首柱为零、细档对应柱严格为正。 -/
theorem refutePointwiseSignEquiv (k fast slow sig : Nat)
    (hk : 2 ≤ k) (hf : 1 ≤ fast) (hfs : fast < slow) (hs : 1 < sig) :
    ¬ m14_pointwiseSignEquivStrengthenedProposal k fast slow sig := by
  intro h
  obtain ⟨f,g,d,hf',_,hfg,hd,_,same⟩ := h hk hf hfs hs
  let m := k-2
  have hm : k = m+2 := by omega
  have hff : 1 ≤ f := by omega
  rw [hm] at same
  exact impulseDisagrees m f g d hff hfg hd fast slow sig
    (same (List.replicate (m+1) 0 ++ [1]))

end Chan.Audit.Math.Fm84M14
