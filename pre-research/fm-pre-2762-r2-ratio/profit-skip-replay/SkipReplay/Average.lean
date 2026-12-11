import SkipReplay.Machine

namespace SkipReplay

inductive UnitOfProfit | money | priceReturn deriving Repr, DecidableEq
structure Row where
  profit : ℚ
  time : ℚ
  deriving Repr, DecidableEq

def project (u : UnitOfProfit) (f : Fill) : Row :=
  ⟨match u with
   | .money => (net f.terms f.shares : ℤ)
   | .priceReturn => (f.terms.leave.price : ℚ)/f.terms.enter.price-1,
   (duration f.terms : ℚ)⟩
def moneySum : List Row → ℚ
  | [] => 0 | x::xs => x.profit + moneySum xs
def timeSum : List Row → ℚ
  | [] => 0 | x::xs => x.time + timeSum xs
def rate (xs : List Row) : Option ℚ :=
  if 0 < timeSum xs then some (moneySum xs / timeSum xs) else none

def measure (u : UnitOfProfit) (marks : List Mark) := rate ((closedRows marks).map (project u))

theorem totals_append (a b : List Row) :
    moneySum (a++b) = moneySum a + moneySum b ∧ timeSum (a++b) = timeSum a + timeSum b := by
  induction a with
  | nil => simp [moneySum,timeSum]
  | cons x xs ih => simp [moneySum,timeSum,ih.1,ih.2,add_assoc]

/-- 在固定成交记录上删去一行；只有其余真正有正占资时间时才比较两个有定义的商。 -/
theorem drop_iff (a b : List Row) (x : Row) (hx : 0 < x.time)
    (hr : 0 < timeSum (a++b)) :
    ∃ old new : ℚ, rate (a++x::b) = some old ∧ rate (a++b) = some new ∧
      (old < new ↔ x.profit / x.time < old) := by
  have pm := (totals_append a b).1
  have tm := (totals_append a b).2
  have pm' : moneySum (a++x::b) = moneySum (a++b) + x.profit := by
    rw [(totals_append a _).1,pm]; simp [moneySum]; ring
  have tm' : timeSum (a++x::b) = timeSum (a++b) + x.time := by
    rw [(totals_append a _).2,tm]; simp [timeSum]; ring
  have both := add_pos hr hx
  refine ⟨(moneySum (a++b)+x.profit)/(timeSum (a++b)+x.time),
    moneySum (a++b)/timeSum (a++b),?_,?_,?_⟩
  · simp [rate,pm',tm',both]
  · simp [rate,hr]
  · rw [div_lt_div_iff₀ both hr,div_lt_div_iff₀ hx both]
    constructor <;> intro v <;> nlinarith only [v]

private theorem nonneg_total (xs : List Row) (pos : ∀ x ∈ xs, 0 < x.time) :
    0 ≤ timeSum xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    exact add_nonneg (pos a (by simp)).le (ih (fun z hz => pos z (by simp [hz])))

private theorem positive_total {xs : List Row} (has : xs ≠ []) (pos : ∀ x ∈ xs, 0 < x.time) :
    0 < timeSum xs := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    exact add_pos_of_pos_of_nonneg (pos a (by simp)) (nonneg_total xs (fun z hz => pos z (by simp [hz])))

private theorem lowerSum (xs : List Row) (r : ℚ) (bound : ∀ z ∈ xs, r*z.time ≤ z.profit) :
    r * timeSum xs ≤ moneySum xs := by
  induction xs with
  | nil => simp [timeSum,moneySum]
  | cons a xs ih =>
    simp only [timeSum,moneySum,mul_add]
    exact add_le_add (bound a (by simp)) (ih fun z hz => bound z (by simp [hz]))

private theorem equalRows (xs : List Row) (r : ℚ) (bound : ∀ z ∈ xs, r*z.time ≤ z.profit)
    (eq : r*timeSum xs = moneySum xs) : ∀ z ∈ xs, r*z.time = z.profit := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := bound a (by simp)
    have hb : ∀ z ∈ xs, r*z.time ≤ z.profit := fun z hz => bound z (by simp [hz])
    have tail := lowerSum xs r hb
    simp only [timeSum,moneySum,mul_add] at eq
    have ea : r*a.time = a.profit := by linarith
    have et : r*timeSum xs = moneySum xs := by linarith
    intro z mem
    rcases List.mem_cons.mp mem with e|e
    · simpa [e] using ea
    · exact ih hb et z e

/-- 两笔以上、各自时长为正、逐笔数值/时长并非全等时，
    有一处严格提高固定记录的比值，而不是一个预知每条路径最差槽的在线策略。 -/
theorem exists_strict_drop (xs : List Row)
    (two : 2 ≤ xs.length) (pos : ∀ x ∈ xs, 0 < x.time)
    (diff : ∃ x ∈ xs, ∃ y ∈ xs, x.profit/x.time ≠ y.profit/y.time) :
    ∃ a x b, xs = a ++ x::b ∧ ∃ old new : ℚ,
      rate xs = some old ∧ rate (a++b) = some new ∧ old < new := by
  have hp := positive_total (xs := xs) (by intro e; simp [e] at two) pos
  let r := moneySum xs / timeSum xs
  have er : r*timeSum xs = moneySum xs := div_mul_cancel₀ _ hp.ne'
  have low : ∃ x ∈ xs, x.profit < r*x.time := by
    by_contra! notLow
    obtain ⟨x,hx,y,hy,dif⟩ := diff
    have allEq := equalRows xs r (fun z hz => notLow z hz) er
    apply dif
    calc
      x.profit / x.time = r := (div_eq_iff (pos x hx).ne').mpr (allEq x hx).symm
      _ = y.profit / y.time := ((div_eq_iff (pos y hy).ne').mpr (allEq y hy).symm).symm
  obtain ⟨x,hx,lo⟩ := low
  obtain ⟨a,b,split⟩ := List.append_of_mem hx
  have hx0 := pos x hx
  have restp := positive_total (xs := a++b) (by
    intro e
    have le := congrArg List.length e
    simp [split] at two
    simp only [List.length_append,List.length_nil] at le
    omega) (fun z hz => pos z (by
      rw [split]
      rcases List.mem_append.mp hz with u|u
      · exact List.mem_append_left _ u
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ u)))
  obtain ⟨old,new,orig,rest,iff⟩ := drop_iff a b x hx0 restp
  have orate : rate xs = some r := by simp [rate,hp,r]
  have same : old = r := by rw [← split,orate] at orig; exact Option.some.inj orig.symm
  exact ⟨a,x,b,split,old,new,split ▸ orig,rest,iff.mpr (same ▸ (div_lt_iff₀ hx0).mpr lo)⟩

end SkipReplay
