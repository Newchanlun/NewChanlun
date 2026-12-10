import Chan.Defs.Base.Pen
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
namespace R2.XsecPens
set_option maxRecDepth 12000
abbrev J := Fin 8
abbrev T := Fin 8
abbrev Tape := J → T → ℕ
abbrev OHLC := ℕ × ℕ × ℕ × ℕ
def vec8 {α : Type} (v0 v1 v2 v3 v4 v5 v6 v7 : α) (i : Fin 8) : α :=
  match i.val with
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | 6 => v6 | _ => v7
def pulse : J → ℕ := vec8 98 97 98 99 100 101 102 101
def bump (j : Nat) := 2*(j%2)
def stockA (j:J) : T → ℕ := fun t =>
  2*(j.val+vec8 100 120 80 110 90 100 100 101 t)
def stockB (mirror : Bool) (j:J) : T → ℕ := fun t =>
  let u := pulse j
  let v := 200-u
  let (a,b) := if mirror then (v,u) else (u,v)
  vec8 (100+bump j.val) 80 120 a a b b (99+bump (j.val+1)) t - j.val
/-- 八次报价的均衡折叠。下面的 bounds 证明覆盖每个同步时刻。 -/
def fold8 (op : ℕ → ℕ → ℕ) (x : T → ℕ) : ℕ :=
  op (op (op (x 0) (x 1)) (op (x 2) (x 3))) (op (op (x 4) (x 5)) (op (x 6) (x 7)))
theorem bounds (x : T → ℕ) (t : T) : fold8 min x ≤ x t ∧ x t ≤ fold8 max x := by
  change Fin 8 at t
  fin_cases t <;> simp [fold8, min_le_iff, le_max_iff]
def ohlc (x:T→ℕ) : OHLC := (x 0, fold8 max x, fold8 min x, x 7)
def series (x:Tape) : List OHLC := List.ofFn fun j => ohlc (x j)
def quoteRange (x:T→ℕ) : Bar ℕ := ⟨fold8 min x, fold8 max x, (bounds x 0).1.trans (bounds x 0).2⟩
def ranges (x:Tape) : List (Bar ℕ) := List.ofFn fun j => quoteRange (x j)
def basket (a b:Tape) : Tape := fun j t => 1*a j t + 2*b j t
def idx (v : Bool) := basket stockA (stockB v)
def pens (x:Tape) (r : PenRule := newPenRule) (pol : InitIncludePolicy := ⟨.up⟩) :=
   parsePens r (klineNormalize pol (ranges x))
def shape {P : Type} [LinearOrder P] (ps : List (Pen P)) :=
  ps.map (fun p => (p.dir, p.source.first, p.source.last))
def sig (v : Bool) := shape (pens (idx v))
def levels (v : Bool) := (ranges (idx v)).map fun b => (b.lo,b.hi)
def swapOrder : T→T := vec8 0 1 2 5 6 3 4 7
theorem marginalTiming : (∀ j t, stockB true j t = stockB false j (swapOrder t)) ∧
    (∀ t, swapOrder (swapOrder t) = t) ∧ series (stockB false) = series (stockB true) ∧
    ranges (stockB false) = ranges (stockB true) := by decide +kernel
theorem realJoins : (∀ v : Bool, ∀ j t, 0 < stockB v j t ∧ 0 < stockA j t) ∧
    (∀ i : Fin 7, stockA i.castSucc 7 = stockA i.succ 0 ∧
     ∀ v : Bool, stockB v i.castSucc 7 = stockB v i.succ 0) ∧
    (∀ v : Bool, ∀ j, idx v j 0 ≠ idx v j 7) := by decide +kernel
def strictRows (x : Tape) : Bool := (ranges x).zip (ranges x).tail |>.all fun (a,b) => !hasInclusion a b
theorem noInclusions :
    strictRows stockA = true ∧ (∀ v : Bool, strictRows (stockB v) = true ∧ strictRows (idx v) = true) := by decide +kernel
theorem measured :
  levels false = [(376,416),(374,414),(376,416),(378,418),(380,420),(382,422),(384,424),(382,422)] ∧
  levels true  = [(384,424),(386,426),(384,424),(382,422),(380,420),(378,418),(376,416),(378,418)] := by decide +kernel
theorem opposingPens :
    sig false = [(.up,1,6)] ∧ sig true = [(.down,1,6)] ∧
    shape (pens stockA) = [] ∧ (∀ v : Bool, shape (pens (stockB v)) = []) := by decide +kernel
/-- 两票自己的最高、最低时刻也不泄露两种世界；B 的普通中间报价则有异序。 -/
theorem extremeTimes : (∀ j t, (stockA j t = fold8 max (stockA j) ↔ t = 1) ∧
    (stockA j t = fold8 min (stockA j) ↔ t = 2)) ∧
    (∀ v : Bool, ∀ j t, (stockB v j t = fold8 max (stockB v j) ↔ t = 2) ∧
     (stockB v j t = fold8 min (stockB v j) ↔ t = 1)) ∧
    stockB false 0 3 < stockB false 0 5 ∧ stockB true 0 5 < stockB true 0 3 := by decide +kernel

def details (ps : List (Pen ℕ)) :=
  ps.map fun p => (p.dir, p.source.first, p.source.last, p.start.pivot.extreme, p.stop.pivot.extreme)
def fields (r : PenRule) (v : Bool) := details (pens (idx v) r)
def rules : List PenRule := [oldPenRule, newPenRule, sixBarPenRule,
     disjointFractalPenRule oldPenRule, disjointFractalPenRule newPenRule, disjointFractalPenRule sixBarPenRule]
/-- 兼核主线的旧笔、新笔、六根及各自要求分型区间上移/下移的三个变体。 -/
theorem endpointPrices : rules.all (fun r =>
    fields r false == [(.up,1,6,374,424)] && fields r true == [(.down,1,6,426,376)]) = true := by decide +kernel

theorem noOHLCtoIndexPens :
    ¬∃ G : List OHLC → List OHLC → List (Dir × ℕ × ℕ), ∀ a b : Tape,
      (∀ j t, 0 < a j t ∧ 0 < b j t) →
      G (series a) (series b) = shape (pens (basket a b)) := by
  rintro ⟨G,h⟩
  have hp (v : Bool) : ∀ j t, 0 < stockA j t ∧ 0 < stockB v j t :=
    fun j t => ⟨(realJoins.1 v j t).2, (realJoins.1 v j t).1⟩
  have bad : sig false = sig true :=
    (h stockA (stockB false) (hp false)).symm.trans
      ((congrArg (G (series stockA)) marginalTiming.2.2.1).trans (h stockA (stockB true) (hp true)))
  rw [opposingPens.1,opposingPens.2.1] at bad
  contradiction
#print axioms marginalTiming
#print axioms realJoins
#print axioms noInclusions
#print axioms measured
#print axioms opposingPens
#print axioms extremeTimes
#print axioms endpointPrices
#print axioms noOHLCtoIndexPens
end R2.XsecPens
