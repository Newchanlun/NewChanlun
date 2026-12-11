import SkipReplay.Uniform

namespace SkipReplay.Example
open SkipReplay

set_option maxRecDepth 6000
set_option maxHeartbeats 800000

def window (sym tin tout buy sell n fee : ℕ) : Slot :=
  ⟨⟨sym,tin,buy,fee,1000,n,true⟩, ⟨tout,sell,fee,1000,true⟩⟩
def double1 := window 0 0 1 100 200 1 0
def double2 := window 0 2 3 100 200 1 0
def doubles := [double1,double2]
def slow := window 0 0 2 10 12 2 1
def fast := window 1 3 4 15 21 3 1
def pair := [slow,fast]
def seed := window 0 0 4 90 120 1 0
def expensive := window 1 5 6 120 220 1 0
def chained := [seed,expensive]

private instance : DecidableEq (Wallet × List (ℕ × ℕ × ℤ × ℕ) × Option ℚ × Option ℚ) :=
  @instDecidableEqProd _ _ instDecidableEqWallet
    (inferInstanceAs (DecidableEq (List (ℕ × ℕ × ℤ × ℕ) × Option ℚ × Option ℚ)))

def readout (π : Policy) (c : ℤ) (s : List Ticket) :
    Wallet × List (ℕ × ℕ × ℤ × ℕ) × Option ℚ × Option ℚ :=
  let r := run π (flat c) s
  (r.1, (closedRows r.2).map (fun f => (f.terms.enter.symbol,f.shares,net f.terms f.shares,duration f.terms)),
    measure .money r.2,measure .priceReturn r.2)

/-- 真实满仓两笔：并未把固定的价格涨幅当作固定的金额。 -/
theorem reinvestment :
    readout full 100 (all doubles) =
      (flat 400,[(0,1,100,1),(0,2,200,1)],some 150,some 1) ∧
    readout full 100 (skipAt 0 doubles) =
      (flat 200,[(0,1,100,1)],some 100,some 1) ∧
    readout full 100 (skipAt 1 doubles) =
      (flat 200,[(0,1,100,1)],some 100,some 1) := by split_ands <;> decide +kernel

/-- 两股、固定手数、双边非零费用，删第零槽可行且比值升，终值却下降。 -/
theorem successful_skip :
    readout fixed 50 (all pair) =
      (flat 68,[(0,2,2,2),(1,3,16,1)], some 6,some (1/5)) ∧
    readout fixed 50 (skipAt 0 pair) =
      (flat 66,[(1,3,16,1)],some 16,some (2/5)) ∧
    (reserve pair,reserve [fast]) = (44,46) := by split_ands <;> decide +kernel

/-- 固定数量并不独自保证其余单可做。第一笔获利虽慢，却是后单的资金来源。 -/
theorem broke_after_skip :
    readout fixed 100 (all chained) =
      (flat 230,[(0,1,30,4),(1,1,100,1)],some 26,some (7/30)) ∧
    (run fixed (flat 100) (skipAt 0 chained)).2 = [.pass,.miss] ∧
    readout fixed 100 (skipAt 0 chained) = (flat 100,[],none,none) ∧
    readout fixed 100 (skipAt 1 chained) =
      (flat 130,[(0,1,30,4)],some (15/2),some (1/12)) ∧
    (reserve chained,reserve [expensive]) = (90,120) := by split_ands <;> decide +kernel

/-- 市场禁止或无法交割的腿不能悄悄当作完整记录；占用中不准接另一笔。 -/
def noExit : Slot := { slow with leave := { slow.leave with depth := 1 } }
theorem failed_exit :
    let r := run fixed (flat 50) (all [noExit,fast])
    r.1 = ⟨29,some ⟨slow.enter,2⟩⟩ ∧ r.2 = [.boughtOnly 2,.busy] ∧
      measure .money r.2 = none := by split_ands <;> decide +kernel

def common := window 0 0 1 10 12 1 0
def lastHigh := window 1 2 3 10 15 1 0
def lastLow := window 1 2 3 10 11 1 0
def wins (ss : List Slot) (k : ℕ) : Bool :=
  match measure .money (run fixed (flat 100) (all ss)).2,
      measure .money (run fixed (flat 100) (skipAt k ss)).2 with
  | some o, some n => decide (o < n)
  | _, _ => false

/-- 两条路径直到第二次开仓仍有同一公开记录；最优跳过的序号相反。 -/
theorem no_uniform_skip (k : ℕ) :
    lastHigh.enter = lastLow.enter ∧
    wins [common,lastHigh] 0 = true ∧ wins [common,lastLow] 1 = true ∧
    (wins [common,lastHigh] k && wins [common,lastLow] k) = false := by
  refine ⟨rfl,by decide +kernel,by decide +kernel,?_⟩
  rcases k with _|k
  · decide +kernel
  rcases k with _|k
  · decide +kernel
  · have same (t : Slot) : skipAt (k+1+1) [common,t] = all [common,t] := by simp [skipAt,all]
    simp only [wins,same]
    cases measure .money (run fixed (flat 100) (all [common,lastHigh])).2 <;> simp

theorem clocks : orderedFrom 0 doubles ∧ orderedFrom 0 pair ∧ orderedFrom 0 chained := by
  simp [orderedFrom,doubles,double1,double2,pair,slow,fast,chained,seed,expensive,window]

#eval readout full 100 (all doubles)
#eval readout full 100 (skipAt 0 doubles)
#eval readout full 100 (skipAt 1 doubles)
#eval readout fixed 50 (all pair)
#eval readout fixed 50 (skipAt 0 pair)
#eval readout fixed 100 (all chained)
#eval readout fixed 100 (skipAt 0 chained)
#eval readout fixed 100 (skipAt 1 chained)
#print axioms exists_strict_drop
#print axioms reserve_iff
#print axioms skip_trace_iff
#print axioms fixed_skip_gain_iff
#print axioms funded_exists_win
#print axioms no_uniform_skip
#print axioms successful_skip
#print axioms reinvestment

end SkipReplay.Example
