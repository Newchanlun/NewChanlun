import Execution
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal FundFills
namespace Fund7a
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- 发起某个操作回合时，既有筹码、全市场的已见行情和资金都不重置；
    depth、拍数和两个切点是变量，不把见证的具体数写入命题。 -/
structure Scenario where
  v : Venue
  choose : Policy
  tape : List FundFills.Tick
  (startTime sellTime buyTime : Nat)
  (depth sellCut buyCut : Nat)
  start : Tape

def Scenario.path (g : Scenario) (n : Nat) := (g.tape.take n).map FundFills.Tick.price
def Scenario.state (g : Scenario) (n : Nat) :=
  (run g.v g.choose g.start ((g.tape.take n).drop g.startTime)).state

/-- 对同一条交易历史在卖、买和整段末端各取同规则同算法的认证分解；
    两次在场可见的信号和最终同一塔上的两读数必须同时成立。 -/
def structureOK (g : Scenario) : Bool := Id.run do
  let some ps := (g.path g.sellTime).getLast? | return false
  let some pb := (g.path g.buyTime).getLast? | return false
  let some s := read g.depth (g.path g.sellTime) | return false
  let some b := read g.depth (g.path g.buyTime) | return false
  let some d := read g.depth (g.path g.tape.length) | return false
  return decide (0 < g.depth ∧ 0 < g.sellCut ∧ g.sellCut < g.buyCut) &&
    s.origin == 0 && b.origin == 0 && d.origin == 0 &&
    s.steps.length == g.sellCut && b.steps.length == g.buyCut &&
    s.steps == d.steps.take g.sellCut && b.steps == d.steps.take g.buyCut &&
    actual (g.path g.sellTime) s && actual (g.path g.buyTime) b && actual (g.path g.tape.length) d &&
    saleOK s g.sellCut ps && backOK s b g.sellCut g.buyCut pb &&
    saleOK d g.sellCut ps && backOK d d g.sellCut g.buyCut pb

def executionOK (g : Scenario) : Bool :=
  let a := g.start.state
  let s := g.state g.sellTime
  let b := g.state g.buyTime
  decide (g.startTime < g.sellTime ∧ g.sellTime < g.buyTime ∧ g.buyTime ≤ g.tape.length) &&
  g.tape.all (fun x => decide (0 < x.price)) && g.start.seen == (g.tape.take g.startTime).reverse &&
  a == beginRound a.book .sell && decide (0 < cf a.book ∧ 0 < a.book.shares) &&
  g.state (g.sellTime-1) == a && decide (0 < s.opened) && s.returned == 0 && s.live.isNone &&
  g.state (g.buyTime-1) == s && b.opened == s.opened && b.returned == b.opened &&
  b.live.isNone && b.book.shares == a.book.shares &&
  b.book.principal == a.book.principal && b.book.withdrawn == a.book.withdrawn

/-- 正股 r3-7a 的三买分支。即便额外要求正式在线震荡卖点、逐段真端价、
    无插入交易及终塔复现，此全称成本不升断言仍是假的。 -/
def PreZeroCostDownR : Prop :=
  ∀ g : Scenario, Valid g.start.state.book → structureOK g = true → executionOK g = true →
    cf (g.state g.buyTime).book ≤ cf g.start.state.book

def case7a : Scenario := ⟨venue,π,ticks prices,21,48,75,1,5,8,seed⟩

theorem exactSignatures : structureOK case7a = true ∧ executionOK case7a = true := by
  constructor <;> decide +kernel

theorem refute_PreZeroCostDownR : ¬ PreZeroCostDownR := by
  intro h
  have hv : Valid case7a.start.state.book := by unfold Valid; decide +kernel
  have hle := h case7a hv exactSignatures.1 exactSignatures.2
  exact (by decide +kernel : ¬ cf (case7a.state case7a.buyTime).book ≤ cf case7a.start.state.book) hle

#print axioms Fund7a.refute_PreZeroCostDownR
#print axioms Fund7a.raw
#print axioms Fund7a.cutRows
#print axioms Fund7a.ledgers
#print axioms Fund7a.boundPrices
#print axioms Fund7a.readings
#print axioms Fund7a.decisions
#print axioms Fund7a.balances
#print axioms Fund7a.fills
#eval prices
#eval ([21,48,75,83] : List Nat).map fun n => (n,(pre n).getLast?,(base (pre n)).items.length,
  (tower (pre n)).val.cuts, (atTime n).map look)
#eval ([21,47,48,74,75,83] : List Nat).map fun n => row (after n)
end Fund7a
