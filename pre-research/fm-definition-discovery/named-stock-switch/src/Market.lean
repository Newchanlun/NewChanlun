import Origin
namespace Switch
open Joint FundFills
attribute [local irreducible] paths Joint.history hist
def want (q : Nat) (r : Option Permit) (v : Pair Lane) : Pair Lane :=
  ⟨accept q r v.fast,accept q r v.slow⟩
def reverseOld (p : Quotes) (old : Held) : Pair Lane :=
  let init (x : State) : Lane :=
    ⟨⟨old.stock,.oldPair 1104,1105,command x (.reverse (p old.stock))⟩,none,[]⟩
  ⟨init old.state.fast,init old.state.slow⟩
def start (c : ℚ) (r : Option Permit) (aBuy : Nat) : Pair Lane :=
  step 1105 (prices 1105) (depths aBuy 1 0 0) (want 1105 r (reverseOld (prices 1105) (carried .addFast c)))
def actualStart (c : ℚ) (external : Bool) (oldBuy : Nat) : Option (Pair Lane) := do
  let (_,b) ← Verify.fromScreen (hist 1104) (.a,initial false c)
  let r := request b.stock (hist 1105) external
  return step 1105 (prices 1105) (depths oldBuy 1 0 0) (want 1105 r (reverseOld (prices 1105) b))
theorem beginActual (c : ℚ) (flag : Bool) (oldBuy : Nat) :
    actualStart c flag oldBuy=some (start c (if flag then some ad else none) oldBuy) := by
  unfold actualStart;rw [fromFirst]
  change some (step _ _ _ (want _ (request .a (hist 1105) flag) _))=_
  cases flag <;> simp [request,firstPermit.2,start]

def afterSale (c : ℚ) (oldBuy oldSell : Nat) := step 1106 (prices 1106) (depths 2 oldSell 0 0) (start c (some ad) oldBuy)
def afterBuy (c : ℚ) (oldBuy oldSell newBuy : Nat) :=
  step 1107 (prices 1107) (depths 2 2 newBuy 0) (afterSale c oldBuy oldSell)
def complete (s : Stock) (v : Lane) : Prop := v.now.name=s ∧
    v.now.state.book.shares=1 ∧ v.now.state.live=none ∧
    (match v.now.job with | .buyNew _ => True | _ => False)
instance (s : Stock) (v : Lane) : Decidable (complete s v) := by
  unfold complete; cases v.now.job <;> infer_instance
def bothAt (s : Stock) (vs : Pair Lane) := complete s vs.fast ∧ complete s vs.slow
instance (s : Stock) (vs : Pair Lane) : Decidable (bothAt s vs) := by unfold bothAt;infer_instance


#print axioms beginActual
end Switch
