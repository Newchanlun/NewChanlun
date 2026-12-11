import Delivery

open Chan.Defs.Limits Joint
namespace Regroup

/-- 固定每股自己的报价；只是把西的第二个槽给丁、东的第二个槽给乙。 -/
def toName : Stock → Stock | .b => .d | .d => .b | s => s
theorem names (s : Stock) : toName (toName s)=s := by cases s <;> rfl

def groupPrice (z : Bool) (s : Sector) (j : Nat) : ℚ :=
  match s with
  | .west => (leaf z .a j+leaf z .d j)/2
  | .east => (leaf z .c j+leaf z .b j)/2

def prices (z : Bool) : Node → Tape
  | .root => fun j => (groupPrice z .west j+groupPrice z .east j)/2
  | .group s => groupPrice z s
  | .single slot => leaf z (toName slot)

theorem stock_unchanged (z : Bool) (s : Stock) :
    prices z (.single (toName s))=tape z (.single s) := by simp [prices,tape,names]

theorem both_equal_root (z : Bool) (s : Sector) : prices z (.group s)=tape z .root := by
  funext j
  rw [compilePrice]
  cases s <;> simp [prices,groupPrice,leaf,shift] <;> ring

theorem index_unchanged (z : Bool) : prices z .root=tape z .root := by
  funext j
  change (prices z (.group .west) j+prices z (.group .east) j)/2=_
  rw [both_equal_root,both_equal_root];ring

def market (z : Bool) (q : Nat) : History := fun n => prefixOf (prices z n) q

theorem clock_preserved (z : Bool) (n : Node) :
    (¬Saved (prices z n) 1103 1 1 ∧ Saved (prices z n) 1104 1 1) ∧
    (¬Saved (prices z n) 1103 0 51 ∧ Saved (prices z n) 1104 0 51) := by
  cases n with
  | root => rw [index_unchanged]; exact levelsArrive z .root
  | group s => rw [both_equal_root]; exact levelsArrive z .root
  | single s => exact levelsArrive z (.single (toName s))

private theorem ratio_one (z : Bool) (q j : Nat) (hj : j<q) (s : Sector) :
    (market z q (.group s))[j]!/(market z q .root)[j]! = 1 := by
  simp [market,both_equal_root,index_unchanged,prefixOf,getElem!_pos,hj,ne_of_gt (positive z .root j)]

theorem no_eligible (z : Bool) (q : Nat) (s : Stock) : ¬EligibleH (market z q) s := by
  intro h
  have len : ((market z q) .root).length=q := by simp [market,prefixOf]
  simp only [EligibleH,len] at h
  have hq:=h.1
  have earlier:=ratio_one z q (q-2) (by omega) (sector s)
  have later:=ratio_one z q (q-1) (by omega) (sector s)
  have rising:=h.2.2.2.2.2.1
  rw [earlier,later] at rising
  exact lt_irrefl _ rising

/-- 将旧固定四槽筛选器的返回槽位映回实际股票名，任意拍都选不出来。 -/
theorem no_path (z : Bool) (q : Nat) : paths (market z q)=[] := by
  simp [paths,no_eligible]
theorem no_named_path (z : Bool) (q : Nat) : (paths (market z q)).map toName=[] := by simp [no_path]

theorem payoff_gate (z : Bool) (π : Rule) (s : Stock) (b : Pair FundFills.Book) :
    dispatch π (market z 1104) (toName s) b=none := by simp [dispatch,no_path]

theorem joint_counterexample (z : Bool) :
    paths (history z 1104)=[.a] ∧
    (dispatch rhythm (history z 1104) .a (initial z 142)).map Prod.fst=some .rejectLotUseStock ∧
    (paths (market z 1104)).map toName=[] ∧
    dispatch rhythm (market z 1104) .a (initial z 142)=none := by
  refine ⟨onlyPath z,?_,no_named_path z _,payoff_gate z rhythm .a _⟩
  rw [dispatchWhen rhythm _ _ _ (onlyPath z) ((lastQuote z _ 1103).trans (congrArg some (quote1 z))) (rhythmAt z _)]
  rfl
#print axioms stock_unchanged
#print axioms index_unchanged
#print axioms clock_preserved
#print axioms joint_counterexample
end Regroup
