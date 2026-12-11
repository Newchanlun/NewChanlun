import Continuation
import Descent
import LotGate
open Chan.Defs.Limits R2.AllDepth
namespace Joint
attribute [local irreducible] R2.AllDepth.readHistory history
open FundFills
def freshBlock (h : List ℚ) (k i : Nat) : Bool :=
  decide (i<(readHistory h k).length ∧ ¬i<(readHistory h.dropLast k).length)
-- 依两本真发布账分别给目标；快重在本约定的细层块新发时加一，慢重在粗层块新发时减一。
-- 这个联合调仓只在两腿均到时开，下一拍是否还选得到原股不改变原债。
def instructions (h : History) (s : Stock) : Pair (Option Side) :=
  ⟨if freshBlock (h (.single s)) 0 51 then some .buy else none,
   if freshBlock (h (.single s)) 1 1 then some .sell else none⟩
def asMove : Pair (Option Side) → Move
  | ⟨some .buy,some .sell⟩ => .addFast | _ => .stay
def rhythm : Rule := fun h _ => asMove (instructions h .a)
theorem prev (z : Bool) (n : Node) (j : Nat) :
    (history z (j+1) n).dropLast=history z j n := by
  unfold history prefixOf;rw [List.ofFn_succ'];simp
theorem instructionsAt (z : Bool) :
    instructions (history z 1104) .a=⟨some .buy,some .sell⟩ := by
  have freshEq (x : Joint.Tape) (j k i : Nat) : freshBlock (prefixOf x (j+1)) k i=true ↔
      (Saved x (j+1) k i ∧ ¬Saved x j k i) := by
    have short : (prefixOf x (j+1)).dropLast=prefixOf x j := by
      unfold prefixOf;rw [List.ofFn_succ'];simp
    simp only [freshBlock,short,decide_eq_true_eq,Saved]
  have both:=levelsArrive z (.single .a)
  have now (k i : Nat) (hh : ¬Saved (tape z (.single .a)) 1103 k i ∧ Saved (tape z (.single .a)) 1104 k i) :
      freshBlock (history z 1104 (.single .a)) k i=true := by
    unfold history;exact (freshEq _ 1103 k i).2 ⟨hh.2,hh.1⟩
  simp only [instructions,now 0 51 both.2,now 1 1 both.1,ite_true]

theorem rhythmAt (z : Bool) (b : Pair Book) : rhythm (history z 1104) b=.addFast :=
  congrArg asMove (instructionsAt z)
theorem score (c : ℚ) : chosen rhythm c=.addFast := rhythmAt false _
theorem dispatchWhen (π : Rule) (h : History) (s : Stock) (b : Pair Book)
    {p : ℚ} {m : Move} (ps : paths h=[s]) (quote : (h (.single s)).getLast?=some p) (cmd : π h b=m) :
    dispatch π h s b=some (receipt m,⟨s,entry m b p⟩) := by simp [dispatch,ps,quote,cmd]
theorem followWhen (h : History) (s : Stock) (x : Pair FundFills.State) {p : ℚ}
    (quote : (h (.single s)).getLast?=some p) :
    follow h ⟨s,x⟩=some ⟨s,unwind x p⟩ := by simp [follow,quote]

def liveDesk (z : Bool) : Option (InstrumentReceipt × Held) :=
  (dispatch rhythm (history z 1104) .a (initial z 142)).bind
    (fun (r,b)=>(follow (history z 1105) b).map (fun b'=>(r,b')))
theorem consumer (z : Bool) :
    paths (history z 1104)=[.a] ∧
    paths (history z 1105)=[if z then .a else .d] ∧
    (liveDesk z).map (fun (r,b)=>(r,b.stock,rows b)) =
    some (.rejectLotUseStock,.a,((if z then 153 else 147,1,1,1,none),(if z then 139 else 145,1,1,1,none))) := by
  refine ⟨onlyPath z,nextPaths z,?_⟩
  have p : (history z 1104 (.single .a)).getLast?=some 142 :=
    (lastQuote z _ 1103).trans (congrArg some (quote1 z))
  have last : (history z 1105 (.single .a)).getLast?=some (forkPrice z) :=
    (lastQuote z _ 1104).trans (congrArg some (quote2 z))
  have hit := dispatchWhen rhythm _ .a (initial z 142) (onlyPath z) p (rhythmAt z _)
  unfold liveDesk
  rw [hit]
  simp only [Option.bind_some]
  rw [followWhen _ _ _ last]
  change some (receipt .addFast,Stock.a,rows ⟨.a,unwind (entry .addFast (initial z 142) 142) (forkPrice z)⟩)=_
  rw [initial,quote0]
  have f:=closeRead z
  rw [finalActual] at f
  exact congrArg (Option.map (fun x => (InstrumentReceipt.rejectLotUseStock,Stock.a,x))) f

theorem advanceValue (b : Held) (p : ℚ) (k : Pair Command) :
    value p (advance b p k).state.fast.book=value p b.state.fast.book := by
  exact (settleValue _ _ _).trans (congrArg (value p) (command_book ..))
attribute [local irreducible] play target advance carried
theorem noArbitraryLast :
    ¬∃ (π : Rule) (σ : Later), ∀ z, ∃ b, play π σ z 142=some b ∧ target b.state := by
  intro witness
  obtain ⟨m,h⟩:=(twoStage 142 (fun _ b=>target b.state)).mp witness
  let b:=carried m 142
  have e : value 142 b.state.fast.book=150+142 := by dsimp only [b]; cases m <;> unfold carried <;> decide +kernel
  have leafBound (z : Bool) : 153+forkPrice z≤value (forkPrice z) b.state.fast.book := by
    obtain ⟨k,hk⟩:=h z
    change target (advance b (forkPrice z) k).state at hk
    unfold target at hk
    obtain ⟨sh,_,_,_,cash⟩:=hk
    rw [←advanceValue b (forkPrice z) k,value,sh]
    simpa using cash
  apply noGuaranteedGain (C:=b.state.fast.book.cash) (N:=(b.state.fast.book.shares:ℚ))
  · rw [mul_comm (142:ℚ)];exact e
  · constructor
    · rw [mul_comm (145:ℚ)];exact leafBound true
    · rw [mul_comm (139:ℚ)];exact leafBound false

#print axioms consumer
#print axioms noArbitraryLast
end Joint
