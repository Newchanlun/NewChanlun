import Criterion
open Joint FundFills
namespace Switch
-- past 既有旧回合只读快照，也有腾空归档。只有实际转出的旧证券账结转累计成本。
def pastCost : List Slice → ℚ
  | []=>0
  | x::xs=>(match x.job with | .sellOld _=>cf x.state.book | _=>0)+pastCost xs
def budget (v : Lane) := v.now.state.book.cash+cf v.now.state.book+pastCost v.past
theorem queueBudget (q : Nat) (r : Option Permit) (v : Lane) :
    budget (accept q r v)=budget v := by
  cases r <;> cases h:v.pending <;> simp [accept,h]
  split <;> rfl

private theorem ticketCash (b : Book) (s : Side) (p : ℚ) : (ticket b s p).book=b := command_book .. 
theorem prepareBudget (q : Nat) (p : Quotes) (v : Lane) :
    budget (prepare q p v)=budget v := by
  cases h:v.pending with
  | none=>simp [prepare,h]
  | some r=>
    unfold prepare;rw [h];dsimp only;split
    · rfl
    · cases j:v.now.job with
      | oldPair t=>dsimp only;split <;> simp [budget,pastCost,j,ticketCash]
      | buyNew a=>dsimp only;split <;> simp [budget,pastCost,j,ticketCash]
      | sellOld a=>
        dsimp only;split
        · simp [budget,pastCost,ticketCash,swept,fresh,cf,add_assoc]
        · rfl
theorem executeBudget (p : Quotes) (d : Liquidity) (v : Lane) :
    budget (execute p d v)=budget v := by
  unfold execute budget;dsimp only
  unfold settle;cases h:v.now.state.live with
  | none=>rfl
  | some o=>dsimp only;rw [post_cf,post_cash];ring
theorem separateBudgets (q : Nat) (p : Quotes) (d : Liquidity) (v : Pair Lane) :
    budget (step q p d v).fast=budget v.fast ∧ budget (step q p d v).slow=budget v.slow := by
  simp [step,executeBudget,prepareBudget]

theorem portfolioUnchangedUntilFill (q : Nat) (p : Quotes) (v : Lane) (s : Stock) :
    inv (prepare q p v) s=inv v s := by
  cases h:v.pending with
  | none=>simp [prepare,h]
  | some r=>
    unfold prepare;rw [h];dsimp only;split
    · rfl
    · rename_i permitted
      have nm : r.src=v.now.name := by by_contra n;exact permitted (Or.inl n)
      cases j:v.now.job with
      | oldPair t=>dsimp only;split <;> simp [inv,ticketCash,nm]
      | buyNew a=>dsimp only;split <;> simp [inv,ticketCash,nm]
      | sellOld a=>
        dsimp only;split
        · rename_i good
          have zero:v.now.state.book.shares=0 := by
            simp [canSweep] at good;exact good.2.1.1
          simp [inv,ticketCash,fresh,zero]
        · rfl

#print axioms separateBudgets
#print axioms portfolioUnchangedUntilFill
end Switch
