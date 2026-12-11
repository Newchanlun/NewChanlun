import Orders
open FundFills
namespace Mix.Orders
/-- 只把会改变原生下一单的字段交给执行器；累计买卖金额和费用留在审计账。 -/
structure ActionView where
  cash : ℚ
  shares : Nat
  first : Side
  begun : Bool
  (opened returned : Nat)
  live : Option Order
  deriving DecidableEq, Repr

def view (a : State) : ActionView := ⟨a.book.cash,a.book.shares,a.first,a.begun,a.opened,a.returned,a.live⟩

private theorem sameFill (v : Venue) (a b : Book) (o : Order) (p : ℚ) (d : Nat)
    (hc : a.cash=b.cash) (hs : a.shares=b.shares) : fill v a o p d = fill v b o p d := by
  unfold fill
  have eq : legal v a o p = legal v b o p := by funext q;unfold legal;rw [hc,hs]
  have aux (P Q : Nat → Prop) [i : DecidablePred P] [j : DecidablePred Q] (h : P=Q) (k : Nat) :
      Nat.findGreatest P k = Nat.findGreatest Q k := by
    subst Q; cases Subsingleton.elim i j; rfl
  exact aux _ _ eq _

theorem commandView (a b : State) (h : view a=view b) (c : Command) :
    view (command a c)=view (command b c) := by
  cases a;cases b
  simp only [view,ActionView.mk.injEq] at h
  obtain ⟨hc,hs,rfl,rfl,rfl,rfl,rfl⟩:=h
  cases c <;> simp only [command] <;> repeat' split
  all_goals simp_all [view]

theorem settleView (v : Venue) (a b : State) (h : view a=view b) (p : ℚ) (d : Nat) :
    view (settle v a p d)=view (settle v b p d) := by
  rcases a with ⟨a,f,g,u,r,o⟩
  rcases b with ⟨b,f',g',u',r',o'⟩
  simp only [view,ActionView.mk.injEq] at h
  obtain ⟨hc,hs,rfl,rfl,rfl,rfl,rfl⟩:=h
  cases o with
  | none => simp [view,settle,hc,hs]
  | some o =>
    simp only [settle,sameFill v a b o p d hc hs,view,ActionView.mk.injEq]
    cases o.side <;> simp [post,hc,hs]

/-- 未来许可可以拒绝（none），也可依目前行动状态返回原生指令。
    已知报价先给策略；当拍分配深度只给 settle。 -/
abbrev Rule := ActionView → ℚ → Option Command
def steps (v : Venue) (a : State) : List (Rule × Quote) → Option State
| [] => some a
| (rule,(p,d)) :: rest => do
  let c ← rule (view a) p
  steps v (settle v (command a c) p d) rest

theorem future (v : Venue) (a b : State) (h : view a=view b) (xs : List (Rule × Quote)) :
    (steps v a xs).map view=(steps v b xs).map view := by
  induction xs generalizing a b with
  | nil => exact congrArg some h
  | cons x xs ih =>
    obtain ⟨rule,p,d⟩:=x
    simp only [steps,h]
    cases e : rule (view b) p with
    | none => rfl
    | some c => exact ih _ _ (settleView _ _ _ (commandView a b h c) _ _)

theorem future_iff (v : Venue) (a b : State) :
    (∀ xs, (steps v a xs).map view=(steps v b xs).map view) ↔ view a=view b := by
  exact ⟨fun h => Option.some.inj (h []), fun h xs => future _ _ _ h xs⟩

def net (s : Side) (r : Flow) := (match s with | .buy => -r.gross | .sell => r.gross)-r.fee

private theorem viewRolled (b : Book) (s : Side) (n : Nat) (l : ℚ) (r t : Flow) :
    view (rolled b s n l r)=view (rolled b s n l t) ↔ r.qty=t.qty ∧ net s r=net s t := by
  constructor
  · intro eq
    have hq:=congrArg ActionView.opened eq
    have hc:=congrArg ActionView.cash eq
    exact ⟨hq,by cases s <;> simp [view,rolled,net] at hc ⊢ <;> linarith⟩
  · rintro ⟨hq,hn⟩
    cases s <;> simp [view,rolled,hq,net] at hn ⊢ <;> linarith

/-- 指定继续实验族的精确交换条件：只留实成股数与净现金流即可，完整审计账仍要三项。 -/
theorem action_iff (v b s n l) (hn : 0<n) (window : List Quote) (wall : Quote) :
    let a := early v b s n l window wall
    let z := late v b s n l wall
    let r := receipt b s a
    let t := receipt b s z
    (∀ xs, (steps v a xs).map view=(steps v z xs).map view) ↔ r.qty=t.qty ∧ net s r=net s t := by
  dsimp only
  rw [future_iff]
  conv_lhs => simp only [early,late]; rw [reconstruct v b s n l hn (window++[wall]),reconstruct v b s n l hn [wall]]
  exact viewRolled _ _ _ _ _ _

#print axioms action_iff
#print axioms future
end Mix.Orders
