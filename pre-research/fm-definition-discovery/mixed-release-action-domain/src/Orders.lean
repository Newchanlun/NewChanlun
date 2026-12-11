import FundFills
import Mathlib.Tactic
open FundFills
namespace Mix.Orders

abbrev Quote := ℚ × Nat
def market (v : Venue) (s : State) (xs : List Quote) := xs.foldl (fun a x => settle v a x.1 x.2) s
def activate (b : Book) (dir : Side) (N : Nat) (l : ℚ) := command (beginRound b dir) (.start N l)

/-- 同一首单从同一原账出发。Q,G,F 分别是实成总股数、实际成交总金额、逐片实收费。 -/
structure Flow where
  qty : Nat
  (gross fee : ℚ)
  deriving DecidableEq, Repr

def rolled (b : Book) (side : Side) (n : Nat) (l : ℚ) (r : Flow) : State :=
  let book := match side with
    | .buy => {b with cash:=b.cash-r.gross-r.fee, bought:=b.bought+r.gross, fees:=b.fees+r.fee,
                      shares:=b.shares+r.qty,qtyBought:=b.qtyBought+r.qty}
    | .sell => {b with cash:=b.cash+r.gross-r.fee, received:=b.received+r.gross, fees:=b.fees+r.fee,
                       shares:=b.shares-r.qty,qtySold:=b.qtySold+r.qty}
  ⟨book,side,true,r.qty,0,if r.qty=n then none else some ⟨side,n-r.qty,l⟩⟩

def receipt (b : Book) (dir : Side) (a : State) : Flow :=
  ⟨a.opened,(match dir with | .buy => a.book.bought-b.bought | .sell => a.book.received-b.received),a.book.fees-b.fees⟩
def put (r : Flow) (v : Venue) (s : Side) (p : ℚ) (m : Nat) : Flow :=
  ⟨r.qty+m, r.gross+m*p,r.fee+charge v s p m⟩

theorem readRolled (b s n l r) : receipt b s (rolled b s n l r)=r := by
  cases r; cases s <;> simp [receipt,rolled]

private theorem startRolled (b s n l) (hn : 0<n) : activate b s n l = rolled b s n l ⟨0,0,0⟩ := by
  cases s <;> simp [activate,command,beginRound,rolled,hn,Ne.symm (ne_of_gt hn)]

private theorem advanceRolled (v b s n l r) (hr : r.qty ≤ n) (p : ℚ) (d : Nat) :
    ∃ r', r'.qty ≤ n ∧ settle v (rolled b s n l r) p d = rolled b s n l r' := by
  by_cases hd : r.qty = n
  · exact ⟨r,hr,by simp [settle,rolled,hd]⟩
  · let a := rolled b s n l r
    let o : FundFills.Order := ⟨s,n-r.qty,l⟩
    let m := fill v a.book o p d
    have live : a.live=some o := by simp [a,o,rolled,hd]
    have hm : m ≤ n-r.qty := (fill_le ..).trans (min_le_left ..)
    refine ⟨put r v s p m,by change r.qty+m≤n;omega,?_⟩
    change settle v a p d=_
    simp only [settle,live]
    change {a with book:=post v a.book s p m, opened:=if s=a.first then a.opened+m else a.opened,
                   returned:=if s=a.first then a.returned else a.returned+m,
                   live:=if m=o.left then none else some {o with left:=o.left-m}} = _
    have finish : m=o.left ↔ r.qty+m=n := by dsimp [o];omega
    have left : o.left-m=n-(r.qty+m) := by dsimp [o];omega
    simp only [finish]
    cases s <;> simp [a,rolled,put,post,cashMove,o,Nat.sub_sub,hd,add_assoc,left] <;>
      (abel_nf; simp; rfl)

private theorem reachable (v b s n l) (hn : 0<n) (xs : List Quote) :
    ∃ r, r.qty≤n ∧ market v (activate b s n l) xs = rolled b s n l r := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨⟨0,0,0⟩,Nat.zero_le _,startRolled _ _ _ _ hn⟩
  | append_singleton xs x ih =>
    obtain ⟨r,h,en⟩ := ih
    obtain ⟨r',h',en'⟩ := advanceRolled v b s n l r h x.1 x.2
    exact ⟨r',h',by simpa only [market,List.foldl_append,List.foldl_cons,List.foldl_nil,en] using
      (congrArg (fun a => settle v a x.1 x.2) en).trans en'⟩

/-- 一个实收三元组重建全账、已开与已回数量、余单方向、数量和原限价。 -/
theorem reconstruct (v b s n l) (hn : 0<n) (xs : List Quote) :
    let a := market v (activate b s n l) xs
    a = rolled b s n l (receipt b s a) := by
  obtain ⟨r,_,eq⟩ := reachable v b s n l hn xs
  dsimp only;rw [eq,readRolled]

def early (v b s n l) (window : List Quote) (wall : Quote) :=
  market v (activate b s n l) (window++[wall])
def late (v b s n l) (wall : Quote) := market v (activate b s n l) [wall]

/-- 发布拍收盘为公共截点；延后的窗口内尚未发此单。已入场的同一委托不得取消、换价或重发。 -/
theorem interchange_iff (v b s n l) (hn : 0<n) (window : List Quote) (wall : Quote) :
    early v b s n l window wall = late v b s n l wall ↔
    receipt b s (early v b s n l window wall) = receipt b s (late v b s n l wall) := by
  constructor
  · exact congrArg _
  · intro he
    calc _ = rolled b s n l (receipt b s (early v b s n l window wall)) := reconstruct _ _ _ _ _ hn _
         _ = rolled b s n l (receipt b s (late v b s n l wall)) := congrArg _ he
         _ = _ := (reconstruct _ _ _ _ _ hn _).symm

/-- 对任意读账的部分行动，完整状态相等同时保住定义域与回执；Option.bind 可继续接实验。 -/
theorem substitute {α : Type} (K : State → Option α) {v b s n l window wall} (hn : 0<n)
    (h : receipt b s (early v b s n l window wall) = receipt b s (late v b s n l wall)) :
    K (early v b s n l window wall) = K (late v b s n l wall) :=
  congrArg K ((interchange_iff _ _ _ _ _ hn _ _).2 h)

theorem zeroDepth (v : Venue) (s : State) (p : ℚ)
    (proper : ∀ o, s.live=some o → 0<o.left) : settle v s p 0 = s := by
  cases s with
  | mk b f g u r o =>
    cases o with
    | none => rfl
    | some o =>
      have hl := proper o rfl
      have hz : fill v b o p 0=0 := Nat.eq_zero_of_le_zero ((fill_le ..).trans (min_le_right ..))
      simp [settle,hz,Ne.symm (Nat.ne_of_gt hl)]

theorem idleWindow (v : Venue) (s : State) (xs : List Quote)
    (proper : ∀ o, s.live=some o → 0<o.left) (hz : ∀ x∈xs, x.2=0) :
    market v s xs = s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change market v (settle v s x.1 x.2) xs = _
    rw [hz x (by simp),zeroDepth v s x.1 proper]
    exact ih (fun z h => hz z (List.mem_cons_of_mem _ h))

#print axioms reconstruct
#print axioms interchange_iff
#print axioms substitute
end Mix.Orders

namespace Mix.Orders
theorem quiescent (v : Venue) (a : State) (no : a.live=none) (xs : List Quote) :
    market v a xs = a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change market v (settle v a x.1 x.2) xs = a
    simpa only [settle,no] using ih

/-- 一个可从输入检验、而且提前确有一笔正成交的交换律：
    价前的配给量为零，提前拍与发布拍同价，两拍各能全成原单，夹段报价任意。 -/
theorem samePrint (v : Venue) (b : Book) (s : Side) (n : Nat) (l p : ℚ) (de dw : Nat)
    (pre between : List Quote) (hn : 0<n) (dry : ∀ x∈pre,x.2=0)
    (leg : legal v b ⟨s,n,l⟩ p n) (ed : n≤de) (wd : n≤dw) :
    early v b s n l (pre++(p,de)::between) (p,dw) = late v b s n l (p,dw) := by
  let a := activate b s n l
  let o : Order := ⟨s,n,l⟩
  have live : a.live = some o := by simp [a,o,activate,command,beginRound,hn]
  have d0 := idleWindow v a pre (by intro z h; rw [live] at h;cases h;exact hn) dry
  have fe : fill v a.book o p de = n := (full_iff ..).mpr ⟨ed,by simpa [a,o,activate,beginRound] using leg⟩
  have fw : fill v a.book o p dw = n := (full_iff ..).mpr ⟨wd,by simpa [a,o,activate,beginRound] using leg⟩
  have done_ : (settle v a p de).live = none := by simp [settle,live,fe,o]
  have same : settle v a p de = settle v a p dw := by simp [settle,live,fe,fw]
  change market v a ((pre++(p,de)::between)++[(p,dw)]) = settle v a p dw
  rw [List.append_assoc]
  have append (xs ys : List Quote) : market v a (xs++ys) = market v (market v a xs) ys := List.foldl_append
  rw [append,d0]
  exact (quiescent v _ done_ _).trans same

#print axioms samePrint
end Mix.Orders
