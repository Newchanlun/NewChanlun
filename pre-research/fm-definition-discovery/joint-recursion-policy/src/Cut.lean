import Policies
namespace Joint
set_option maxRecDepth 4096
open FundFills
-- 委托后的动作固定为按现价对实成欠腿 reverse；这把任意末端请求变成一个三元素交集。
theorem forkCut (c : ℚ) (goal : Bool → Option Held → Prop) :
  (∃ π : Rule, ∀ z, goal z (finalAt π z c)) ↔
  (∃ m : Move, ∀ z, goal z (finalAt (fixed m) z c)) := by
  constructor
  · rintro ⟨π,h⟩
    refine ⟨chosen π c,fun z=>?_⟩
    simpa only [finalActual,show ∀ m, chosen (fixed m) c=m from fun _=>rfl] using h z
  · rintro ⟨m,h⟩;exact ⟨fixed m,h⟩

def target (s : Pair State) : Prop := s.fast.book.shares=1 ∧ s.slow.book.shares=1 ∧
  s.fast.live=none ∧ s.slow.live=none ∧ 153≤s.fast.book.cash
instance (s : Pair State) : Decidable (target s) := by unfold target;infer_instance
def wins (r : Option Held) := match r with | none => False | some h => target h.state
def goodMove (m : Move) (z : Bool) := target (unwind (entry m (seed 142 100) 142) (forkPrice z))
instance (m : Move) (z : Bool) : Decidable (goodMove m z) := by unfold goodMove;infer_instance
theorem table (z : Bool) (m : Move) :
    goodMove m z ↔ m = (if z then .addFast else .trimFast) := by
  cases z <;> cases m <;> decide +kernel
theorem win_iff (π : Rule) (z : Bool) :
    wins (finalAt π z 142) ↔ chosen π 142=(if z then .addFast else .trimFast) := by
  rw [finalActual];exact table _ _
attribute [local irreducible] finalAt wins
theorem branchwise : ∀ z, ∃ π : Rule, wins (finalAt π z 142) := by
  intro z;use fixed (if z then .addFast else .trimFast)
  rw [win_iff];rfl
theorem noCommon : ¬∃ π : Rule, ∀ z, wins (finalAt π z 142) := by
  rintro ⟨π,h⟩;have up := h true;have down := h false
  rw [win_iff] at up down
  change chosen π 142=.addFast at up
  change chosen π 142=.trimFast at down
  rw [up] at down;contradiction

def value (p : ℚ) (b : Book) := b.cash + b.shares*p
theorem settleValue (s : State) (p : ℚ) (d : Nat) :
    value p (settle venue s p d).book=value p s.book := by
  cases e:s.live with
  | none => simp [settle,e]
  | some o =>
    let q:=fill venue s.book o p d
    have hq:=fill_legal venue s.book o p d
    change legal venue s.book o p q at hq
    simp only [settle,e]
    change value p (post venue s.book o.side p q)=value p s.book
    rcases hq with hz | ⟨_,_,_,hh,_⟩
    · rw [hz,post_zero]
    · have ch : charge venue o.side p q=0 := by simp [charge,venue]
      cases side:o.side with
      | buy => simp [value,post,cashMove,side ▸ ch,Nat.cast_add];ring
      | sell =>
        have le := hh side
        simp [value,post,cashMove,side ▸ ch,Nat.cast_sub le];ring

-- 任意整股/分数股的第一次成交也逃不掉：同一前缀持过报价变化的是同一份现金和股数。
theorem noGuaranteedGain {C N : ℚ} (self : C+142*N=150+142) :
    ¬(153+145 ≤ C+145*N ∧ 153+139 ≤ C+139*N) := by
  rintro ⟨u,d⟩;linarith

-- 用实际卖出后的状态判定下一拍回补；输入不是目标或今天的财富总数。
theorem buyback_iff (s : State) {c p : ℚ} (live : s.live=none) (dir : s.first=.sell)
    (opened : s.opened=1) (back : s.returned=0) (cash : s.book.cash=c+142) (hp : 0<p) :
    closed (settle venue (command s (.reverse p)) p 1) ↔ p≤c+142 := by
  have hd : s.returned<s.opened := by omega
  apply (close_on_quote_iff live hd venue p p 1).trans
  simp [opened,back,dir,Side.flip,legal,crosses,lot,venue,cashMove,charge,cash,hp]

theorem buffer_iff (s : State) {c : ℚ} (live : s.live=none) (dir : s.first=.sell)
    (opened : s.opened=1) (back : s.returned=0) (cash : s.book.cash=c+142) :
    (∀ z, closed (settle venue (command s (.reverse (forkPrice z))) (forkPrice z) 1)) ↔ 3≤c := by
  have h (z : Bool) := buyback_iff s live dir opened back cash (p:=forkPrice z)
    (by cases z <;> decide)
  constructor
  · intro hi;have up := (h true).1 (hi true);change 145≤c+142 at up;linarith
  · intro floor z;apply (h z).2;cases z <;> unfold forkPrice <;> simp <;> linarith

#print axioms forkCut
#print axioms noCommon
#print axioms branchwise
#print axioms settleValue
#print axioms buffer_iff
end Joint
