import Clock
import View
namespace Mix.Witness
open FundFills Mix.Clock Mix.Orders
set_option maxRecDepth 64000
set_option maxHeartbeats 1500000

def free : Venue := ⟨1,1,by decide,by decide,fun _ _=>0,by intros;decide⟩
def toll : Venue := { free with
  fee := fun s g => if s=.sell then max 0 (g-149) else 0
  fee_nonneg := by intros; split; exact le_max_left _ _; exact le_rfl }
-- 只取第一笔真实报价，甲的本金是 100 元，先通过原生指令和撮合取得一股。
def own (v : Venue) := (settle v (command (beginRound (fresh 100) .buy) (.start 1 100)) (left 0) 1).book

def spanQ (start len depth : Nat) : List Quote := (List.range len).map fun j => (left (start+j),depth)
-- 一基拍号453..662 对应零基452..661。两路见相同的甲报价和可分配量。
def window : List Quote := (left 452,1)::spanQ 453 209 1
def wall : Quote := (left 662,1)
def E (v : Venue) (l : ℚ) := early v (own v) .sell 1 l window wall
def L (v : Venue) (l : ℚ) := late v (own v) .sell 1 l wall
def ce (v : Venue) (l : ℚ) := settle v (activate (own v) .sell 1 l) (left 452) 1

theorem seed : (own free).shares=1 ∧ (own free).cash=0 ∧ Valid (own free) := by
  unfold own;rw [actualPrices.1];unfold Valid;decide +kernel

private theorem shortE {v : Venue} {l : ℚ} (done_ : (ce v l).live=none) : E v l=ce v l := by
  have cons (a : State) (q : Quote) (tail : List Quote) :
      market v a (q::tail) = market v (settle v a q.1 q.2) tail := rfl
  simp only [E,early,window,List.cons_append,cons]
  apply quiescent v (ce v l) done_

structure Readout where
  shares : Nat
  cash : ℚ
  (opened returned : Nat)
  live : Option FundFills.Order
  deriving DecidableEq, Repr

def row (a : State) : Readout := ⟨a.book.shares,a.book.cash,a.opened,a.returned,a.live⟩
def next (v : Venue) (a : State) := settle v (command a (.reverse 152)) (left 663) 1

theorem freeEarly (l : ℚ) (le : l≤182) : E free l=ce free l := by
  apply shortE
  have leg : legal free (own free) ⟨.sell,1,l⟩ (left 452) 1 := by
    rw [actualPrices.2.1]
    refine Or.inr ⟨by norm_num,le,by change 1 ∣ 1; decide,fun _ => seed.1.ge,?_⟩
    rw [seed.2.1];change 0 ≤ 0+cashMove free .sell 182 1; decide +kernel
  have fm := (full_iff free (own free) ⟨.sell,1,l⟩ (left 452) 1).mpr ⟨le_refl _,leg⟩
  simp [ce,settle,activate,beginRound,command,fm] 

theorem rows149 :
    row (E free 149) = ⟨0,182,1,0,none⟩ ∧ row (L free 149) = ⟨0,149,1,0,none⟩ ∧
    row (next free (E free 149)) = ⟨1,30,1,1,none⟩ ∧
    row (next free (L free 149)) = ⟨0,149,1,0,some ⟨.buy,1,152⟩⟩ := by
  rw [freeEarly 149 (by decide)]
  simp only [L,late,market,List.foldl_cons,List.foldl_nil,ce,wall,next,own,
    actualPrices.1,actualPrices.2.1,actualPrices.2.2.1,actualPrices.2.2.2]
  decide +kernel

theorem rows150 :
    row (E free 150) = ⟨0,182,1,0,none⟩ ∧ row (L free 150) = ⟨1,0,0,0,some ⟨.sell,1,150⟩⟩ ∧
    row (next free (L free 150)) = ⟨0,152,1,0,none⟩ := by
  rw [freeEarly 150 (by decide)]
  simp only [L,late,market,List.foldl_cons,List.foldl_nil,ce,wall,next,own,
    actualPrices.1,actualPrices.2.1,actualPrices.2.2.1,actualPrices.2.2.2]
  decide +kernel

theorem tollCut : view (E toll 149)=view (L toll 149) ∧
    receipt (own toll) .sell (E toll 149)=⟨1,182,33⟩ ∧
    receipt (own toll) .sell (L toll 149)=⟨1,149,0⟩ := by
  have done_ : (ce toll 149).live=none := by
    simp only [ce,own,actualPrices.1,actualPrices.2.1];decide +kernel
  rw [shortE done_]
  simp only [L,late,market,List.foldl_cons,List.foldl_nil,ce,wall,own,
    actualPrices.1,actualPrices.2.1,actualPrices.2.2.1]
  decide +kernel

-- 有许可才能提交，不可提交不是“成功发单而成交零股”。
noncomputable def gate {α : Type} (permit : Prop) (deliver : α) : Option α := by
  classical exact if permit then some deliver else none
theorem gateYes {α : Type} {p : Prop} (hp : p) (a : α) : gate p a=some a := by simp [gate,hp]
theorem gateNo {α : Type} {p : Prop} (hp : ¬p) (a : α) : gate p a=none := by simp [gate,hp]

/-- release-only 在453没有出票；另获准同单时，快照/发布两路径给原订单系统的真终态。
    换乙但不改编制、甲的价格、仓或委托，两个结构入口同时无结果。 -/
theorem domains (l : ℚ) :
    gate (FirstIssue (basket false) 453) (E free l)=none ∧
    gate (Snapshot (basket false) 453) (E free l)=some (E free l) ∧
    gate (FirstIssue (basket false) 663) (L free l)=some (L free l) ∧
    gate (Snapshot (basket true) 453) (E free l)=none ∧
    gate (FirstIssue (basket true) 663) (L free l)=none := by
  exact ⟨gateNo (by rw [actualIssue];decide) _,gateYes snap453 _,gateYes ((actualIssue _).2 rfl) _,
        gateNo (hedgeNoSnap _) _,gateNo (fun h => hedgeNoEvent _ h.1) _⟩

-- 仍在同一条价盘：只改配给，直到第636拍才给提前单一股；发布拍也分配一股。
def dry := spanQ 452 183 0  -- 453..635
def inner := spanQ 636 26 1 -- 637..662
theorem samePositive :
    early free (own free) .sell 1 149 (dry++(left 635,1)::inner) wall = L free 149 := by
  have hit : left 635=149 := by decide +kernel
  rw [hit];unfold L wall
  rw [actualPrices.2.2.1]
  apply samePrint
  · decide
  · intro x hx; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx; rfl
  · unfold own; rw [actualPrices.1];unfold legal;decide +kernel
  · decide
  · decide

#print axioms samePositive
#print axioms domains
#print axioms rows149
#print axioms rows150
#print axioms tollCut
end Mix.Witness
