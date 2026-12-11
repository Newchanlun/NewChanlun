module

public import ChanLab.Proved.Fin.Portfolio.DynamicNamedOption
public import ChanLab.Proved.Fin.Portfolio.DynamicNamedOption.Controls
public import ChanLab.Refuted.Fin.Portfolio.DynamicNamedOption

/-! # 同一盘口检验净额、费用与退出时刻
复用科研独审 #2634（7610919834）的对照；从正式接口读取股单回执、四侧外量和
同一策略签发的两本账。两支退出价均为 900，退出前是否已经调仓决定各账终值。 -/

namespace ChanLabTools.DynamicNamedOptionCases
@[expose] public section

open ChanLab.Fin.DynamicNamedOption ChanLab.Fin.FiniteCallMarket ChanLab.Fin.CallReplication ChanLab.Fin.NamedOption
open ChanLab.Fin.StockVoices
open ChanLab.Fin.DynamicNamedOption.Example (row)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- 零股买家与零现金卖家；每笔收费可切换为一元。买家限价固定为 1000。
def venue (fee : ℕ) : FundFills.Venue :=
  ⟨1,1,by decide,by decide,fun _ _ => fee,fun _ _ _ => by positivity⟩
def start (i : Fin 2) := if i=0 then FundFills.fresh 100001
  else FundFills.post (venue 0) (FundFills.fresh 200000) .buy 1000 200
def desk (fee : ℕ) (px : ℚ := 1000) : Desk (Fin 2) :=
  ⟨venue fee,start,fun i => ⟨if i=0 then .buy else .sell,100,1000⟩,fun _ => px⟩
def reads (fee : ℕ) (px : ℚ := 1000) (depth : ℕ := 100) :=
  ((desk fee px).named? [0,1] (fun _ => depth) (fun _ => 100)).map
    (List.map fun r => (r.1.val,r.2.1,r.2.2.cash,r.2.2.shares))
theorem receipts : reads 0 = some [(0,100,1,100),(1,100,100000,100)] ∧
    reads 1 = some [(0,100,0,100),(1,100,99999,100)] ∧
    reads 2 = none ∧ reads 0 999 = none ∧ reads 0 1000 99 = none := by decide +kernel

noncomputable section
attribute [local irreducible] lowPx highPx spot
def x : Rows 2 := fun i => if i=0 then row 100001 0 else row 0 200
def y (fee : ℕ) : Rows 2 := fun i => ofStockBook
  ((desk fee).after i ((desk fee).hit i 100))
theorem actualRows (fee : ℕ) (h : fee=0 ∨ fee=1) (i : Fin 2) :
    y fee i = (if i=0 then row (1-fee) 100 else row (100000-fee) 100) := by
  have lift (b : FundFills.Book) (c : ℚ) (q : ℕ) (hc : b.cash=c ∧ b.shares=q) :
      ofStockBook b = row c q := by
    simp [ofStockBook,row,hc.1,hc.2]
  rcases h with rfl|rfl <;> fin_cases i <;> apply lift <;> decide +kernel

def Reach (old new : Rows 2) (d : Tape) :=
  (∀ i, Next 0 (canonical (old i)) (old i)) ∧
  ∃ f a, Trades 0 (canonical ∘ old) f d a ∧ ∀ i, Next 0 (a i) (new i)
theorem oldOK (i : Fin 2) : 0 ≤ (x i).cash ∧ 100 ∣ (x i).shares := by
  by_cases h : i=0 <;> norm_num [x,row,h]
theorem criterion (new : Rows 2) (d : Tape) : Reach x new d ↔ Check 0 x new d := by
  exact (ChanLab.Fin.DynamicNamedOption.local_iff 0 _ _ _ _ (fun i => (oldOK i).1)).trans
    ⟨And.right,fun h => ⟨⟨fun i => (oldOK i).2,rfl⟩,h⟩⟩
theorem s0 : spot 0 = 1000 := by
  unfold spot
  change (((ChanLab.Fin.GreeksTwoRows.stockQ 0:ℚ):ℝ) = 1000)
  norm_num [ChanLab.Fin.GreeksTwoRows.stockQ]
def depth : Tape | .buyLow | .sellLow => 2 | .writeHigh | .closeHigh => 1
def shortOne (s : Side4) : Tape := fun r => if r=s then depth r - 1 else depth r

theorem allFour : Reach x (y 0) depth ∧ (∀ s, ¬ Reach x (y 0) (shortOne s)) ∧
    Reach x x (fun _ => 0) ∧ (∀ d, ¬ Reach x (y 1) d) := by
  refine ⟨(criterion ..).mpr ⟨?_,?_⟩,?_,?_,?_⟩
  · intro i
    rw [actualRows 0 (Or.inl rfl)]
    by_cases hi : i=0 <;> norm_num [hi,x,row,units,funds,s0]
  · intro s; simp only [orders,actualRows 0 (Or.inl rfl)]
    cases s <;> decide +kernel
  · intro s hr
    have h := ((criterion ..).mp hr).2 s
    simp only [orders,actualRows 0 (Or.inl rfl)] at h
    cases s <;> revert h <;> decide +kernel
  · exact (criterion ..).mpr (ChanLab.Fin.DynamicNamedOption.Example.holdCheck _ _ oldOK)
  · intro d hr
    have h := (((criterion ..).mp hr).1 0).2.2
    rw [actualRows 1 (Or.inr rfl)] at h
    norm_num [x,row,units,funds,s0] at h

-- 不能从零现金先买平，也不能先把全部低腿卖掉；三笔合法才可平掉旧仓。
def z : Tape := fun _ => 0
theorem unwind (t : Pre) :
    ¬ Safe (after t (rep 0 1) (add z .closeHigh 1)) ∧
    ¬ Safe (after t (rep 0 1) (add z .sellLow 2)) ∧
    Filled t (rep 0 1) (need 1 0) ∧
    after t (rep 0 1) (need 1 0) = rep (100*spot t) 0 := by
  obtain ⟨hp,hs,_,_,_⟩ := prices t
  have h := build t 0 1 0 (by norm_num) (by simp [funds]; linarith)
  refine ⟨?_,?_,by simpa [funds] using h⟩
  · intro hc
    have := hc.1
    simp [z,add,rep,after] at this
    linarith
  · intro hc
    have := hc.2.2
    norm_num [z,add,rep,after] at this

-- 卖一股可为股票制度所许，但下一跳逐本复制不接受 99 股。
theorem odd (t : Pre) : ∀ a, ¬ Next t a (row 0 99) := by
  intro a h
  have hr := ((next_iff ..).mp h).1
  norm_num [row] at hr

open ChanLab.Fin.DynamicNamedOption.Example in
-- 在全部节点同价，也不能让不足的买侧成交。
example :
    (∀ i u v, marked (book (canonical (x1 i))) u v = marked (stockBook (x1 i)) u v) ∧
    ¬ Strategy opening X tight := by
  exact ⟨fun i => allMarks _ ((check1.1 i).1),FollowsTightTape_refuted⟩

-- 在两支均以 900 收盘的叶中，取整树回执真正发出的同一份账，而非挑两个静态仓。
open ChanLab.Fin.DynamicNamedOption.Example in
theorem twoExits :
    ∃ (a : Time → Books 2), (∀ i t w, Funds (beforeWealth a i) t w (book (a (held t w) i))) ∧
      beforeWealth a 0 81 (some (1,1)) = 180000 ∧ beforeWealth a 0 81 (some (2,1)) = 191200 ∧
      beforeWealth a 1 81 (some (1,1)) = 122600 ∧ beforeWealth a 1 81 (some (2,1)) = 111400 := by
  obtain ⟨a,_,_,_,hf,hm⟩ := treeReceipt opening X D initOK ((strategy_iff opening X D initOK).mp strategy)
  refine ⟨a,hf,?_,?_,?_,?_⟩
  all_goals
    rw [(hm ..).2]
    simp only [arrived,lastSeen,normalize]
    norm_num [x1,x2,row,stockBook,shareBook,marked,ChanLab.Fin.CallReplication.quote,lastStock,
      terminalStock,underlying]

-- 如果只拿 0 与 900 两支识别，去掉高空腿也会通过这两个支付；6000 暴露差别。
theorem twoPrices :
    finalAt (optionBook 0 2 0) 0 = finalAt (shareBook 0 100) 0 ∧
    finalAt (optionBook 0 2 0) 900 = finalAt (shareBook 0 100) 900 ∧
    finalAt (optionBook 0 2 0) 6000 - finalAt (shareBook 0 100) 6000 = 510000 := by
  norm_num [finalAt,optionBook,shareBook,payout,legPay,qty,ChanLab.Tower.callIntrinsic]

end
end
end ChanLabTools.DynamicNamedOptionCases
