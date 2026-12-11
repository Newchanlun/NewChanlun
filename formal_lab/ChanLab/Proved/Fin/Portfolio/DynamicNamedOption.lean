module

public import ChanLab.Proved.Fin.Portfolio.DynamicNamedOption.Policy

/-! # 按本拍已成交的股账调整期权仓

已有逐账复制仓，用 `ofStockBook` 读正股回执的末账，再用 `local_iff` 核这一拍。若甲增持、乙减持各 100 股，合计股数虽不变，
外部仍须供买 450 两张、接卖 450 两张、接卖开 900 一张、供买平 900 一张。
每账调仓的末现金还须等于本拍股单扣费后的实收现金，且非负。

对整棵树，用 `strategy_iff` 核所有活节点；同一活历史只有一组指令。`treeReceipt`
从同一策略逐账读出原市场的 `Funds` 和财富：退出后保留最后一次实成仓，不再下单，
按原到期日结算。股侧实成账是输入；首次取得复制仓可另用 `NamedOption.Joint.receipt`。
两拍的股票与期权实账见同目录的 `DynamicNamedOption.Controls`。 -/

namespace ChanLab.Fin.DynamicNamedOption
@[expose] public section

open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.CallReplication ChanLab.Fin.NamedOption
noncomputable section
set_option maxRecDepth 10000
variable {n : ℕ}

/-- 盘前读哪本旧账？活时用当前下标；若在 j→j+1 退出，则以后均读 j 已成交的末账。 -/
def arrived (u : Time) (v : Leaf) := match seen u v with
  | none => u | some (j,_) => j.succ

/-- 哪本账持过下一跳？活时先成交，否则保留吸收前最后一次成交。 -/
def held (t : Pre) (v : Leaf) := match seen t.castSucc v with
  | none => t.succ | some (j,_) => j.succ

theorem sameNext (t : Pre) (v : Leaf) : arrived t.succ v = held t v := by
  rcases v with _ | ⟨j,z⟩
  · rfl
  · by_cases old : j.val<t.val
    · have next : j ≤ t := Nat.le_of_lt old
      change _ = (match (if j.val<t.val then (some (j,z):Leaf) else none) with | none => _ | some (j,_) => j.succ)
      simp [arrived,seen,old,next]
    · by_cases now : j=t
      · subst j; simp [arrived,held,seen]
      · have ne : j.val ≠ t.val := fun h => now (Fin.ext h)
        have hn : ¬j ≤ t := by change ¬j.val ≤ t.val; omega
        simp [arrived,held,seen,old,hn]

theorem liveMark (a : Inv) (u : Time) (v : Leaf) (h : seen u v = none) :
    marked (book a) u v = marked (book a) u none := by
  simp [book,optionBook,marked,ChanLab.Fin.CallReplication.quote,priceValue,value,h,show seen u none = none from rfl]

def beforeWealth (a : Time → Books n) (i : Fin n) (u : Time) (v : Leaf) :=
  marked (book (a (arrived u v) i)) u v

/-- 交给原定价市场的资金接口：同一末仓在当下付清，并持过全部相容下一跳。 -/
theorem funded {a : Time → Books n} {f : Pre → Tickets n} {d : Pre → Tape}
    (run : ∀ t : Pre, Trades t (a t.castSucc) (f t) (d t) (a t.succ))
    (i : Fin n) (t : Pre) (w : Leaf) :
    Funds (beforeWealth a i) t w (book (a (held t w) i)) := by
  constructor
  · cases h : seen t.castSucc w with
    | none =>
      simp only [beforeWealth,arrived,held,h]
      rw [liveMark _ _ _ h,liveMark (a t.succ i) _ _ h,← ((run t).2 i).2]
      exact (tradeCapital ..).symm
    | some p => cases p; simp [beforeWealth,arrived,held,h]
  · intro v hv
    simp only [beforeWealth,sameNext,held,hv]

/-- 先满足整树判据，再从同一套实成账读全部节点现金、到期前市值、以及原 Funds。 -/
theorem treeReceipt (opening : Books n) (x : Time → Rows n) (d : Pre → Tape)
    (h0 : ∀ i, 0 ≤ (x 0 i).cash ∧ Next 0 (opening i) (x 0 i))
    (checks : ∀ t, Check t (x t.castSucc) (x t.succ) (d t)) :
    ∃ (a : Time → Books n) (f : Pre → Tickets n),
      a 0 = opening ∧
      (∀ t : Pre, Trades t (a t.castSucc) (f t) (d t) (a t.succ)) ∧
      (∀ i t w, Funds (beforeWealth a i) t w (book (a (held t w) i))) ∧
      (∀ (i : Fin n) (u : Time) (w : Leaf), let p := arrived u w
        (a p i).cash = (x p i).cash ∧ beforeWealth a i u w = marked (stockBook (x p i)) u w) := by
  obtain ⟨a,f,initial,hr⟩ := (strategy_iff opening _ _ h0).mpr checks
  have run := fun t => (hr t).1
  refine ⟨a,f,initial,run,funded run,?_⟩
  intro i u w
  have info (p : Time) : 100 ∣ (x p i).shares ∧ a p i = canonical (x p i) := by
    induction p using Fin.cases with
    | zero => simpa only [initial] using (next_iff ..).mp (h0 i).2
    | succ t => exact (next_iff ..).mp ((hr t).2 i)
  obtain ⟨lot,eq⟩ := info (arrived u w)
  exact ⟨congrArg Inv.cash eq,by simpa only [beforeWealth,eq] using allMarks _ lot u w⟩

theorem known (t : Pre) (u v : Leaf)
    (h : ∀ i : Time, i ≤ t.castSucc → stock i u = stock i v) : held t u = held t v := by
  simp only [held,(rawHistory _ _ _).mpr h]

end
end
end ChanLab.Fin.DynamicNamedOption
