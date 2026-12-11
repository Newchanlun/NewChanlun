module

public import ChanLab.Proved.Fin.Portfolio.DynamicNamedOption.Examples

/-! # 从初次建仓回执读到第二拍末仓
第一拍甲增持、乙减持；第二拍反向。这里逐腿执行，下一拍继承上拍 `after`，
分别读提前退出与一直持有两条路径的到期财富。 -/

namespace ChanLab.Fin.DynamicNamedOption
@[expose] public section

open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.CallReplication ChanLab.Fin.NamedOption
noncomputable section
set_option maxRecDepth 10000

namespace Example
theorem boot : Joint .covered 0 (X 0) ⟨200,4,2⟩ := by
  apply (ChanLab.Fin.NamedOption.joint_iff ..).mpr
  constructor
  · intro i
    rw [normalize]
    by_cases h : i = 0 <;> norm_num [x0,row,cashTest,h]
  · have shares (i : Fin 2) : (X 0 i).shares = 100 := by
      rw [normalize]; by_cases h : i = 0 <;> norm_num [x0,row,h]
    simp only [shares]
    decide +kernel

/-- 在策略使用的真实初账上取得每重首仓：先卖 100 股，再买二卖一。
    回执的末仓就是 opening，后续调仓从这里开始。 -/
theorem bootReceipt (i : Fin 2) :
    ∃ f, Fill .covered 0 (X 0 i) f ∧
      f = ⟨100,2,1⟩ ∧ endBook 0 (X 0 i) f = book (opening i) := by
  obtain ⟨f,hf,he,_,hc,_⟩ := boot.receipt i
  have shares : (X 0 i).shares = 100 := by
    rw [normalize]; by_cases h : i = 0 <;> norm_num [x0,row,h]
  have eq : f = ⟨100,2,1⟩ := by simpa [order,shares] using he
  refine ⟨f,hf,eq,?_⟩
  rw [eq] at hc ⊢
  change balance 0 (X 0 i) ⟨100,2,1⟩ = (X 0 i).cash at hc
  simp only [endBook,hc,opening,Function.comp_apply,book,canonical,rep,units,shares]
  norm_num [optionBook]

def f1 := orders x0 x1
def f2 := orders x1 x2
def inv1 (i : Fin 2) := after 1 (canonical (x0 i)) (f1 i)
def inv2 (i : Fin 2) := after 2 (inv1 i) (f2 i)

theorem match1 (i : Fin 2) :
    Filled 1 (canonical (x0 i)) (f1 i) ∧ inv1 i = canonical (x1 i) := by
  obtain ⟨_,hy,c⟩ := check1.1 i
  have hc : 0 ≤ (x0 i).cash := by by_cases h : i=0 <;> norm_num [x0,row,h]
  obtain ⟨hf,he⟩ := build 1 _ _ _ hc (c ▸ hy)
  exact ⟨hf,by simpa only [inv1,f1,orders,canonical,c] using he⟩

theorem match2 (i : Fin 2) :
    Filled 2 (inv1 i) (f2 i) ∧ inv2 i = canonical (x2 i) := by
  obtain ⟨_,hy,c⟩ := check2.1 i
  have hc := (check1.1 i).2.1
  obtain ⟨hf,he⟩ := build 2 _ _ _ hc (c ▸ hy)
  simp only [inv2,(match1 i).2]
  exact ⟨hf,by simpa only [f2,orders,canonical,c] using he⟩

/-- 两拍逐笔过账后的账户，不由目标现金或目标仓位反向初始化。 -/
theorem balances :
    inv1 0 = ⟨0,4,2⟩ ∧ inv1 1 = ⟨122600,0,0⟩ ∧
    inv2 0 = ⟨101200,2,1⟩ ∧ inv2 1 = ⟨21400,2,1⟩ := by
  simp only [(match1 _).2,(match2 _).2]
  norm_num [canonical,x1,x2,row,rep,units]

theorem earlyOrLate :
    marked (book (inv1 0)) 81 (some (1,2)) = 1200000 ∧
    marked (book (inv1 1)) 81 (some (1,2)) = 122600 ∧
    marked (book (inv2 0)) 81 none = 271800 ∧ marked (book (inv2 1)) 81 none = 192000 := by
  have m1 (i : Fin 2) := (maturity 1 (inv1 i) (x1 i)
    ((next_iff ..).mpr ⟨(check1.1 i).1,(match1 i).2⟩) (some (1,2))).2
  have m2 (i : Fin 2) := (maturity 2 (inv2 i) (x2 i)
    ((next_iff ..).mpr ⟨(check2.1 i).1,(match2 i).2⟩) none).2
  rw [m1,m1,m2,m2]
  norm_num [x1,x2,row,terminalStock,underlying,ChanLab.Fin.GreeksTwoRows.expiry.2.1]

/-- 两重同时各买一手；把一张供买深度重复许给两人，会把失败误判为成功。 -/
def threeLow : Tape | .buyLow => 3 | .writeHigh => 2 | _ => 0
theorem sharedSide :
    Check 1 (fun _ : Fin 1 => row 122600 100) (fun _ => row 0 200) threeLow ∧
    ¬ Check 1 (fun _ : Fin 2 => row 122600 100) (fun _ => row 0 200) threeLow := by
  constructor
  · refine ⟨fun _ => ?_, fun s => ?_⟩
    · norm_num [row,units,funds,spots.1]
    · cases s <;> decide +kernel
  · intro h
    have bad := h.2 Side4.buyLow
    change (∑ _ : Fin 2, 2) ≤ 3 at bad
    revert bad; decide +kernel

end Example
end
end
end ChanLab.Fin.DynamicNamedOption
