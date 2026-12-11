module

public import ChanLab.Proved.Fin.Prefix.Criteria

namespace ChanLab.Fin.Prefix.Cases
open ExpiryRenewal

@[expose] public section

def t1 : Terms := ⟨101,202,10,20,100,1,1,by decide,by decide,by decide,by decide⟩
def t2 : Terms := ⟨202,303,20,30,111,1,2,by decide,by decide,by decide,by decide⟩
def roll (t : Terms) (S K p : ℚ) (n cap : Nat) : Roll :=
  let o : Order := ⟨t.newId, 1, t.oldMaturity, n, p, 1⟩
  ⟨t, ⟨t.oldId,t.oldMaturity,S,1,by decide⟩, o,
   ⟨some o,t.newId,1,t.oldMaturity,some cap,1,true,true⟩, 7,K,S⟩

def first := roll t1 110 111 3 1 1
def second := roll t2 117 111 2 2 2

def start (n : Nat) (w : Nat) : Seat :=
  ⟨first.old, ⟨n, 0, 10, 10, 0, 10 - (w : ℚ), 10, w⟩, rfl⟩
def fill (s : Series) (p fee : ℚ) : Fill := ⟨s,1,p,fee,true⟩

def rounds : List Action :=
  [.pair first, .pair second, .sell (fill second.nextSeries 3 1),
   .buy (fill second.nextSeries 2 1), .withdraw 1 true]

def buysFirst : List Action := [.buy (fill first.old 4 0), .sell (fill first.old 6 0)]
def sellsFirst : List Action := [.sell (fill first.old 6 0), .buy (fill first.old 4 0)]

end

public section

/-- 第一换同股同参考价、同量同乘数，但 K 从 100 转 111。净收 5，而非支出新 TV 加费 5。 -/
theorem changed_strike_credit :
    (run first.t first.x (start 1 10).b first.o first.m).1 = .paired ∧
    first.bill (start 1 10) = -7 ∧ first.tvBill = 3 ∧
    (first.target (start 1 10)).b.cash = 5 ∧
    Z (start 1 10) ∧ ¬ Z (first.middle (start 1 10)) ∧ Z (first.target (start 1 10)) := by
  decide +kernel

/-- 两次换月后再做短差、提取；一般公式覆盖第二次张数 1→2、乘数 1→2。
两个单列结算后均短暂空仓。最终 R=32 只含一次旧款 10 和一次旧款 6。 -/
theorem two_renewals :
    let s := start 1 10
    runFixed s rounds = (true, ⟨second.nextSeries, ⟨2,0,25,32,6,0,10,11⟩, rfl⟩) ∧
    sumBy Action.bill s rounds = -5 ∧ sumBy Action.otherFlow s rounds = 2 ∧
    (s :: legs s rounds).map (fun u => (u.b.oldN, u.b.cash)) =
      [(1,0), (0,9), (1,5), (0,10), (2,1), (1,6), (2,1), (2,0)] ∧
    (List.range (rounds.length + 1)).map (fun i => (finish s (rounds.take i)).b.netCost) =
      [0, -5, -1, -6, -1, -1] := by
  decide +kernel

/-- 起点相同、两种顺序都真实足量完成、完整末账相同；先买时第一笔不在 Z，先卖仍在。 -/
theorem same_end_different_middle :
    let s := start 2 0
    let u : Seat := ⟨first.old, ⟨2,0,14,16,0,12,10,0⟩, rfl⟩
    runFixed s buysFirst = (true,u) ∧ runFixed s sellsFirst = (true,u) ∧ Z u ∧
    ¬ Z (finish s (buysFirst.take 1)) ∧ Z (finish s (sellsFirst.take 1)) := by
  decide +kernel

/-- 提尽本金后，在现金门前对两序列的期末试算仍一样；只有先卖后买能实际全量完成。 -/
theorem no_advance :
    let s := start 2 10
    finish s buysFirst = finish s sellsFirst ∧ (finish s buysFirst).b.cash = 2 ∧
    peakNeed s buysFirst = 4 ∧ peakNeed s sellsFirst = 0 ∧
    (finish s (buysFirst.take 1)).b.cash = -4 ∧ runFixed s buysFirst = (false,s) ∧
    runFixed s sellsFirst = (true, finish s sellsFirst) ∧
    (runFixed (start 2 0) (.withdraw 6 true :: buysFirst)).1 = true ∧
    runFixed (start 2 0) (.withdraw 7 true :: buysFirst) = (false, start 2 7) := by
  decide +kernel

/-- 现金足够但容量为零的配对不成交，依然取得旧约净回款 9；未配对毛回款记 10，费只记 1。 -/
theorem rejected_not_paired :
    let r := roll t1 110 111 3 1 0
    let s := start 1 10
    let u := r.middle s
    (r.target s).b.cash = 5 ∧ runFixed s [.pair r] = (false,u) ∧
    runFixed s [.expiry r] = (true,u) ∧ u.b.cash = 9 ∧ u.b.oldN = 0 ∧
    sumBy Action.bill s [.expiry r] = 0 ∧ sumBy Action.otherFlow s [.expiry r] = 10 ∧
    u.b.fees = 1 := by
  decide +kernel

/-- 价外且未留费用：强制结算仍成功入账；现金门刻画无应付的路径，不是否决清算。 -/
theorem mandatory_arrears :
    let r := roll t1 90 111 3 1 1
    let s := start 1 10
    runFixed s [.pair r] = (false,r.middle s) ∧
    runFixed s [.expiry r] = (true,r.middle s) ∧
    (r.middle s).b.cash = -1 ∧ (r.middle s).b.oldN = 0 := by
  decide +kernel

end
end ChanLab.Fin.Prefix.Cases
