module

public import ChanLab.Proved.Fin.Expiry.Renewal

namespace ChanLab.Fin.ExpiryRenewal.Witness
open ChanLab.Fin.ExpiryRenewal

@[expose] public section

/-- 两个不同合约，旧约在 10 到期，新约在 20 到期，乘数均 1。 -/
def terms : Terms := ⟨101, 202, 10, 20, 100, 1, 1, by decide, by decide, by decide, by decide⟩
def fixing (e : Nat) : Fixing := ⟨101, 10, 90, e, Nat.cast_nonneg _⟩
def order (q : Nat) (f : Nat := 0) : Order := ⟨202, 41, 10, q, 1, f⟩
def market (o : Order) (cap : Option Nat) : Market :=
  ⟨some o, 202, 41, 10, cap, 1, true, true⟩
/-- 已买 2 张（支出 10）、卖 1 张（收回 10），初始本金 10。withdrawn 是已提取额。 -/
def entry (w : Nat) : Book := ⟨1, 0, 10, 10, 0, 10 - (w : ℚ), 10, w⟩

/- 相同旧持仓及报价、授权、容量；提取与否决定能否续持，而非决定旧约是否到期。 -/
example :
    run terms (fixing 0) (entry 0) (order 1) (market (order 1) (some 2)) =
      (.paired, ⟨0, 1, 11, 10, 0, 9, 10, 0⟩) ∧
    run terms (fixing 0) (entry 10) (order 1) (market (order 1) (some 2)) =
      (.expiryOnly, ⟨0, 0, 10, 10, 0, 0, 10, 10⟩) := by decide +kernel

/- 正结算费和正买费：成功路径各扣一次；只有旧费的失败路径不扣未成交买费。
第三例保留无预留的不可免费用，负数是账面应付状态，不是允许继续交易。 -/
example :
    run terms (fixing 1) (entry 0) (order 1 1) (market (order 1 1) (some 2)) =
      (.paired, ⟨0, 1, 11, 10, 2, 7, 10, 0⟩) ∧
    run terms (fixing 1) (entry 9) (order 1 1) (market (order 1 1) (some 2)) =
      (.expiryOnly, ⟨0, 0, 10, 10, 1, 0, 10, 9⟩) ∧
    run terms (fixing 1) (entry 10) (order 1 1) (market (order 1 1) (some 2)) =
      (.expiryOnly, ⟨0, 0, 10, 10, 1, -1, 10, 10⟩) := by decide +kernel

/-- 本金 20，旧约两张支出 10（旧约建仓时容量至少两张），到期现金 10。
新约容量一张不能续两张；减量一张不能自动沿用两张授权；容量未知也不放行。 -/
def two : Book := ⟨2, 0, 10, 0, 0, 10, 20, 0⟩

example :
    (run terms (fixing 1) two (order 2) (market (order 2) (some 1))) =
      (.expiryOnly, ⟨0, 0, 10, 0, 1, 9, 20, 0⟩) ∧
    (run terms (fixing 1) two (order 1) (market (order 2) (some 1))).1 = .expiryOnly ∧
    (run terms (fixing 1) two (order 1) (market (order 1) none)).1 = .expiryOnly ∧
    (run terms (fixing 1) two (order 1) (market (order 1) (some 1))) =
      (.paired, ⟨0, 1, 11, 0, 1, 8, 20, 0⟩) := by decide +kernel

/- 两张一手、容量四张：买两张时，成交后余三张则拒买，余四张则买成。
改买一张虽能把目标仓凑齐两张，委托量自身不整手，仍只结算。 -/
example :
    let held : Book := ⟨2, 1, 11, 0, 0, 10, 21, 0⟩
    let m := { market (order 2) (some 4) with lot := 2 }
    let one := { market (order 1) (some 4) with lot := 2 }
    run terms (fixing 1) held (order 2) m =
      (.expiryOnly, ⟨0, 1, 11, 0, 1, 9, 21, 0⟩) ∧
    run terms (fixing 1) { held with newN := 2 } (order 2) m =
      (.paired, ⟨0, 4, 13, 0, 1, 7, 21, 0⟩) ∧
    run terms (fixing 1) held (order 1) one =
      (.expiryOnly, ⟨0, 1, 11, 0, 1, 9, 21, 0⟩) := by decide +kernel

example :
    run terms (fixing 1) (entry 0) (order 1) {market (order 1) (some 2) with permitted := none} =
      (.expiryOnly, ⟨0, 0, 10, 10, 1, 9, 10, 0⟩) ∧
    run terms {fixing 1 with maturity := 9} (entry 0) (order 1) (market (order 1) (some 2)) =
      (.ignored, entry 0) := by decide +kernel

/- 正内在值对照：即便没有续买授权，旧约回款 20 与整笔结算费 1 均须入账。 -/
example :
    run terms {fixing 1 with spot := 110} two (order 2)
      {market (order 2) (some 2) with permitted := none} =
      (.expiryOnly, ⟨0, 0, 10, 20, 1, 29, 20, 0⟩) := by decide +kernel

end
end ChanLab.Fin.ExpiryRenewal.Witness
