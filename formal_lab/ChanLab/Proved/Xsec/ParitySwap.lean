module

public import Mathlib.Data.List.Basic

/-! # 在同一公开前缀上区分比价变动、地位确认与政策

009:30 说比价关系的变动可以构成买卖系统。073:48 用市值与外生行业地位的关系寻找
低估，073:44 用可见的地位改变迹象触发换股，且允许先卖后买。这里选用严格倒挂作
观察量，并允许政策自行选用它：倒挂既不证明行业地位改变，也不等于已经成交。
073:42 的 70%/30% 是举例；本模型没有固定仓位比例。
-/

namespace ChanLab.Xsec.ParitySwap

@[expose] public section

structure Quote where
  a : ℕ
  b : ℕ
  deriving DecidableEq, Repr

/-- 同行业两股的公开观察。aheadB 与 changeToB 来自外部披露，不由价格推算。 -/
structure Observation where
  px : Quote
  sharesA : ℕ
  sharesB : ℕ
  aheadB : Bool          -- 当拍外部地位评估，不从报价倒算
  changeToB : Bool       -- 当拍可见的、指向 B 的明显行业地位改变迹象
  deriving DecidableEq, Repr

/-- B 的行业地位更高，但按当拍价格和股本计算的公司市值严格更低。 -/
def gap (o : Observation) : Bool :=
  o.aheadB && decide (o.px.b * o.sharesB < o.px.a * o.sharesA)

/-- 倒挂状态发生变化，包含出现和消失；没有前拍时不报变动。 -/
def gapMoved (previous : Option Observation) (now : Observation) : Bool :=
  match previous with
  | none => false
  | some prev => gap prev != gap now

/-- 政策在实验开始前固定；读取完整公开报告而不是成交回报。数量单位由消费方给出。 -/
structure Policy (R : Type) where
  offer : List R → R → ℕ
  enter : List R → R → Bool

structure Decision where
  inverted : Bool
  moved : Bool
  confirmed : Bool
  offered : ℕ
  enter : Bool
  deriving DecidableEq, Repr

/-- 对同一公开前缀同时读取倒挂变动、地位改变迹象及外生政策。 -/
def readDecision {R : Type} (observe : R → Observation) (policy : Policy R)
    (seen : List R) (now : R) : Decision :=
  let o := observe now
  ⟨gap o, gapMoved (seen.getLast?.map observe) o, o.changeToB,
   policy.offer seen now, policy.enter seen now⟩

/-- 仅供观察阶段签发新卖单；已经授权的订单另由其状态保存。 -/
def Decision.newSell (d : Decision) : Option ℕ :=
  if d.confirmed = true ∧ 0 < d.offered then some d.offered else none

/-- 新授权等价于当拍确认与政策的正额度。倒挂可以进入政策，但不是另一张授权。 -/
theorem newSell_iff {R : Type} (observe : R → Observation) (p : Policy R)
    (seen : List R) (now : R) (q : ℕ) :
    (readDecision observe p seen now).newSell = some q ↔
    (observe now).changeToB = true ∧ 0 < q ∧ p.offer seen now = q := by
  cases hc : (observe now).changeToB <;> cases hn : p.offer seen now <;>
    simp [readDecision, Decision.newSell, hc, hn] <;> omega

/-- 相同公开行情和政策下，严格倒挂的读数变化，恰指前后两拍的地位／市值倒挂不同。 -/
theorem moved_iff {R : Type} (observe : R → Observation) (p : Policy R)
    (seen : List R) (now : R) :
    (readDecision observe p seen now).moved = true ↔
      ∃ prev, seen.getLast? = some prev ∧ gap (observe prev) ≠ gap (observe now) := by
  cases hp : seen.getLast? <;> simp [readDecision, gapMoved, hp]

end

end ChanLab.Xsec.ParitySwap
