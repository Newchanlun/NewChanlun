module

public import ChanLab.Proved.Signal.FirstPointReachability

/-!
# 已否证：默认九段规则 `R` 深度 0 规范切点行上任意持证账本的 `firstPoint` 恒假（#2634 猜想 11）

陈述 `CarryFirstPointAlwaysFalse` 断言：对默认九段规则 `R := carryNineRule CarryNineParams.default`、
深度 0 及规范切点行 `0 :: walkRow R 0 xs [] 0`，任何持证 `Decomposition Nat` 上主线 `firstPoint`
（取幅度代理 `ampStrengthNat`）恒为 `false`。

该陈述被 12 段 `Zigzag Nat` 见证 `carryFirstBuyWitness12`（价位 `[26, 40, 28, 38, 24, 25, 1, 7, 4, 6, 5, 26, 3]`）
与合法分解 `carryFirstBuyDecomp12` 否证：规范行 `[0, 12]` 切出途径二扩张块，账本在块内登记前枢 `[0, 4)`
与截短后枢 `[6, 10)` 仍满足 `Finished.accounted`，两枢教义外缘严格下移，末段 `xs[11]` 相对连接段 `xs[5]`
幅度衰减且穿破后枢下沿，从而主线 `firstPoint = true`。
与之对照，锁定最大延伸口径 `.maxExt` 后 `carry_maxExt_depth0_firstPoint_false` 成立。
-/

namespace ChanLab.Signal

open Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal ChanLab.Tower

@[expose] public section

/-- 被否证陈述：默认九段规则 `R` 下，深度 0 规范切点行的任意持证分解均使主线 `firstPoint` 为假。 -/
def CarryFirstPointAlwaysFalse : Prop :=
  ∀ (z : Zigzag Nat) (d : Decomposition Nat) (cut : Nat),
    d.depth = 0 →
    d.rule = carryNineRule CarryNineParams.default →
    d.steps = z.toAltSeq.items →
    d.marks = 0 :: walkRow (carryNineRule CarryNineParams.default) 0 z.toAltSeq.items [] 0 →
    firstPoint d ampStrengthNat .up cut = false

end

public section

/-- 内核否定证明：以 12 段折线 `carryFirstBuyWitness12` 与合法分解 `carryFirstBuyDecomp12` 否证 `CarryFirstPointAlwaysFalse`。 -/
theorem CarryFirstPointAlwaysFalse_refuted : ¬ CarryFirstPointAlwaysFalse := by
  intro h
  have hw := carry_depth0_firstPoint_reachable_general
  have hf := h carryFirstBuyWitness12 carryFirstBuyDecomp12 12 rfl rfl rfl hw.2.1
  rw [hw.2.2] at hf
  cases hf

end

end ChanLab.Signal
