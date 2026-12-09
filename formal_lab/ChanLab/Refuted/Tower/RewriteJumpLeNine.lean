module

public import ChanLab.Proved.Tower.StopLossCases

/-!
# 已否证：失效后切点最远挪动上界 `D = 9` 不成立（#2634 猜想第二批甲，猜想 5 锐度）

14 段最小见证 `delayNineWitness14` 及其 13 段前缀 `delayNineWitness13` 上，
首块尾由 `4` 改写为 `14`，跳距恰为 `14 - 4 = 10 > 9`。
结合 `rewrite_head_jump_le_ten_zigzag` 与 `walkRow_idx_jump_le_ten_zigzag`，精确最小常数 `D = 10`。
-/

namespace ChanLab.Tower

open Chan.Defs.Alt Chan.Defs.Level

@[expose] public section

/-- 被否证陈述：共端交替段列上默认九段规则首块尾被改写时，跳距 `j' - j` 至多为 9。 -/
def RewriteJumpLeNine : Prop :=
  ∀ (xs ys : Zigzag Nat) (j j' : Nat),
    xs.toAltSeq.items <+: ys.toAltSeq.items →
    (walkRow (carryNineRule CarryNineParams.default) 0 xs.toAltSeq.items [] 0).head? = some j →
    (walkRow (carryNineRule CarryNineParams.default) 0 ys.toAltSeq.items [] 0).head? = some j' →
    j ≠ j' →
    j' - j ≤ 9

end

public section

/-- 内核否定证明：以 14 段最小见证 `delayNineWitness14`（`4 → 14`）否证 `RewriteJumpLeNine`。 -/
theorem RewriteJumpLeNine_refuted : ¬ RewriteJumpLeNine := by
  intro h
  have hwit := rewriteJumpTenWitness14_kernel
  have hle := h delayNineWitness13 delayNineWitness14 4 14 hwit.1 hwit.2.1 hwit.2.2.1 (by omega)
  omega

end

end ChanLab.Tower
