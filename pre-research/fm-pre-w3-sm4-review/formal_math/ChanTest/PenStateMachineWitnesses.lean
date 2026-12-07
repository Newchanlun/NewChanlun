module

public import Chan.Defs.Base.Pen

/-!
# 笔在线状态转移见证（#2596）

本模块给出 `Chan.Defs.Base.penOnlineState` 在老笔规则与取早破平下的三条具体点价序列见证。
-/

@[expose] public section

namespace ChanTest.PenStateMachineWitnesses

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

/-- 点价合并 K 线列 `ps` 追加点价 `p`：整列无包含，老笔规则、取早破平下追加前状态为 `s`、追加后状态为 `t`。 -/
def jump (ps : List Nat) (p : Nat) (s t : PenOnlineState) : Bool :=
  let bar : Nat → Nat → MergedBar Nat :=
    fun v i => MergedBar.singleton ⟨v, v, Nat.le_refl v⟩ i
  let xs : List (MergedBar Nat) := ps.zipIdx.map fun (v, i) => bar v i
  let ys : List (MergedBar Nat) := xs ++ [bar p ps.length]
  decide (IsInclusionFree ys) &&
    penOnlineState oldPenRule xs .preferEarlier == some s &&
    penOnlineState oldPenRule ys .preferEarlier == some t

/-- `(1,1)` 追加一根后直接到 `(-1,1)`：点价 `[2,1,2]` 追加 `0`。 -/
theorem up_extending_to_down_extending :
    jump [2, 1, 2] 0 ⟨.up, .extending⟩ ⟨.down, .extending⟩ = true := by
  decide

/-- `(-1,1)` 追加一根后直接到 `(1,1)`：点价 `[0,1,0]` 追加 `2`。 -/
theorem down_extending_to_up_extending :
    jump [0, 1, 0] 2 ⟨.down, .extending⟩ ⟨.up, .extending⟩ = true := by
  decide

/-- 新根没有跌破旧底 `0`，状态仍由 `(1,1)` 直接到 `(-1,1)`：点价 `[1,0,1,2,3,4]` 追加 `3`。 -/
theorem up_extending_to_down_extending_without_break :
    jump [1, 0, 1, 2, 3, 4] 3 ⟨.up, .extending⟩ ⟨.down, .extending⟩ = true := by
  decide

end ChanTest.PenStateMachineWitnesses
