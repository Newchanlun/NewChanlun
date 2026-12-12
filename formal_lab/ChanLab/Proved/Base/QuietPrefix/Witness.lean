module

public import ChanLab.Proved.Base.MixedEntry

/-! 两个七帧入口的取晚反例：锚相同、段行形状相同，实际段对象和点 0 后的空位却不同。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual.QuietPrefix.Witness
open Chan.Defs.Base Chan.Defs.Order Fold Guard

def changed := (MixedEntry.seed 16).set 15 (point 0)
def left42 := changed ++ [point 1, point 1]
def right42 := changed ++ [point 0, point 1]
def normalized (w : List RawBar) := klineNormalize ⟨.up⟩ w
def anchor (w : List RawBar) := Anchor.anchor (stack oldPenRule (normalized w))
def table (w : List RawBar) := rows ⟨.up⟩ .preferLater w
def shape (w : List RawBar) := (table w).map fun s => (s.a.dir,s.endedBy.isSome)

structure Snapshot where
  rawCount : Nat
  phase : MixedEntry.Q
  depth : Nat
  low : Bool
  entry : Option MixedEntry.Q
  anchors : List (Fr (Fin 3))
  marks : List V
  shapes : List (Chan.Defs.Alt.Dir × Bool)
  deriving DecidableEq

def summary (w : List RawBar) : Snapshot :=
  ⟨w.length, MixedEntry.stateAt ⟨.up⟩ w [], (base ⟨.up⟩ w).length, MixedEntry.lowFrames (base ⟨.up⟩ w),
   MixedEntry.admit ⟨.up⟩ w, anchor w, (penPivots oldPenRule (normalized w) .preferLater).map mark, shape w⟩

def room (w : List RawBar) : Option Nat := do
  let x ← (scanLocalFractals (normalized w)).getLast?
  let y ← (anchor w).getLast?
  return x.center - y.center

theorem fortyTwo :
    left42.length = 42 ∧ right42.length = 42 ∧ (base ⟨.up⟩ left42).length = 7 ∧
    summary left42 = summary right42 ∧ [left42,right42].map room = [some 2,some 4] ∧
    [left42,right42].map (fun w => (table w).map fun s => s.a.start.pivot.center) = [[2],[4]] ∧
    table left42 ≠ table right42 ∧
    [left42,right42,left42 ++ [point 0],right42 ++ [point 0]].map shape =
      [[(.down,false)],[(.down,false)],[(.down,false)],[]] := by
  repeat' apply And.intro
  all_goals decide +kernel

theorem noSummary :
    ¬∃ f : _ → Bool, ∀ w : List RawBar, f (summary w) = (table (w ++ [point 0])).isEmpty := by
  rintro ⟨f,h⟩
  have eq := (h left42).symm.trans ((congrArg f fortyTwo.2.2.2.1).trans (h right42))
  exact (show (table (left42 ++ [point 0])).isEmpty ≠ (table (right42 ++ [point 0])).isEmpty by decide +kernel) eq

/-- 每行直接调用一次原生修补；停止时保留最后一条未再改变的链。 -/
def trail (w : List RawBar) (chain : List (Fr (Fin 3))) : Nat → List (List Nat)
  | 0 => [chain.map (·.center)]
  | n+1 => chain.map (·.center) :: (match repairAt oldPenRule .preferLater (normalized w) none chain with
    | none => [] | some t => trail w t n)

def beforeShift := changed ++ [point 0, point 1, point 0, point 1]
def afterShift := beforeShift ++ [point 0]
def shifted (n : Nat) := (List.range 8).map fun i => 5 * (i+1) + (if 8 ≤ n+i then 2 else 0)

/-- 同一锚的有限传播：四次相同修补后，七个相邻位置依次后移，才在首槽前补端。 -/
theorem sevenShifts :
    let a := trail beforeShift (anchor beforeShift) 13
    let b := trail afterShift (anchor afterShift) 13
    anchor beforeShift = anchor afterShift ∧ [beforeShift,afterShift].map room = [some 1,some 2] ∧
    a.take 5 = b.take 5 ∧ a.drop 4 = [shifted 0] ∧
    b.drop 4 = (List.range 8).map shifted ++ [[2,7,12,17,22,27,32,37,42]] ∧
    [beforeShift,afterShift].map shape = [[],[(.down,false)]] := by
  repeat' apply And.intro
  all_goals decide +kernel

end ChanLab.Base.TernaryResidual.QuietPrefix.Witness
