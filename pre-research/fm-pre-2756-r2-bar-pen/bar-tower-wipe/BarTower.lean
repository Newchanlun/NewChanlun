import Chan.Defs.Base.Instance
import Chan.Defs.Level.CarryNine
import ChanLab.Proved.Tower.Prefix
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level ChanLab.Tower
namespace R2.BarTower
def interp : List Nat → List Nat
  | a :: b :: rest =>
    let leg := if a ≤ b then (List.range (b - a)).map (fun t => a + t)
      else (List.range (a - b)).map (fun t => a - t)
    leg ++ interp (b :: rest)
  | [a] => [a]
  | [] => []

/-- 放大 `s` 倍的撤销族价格列（转折价 1、5、9、13、17 乘 `s`，尖峰 `17s + 1`，新低 0，回抽 1），
与反例先行 `WF1E61CexC.collapseValsS` 逐字相同；`s = 1` 与起草件 `collapseVals` 逐项相同。 -/
def collapseValsS (s m : Nat) : List Nat :=
  interp ([5 * s, s] ++ (List.range m).flatMap (fun _ => [9, 5, 13, 9, 17, 9, 13, 5, 9, 1].map (· * s)) ++
    [17 * s]) ++ [17 * s + 1, 0, 1]

/-- 真实单价 K 线；平移一档，使整条行情严格为正。 -/
def pt (n : Nat) : Bar Int := ⟨n+1,n+1,le_rfl⟩
def b (m : Nat) : List (Bar Int) := (collapseValsS 1 m).map (fun n => pt n)
def base (h : List (Bar Int)) := ((segmentBase ⟨.up⟩ oldPenRule 0 .main).build h).seq
def rows (h : List (Bar Int)) := confirmedCuts (carryNineRule CarryNineParams.default) .firstSegment (base h)

def old : List (Bar Int) := (b 5).dropLast
def extra : Bar Int := pt 1
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
theorem history : old.length = 343 ∧ old ++ [extra] = b 5 := by decide +kernel
theorem before : rows old = [[0, 9]] := by decide +kernel
theorem after : rows (b 5) = [] := by decide +kernel
/-- 同一前缀的确认切点 (0,9) 可被一根真实 K 线撤回。 -/
theorem vanishes : rows old = [[0,9]] ∧ rows (old ++ [extra]) = [] :=
  ⟨before, by rw [history.2, after]⟩
#print axioms history
#print axioms before
#print axioms after
#print axioms vanishes
end R2.BarTower
