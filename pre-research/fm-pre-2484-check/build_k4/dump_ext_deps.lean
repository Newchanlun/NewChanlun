import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Dedup
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.EventuallyConst
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.OrderDual
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for m in env.header.moduleNames do
    IO.println m.toString
