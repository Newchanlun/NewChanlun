module
import MapModels
meta import MapModels
meta import Mathlib.Logic.Equiv.Defs
meta import Mathlib.Order.OrderDual
open FM12 Chan.Defs.Order Chan.Defs.Path
set_option linter.unusedVariables false
local instance {n : Nat} (s : OrderDual (Fin n) → Prop) [hs : DecidablePred s] : Decidable (∃ p, s p) := by
  letI hd : DecidablePred (fun p : Fin n => s (OrderDual.toDual p)) := fun p => hs (OrderDual.toDual p)
  exact inferInstanceAs (Decidable (∃ p : Fin n, s (OrderDual.toDual p)))
def test1 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    live := live + 1
    if !decide (a.contains a) then bad := bad + 1
  return (live,bad)
#eval (test1 1, test1 2, test1 3, test1 4)
def rev1 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    live := live + 1
    if !decide (a.contains a) then bad := bad + 1
  return (live,bad)
#eval (rev1 1, rev1 2, rev1 3, rev1 4)
def test2 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      for c in bs0 do
        if hab : a.contains b then
          if hbc : b.contains c then
            live := live + 1
            if !decide (a.contains c) then bad := bad + 1
  return (live,bad)
#eval (test2 1, test2 2, test2 3, test2 4)
def rev2 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      for c in bs0 do
        if hab : a.contains b then
          if hbc : b.contains c then
            live := live + 1
            if !decide (a.contains c) then bad := bad + 1
  return (live,bad)
#eval (rev2 1, rev2 2, rev2 3, rev2 4)
def test3 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      if hab : a.contains b then
        if hba : b.contains a then
          live := live + 1
          if !decide (a = b) then bad := bad + 1
  return (live,bad)
#eval (test3 1, test3 2, test3 3, test3 4)
def rev3 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      if hab : a.contains b then
        if hba : b.contains a then
          live := live + 1
          if !decide (a = b) then bad := bad + 1
  return (live,bad)
#eval (rev3 1, rev3 2, rev3 3, rev3 4)
def test4 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    live := live + 1
    if !decide (¬ a.strictUp a) then bad := bad + 1
  return (live,bad)
#eval (test4 1, test4 2, test4 3, test4 4)
def rev4 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    live := live + 1
    if !decide (¬ a.strictUp a) then bad := bad + 1
  return (live,bad)
#eval (rev4 1, rev4 2, rev4 3, rev4 4)
def test5 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      for c in bs0 do
        if hab : a.strictUp b then
          if hbc : b.strictUp c then
            live := live + 1
            if !decide (a.strictUp c) then bad := bad + 1
  return (live,bad)
#eval (test5 1, test5 2, test5 3, test5 4)
def rev5 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      for c in bs0 do
        if hab : a.strictUp b then
          if hbc : b.strictUp c then
            live := live + 1
            if !decide (a.strictUp c) then bad := bad + 1
  return (live,bad)
#eval (rev5 1, rev5 2, rev5 3, rev5 4)
def test6 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      live := live + 1
      if !decide (a.contains b ∨ b.contains a ∨ a.strictUp b ∨ a.strictDown b) then bad := bad + 1
  return (live,bad)
#eval (test6 1, test6 2, test6 3, test6 4)
def rev6 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      live := live + 1
      if !decide (a.contains b ∨ b.contains a ∨ a.strictUp b ∨ a.strictDown b) then bad := bad + 1
  return (live,bad)
#eval (rev6 1, rev6 2, rev6 3, rev6 4)
def test7 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      if h : a.strictUp b then
        live := live + 1
        if !decide (¬ a.contains b ∧ ¬ b.contains a ∧ ¬ a.strictDown b) then bad := bad + 1
  return (live,bad)
#eval (test7 1, test7 2, test7 3, test7 4)
def rev7 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      if h : a.strictUp b then
        live := live + 1
        if !decide (¬ a.contains b ∧ ¬ b.contains a ∧ ¬ a.strictDown b) then bad := bad + 1
  return (live,bad)
#eval (rev7 1, rev7 2, rev7 3, rev7 4)
def test8 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for b in bs0 do
    live := live + 1
    if !decide (Bar.ofNonemptyInterval b.toNonemptyInterval = b) then bad := bad + 1
  return (live,bad)
#eval (test8 1, test8 2, test8 3, test8 4)
def rev8 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for b in bs0 do
    live := live + 1
    if !decide (Bar.ofNonemptyInterval b.toNonemptyInterval = b) then bad := bad + 1
  return (live,bad)
#eval (rev8 1, rev8 2, rev8 3, rev8 4)
def test9 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for b in bs0.map (fun v => (⟨(v.lo,v.hi),v.ordered⟩ : NonemptyInterval _)) do
    live := live + 1
    if !decide ((Bar.ofNonemptyInterval b).toNonemptyInterval = b) then bad := bad + 1
  return (live,bad)
#eval (test9 1, test9 2, test9 3, test9 4)
def rev9 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for b in bs0.map (fun v => (⟨(v.lo,v.hi),v.ordered⟩ : NonemptyInterval _)) do
    live := live + 1
    if !decide ((Bar.ofNonemptyInterval b).toNonemptyInterval = b) then bad := bad + 1
  return (live,bad)
#eval (rev9 1, rev9 2, rev9 3, rev9 4)
def test10 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      live := live + 1
      if !decide (overlaps a b ↔ ∃ p, (a.lo ≤ p ∧ p ≤ a.hi) ∧ (b.lo ≤ p ∧ p ≤ b.hi)) then bad := bad + 1
  return (live,bad)
#eval (test10 1, test10 2, test10 3, test10 4)
def rev10 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      live := live + 1
      if !decide (overlaps a b ↔ ∃ p, (a.lo ≤ p ∧ p ≤ a.hi) ∧ (b.lo ≤ p ∧ p ≤ b.hi)) then bad := bad + 1
  return (live,bad)
#eval (rev10 1, rev10 2, rev10 3, rev10 4)
def test11 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      live := live + 1
      if !decide (overlaps a b ↔ a.lo ≤ b.hi ∧ b.lo ≤ a.hi) then bad := bad + 1
  return (live,bad)
#eval (test11 1, test11 2, test11 3, test11 4)
def rev11 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      live := live + 1
      if !decide (overlaps a b ↔ a.lo ≤ b.hi ∧ b.lo ≤ a.hi) then bad := bad + 1
  return (live,bad)
#eval (rev11 1, rev11 2, rev11 3, rev11 4)
def test12 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    live := live + 1
    if !decide (overlaps a a) then bad := bad + 1
  return (live,bad)
#eval (test12 1, test12 2, test12 3, test12 4)
def rev12 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    live := live + 1
    if !decide (overlaps a a) then bad := bad + 1
  return (live,bad)
#eval (rev12 1, rev12 2, rev12 3, rev12 4)
def test13 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      live := live + 1
      if !decide (overlaps a b ↔ overlaps b a) then bad := bad + 1
  return (live,bad)
#eval (test13 1, test13 2, test13 3, test13 4)
def rev13 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      live := live + 1
      if !decide (overlaps a b ↔ overlaps b a) then bad := bad + 1
  return (live,bad)
#eval (rev13 1, rev13 2, rev13 3, rev13 4)
def test14 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      if h : a.contains b then
        live := live + 1
        if !decide (overlaps a b) then bad := bad + 1
  return (live,bad)
#eval (test14 1, test14 2, test14 3, test14 4)
def rev14 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      if h : a.contains b then
        live := live + 1
        if !decide (overlaps a b) then bad := bad + 1
  return (live,bad)
#eval (rev14 1, rev14 2, rev14 3, rev14 4)
def test15 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      if h : a.hi = b.lo then
        live := live + 1
        if !decide (overlaps a b) then bad := bad + 1
  return (live,bad)
#eval (test15 1, test15 2, test15 3, test15 4)
def rev15 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      if h : a.hi = b.lo then
        live := live + 1
        if !decide (overlaps a b) then bad := bad + 1
  return (live,bad)
#eval (rev15 1, rev15 2, rev15 3, rev15 4)
def test16 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      live := live + 1
      if !decide (overlaps a b ↔ ¬ gapUp a b ∧ ¬ gapDown a b) then bad := bad + 1
  return (live,bad)
#eval (test16 1, test16 2, test16 3, test16 4)
def rev16 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      live := live + 1
      if !decide (overlaps a b ↔ ¬ gapUp a b ∧ ¬ gapDown a b) then bad := bad + 1
  return (live,bad)
#eval (rev16 1, rev16 2, rev16 3, rev16 4)
def test17 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      if h : gapUp a b then
        live := live + 1
        if !decide (¬ gapDown a b) then bad := bad + 1
  return (live,bad)
#eval (test17 1, test17 2, test17 3, test17 4)
def rev17 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      if h : gapUp a b then
        live := live + 1
        if !decide (¬ gapDown a b) then bad := bad + 1
  return (live,bad)
#eval (rev17 1, rev17 2, rev17 3, rev17 4)
def test18 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      if h : gapUp a b then
        live := live + 1
        if !decide (a.strictUp b) then bad := bad + 1
  return (live,bad)
#eval (test18 1, test18 2, test18 3, test18 4)
def rev18 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      if h : gapUp a b then
        live := live + 1
        if !decide (a.strictUp b) then bad := bad + 1
  return (live,bad)
#eval (rev18 1, rev18 2, rev18 3, rev18 4)
def test19 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      for p in ps do
        if h : overlaps a b then
          live := live + 1
          if !decide (((interInterval a b h).lo ≤ p ∧ p ≤ (interInterval a b h).hi) ↔ (a.lo ≤ p ∧ p ≤ a.hi) ∧ (b.lo ≤ p ∧ p ≤ b.hi)) then bad := bad + 1
  return (live,bad)
#eval (test19 1, test19 2, test19 3, test19 4)
def rev19 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      for p in ps do
        if h : overlaps a b then
          live := live + 1
          if !decide (((interInterval a b h).lo ≤ p ∧ p ≤ (interInterval a b h).hi) ↔ (a.lo ≤ p ∧ p ≤ a.hi) ∧ (b.lo ≤ p ∧ p ≤ b.hi)) then bad := bad + 1
  return (live,bad)
#eval (rev19 1, rev19 2, rev19 3, rev19 4)
def test20 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      if h : overlaps a b then
        live := live + 1
        if !decide (a.contains (interInterval a b h) ∧ b.contains (interInterval a b h)) then bad := bad + 1
  return (live,bad)
#eval (test20 1, test20 2, test20 3, test20 4)
def rev20 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      if h : overlaps a b then
        live := live + 1
        if !decide (a.contains (interInterval a b h) ∧ b.contains (interInterval a b h)) then bad := bad + 1
  return (live,bad)
#eval (rev20 1, rev20 2, rev20 3, rev20 4)
def test21 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      for c in bs0 do
        if h : overlaps a b then
          if hac : a.contains c then
            if hbc : b.contains c then
              live := live + 1
              if !decide ((interInterval a b h).contains c) then bad := bad + 1
  return (live,bad)
#eval (test21 1, test21 2, test21 3, test21 4)
def rev21 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      for c in bs0 do
        if h : overlaps a b then
          if hac : a.contains c then
            if hbc : b.contains c then
              live := live + 1
              if !decide ((interInterval a b h).contains c) then bad := bad + 1
  return (live,bad)
#eval (rev21 1, rev21 2, rev21 3, rev21 4)
def test22 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      live := live + 1
      if !decide (overlapsList a bs ↔ ∃ p, (a.lo ≤ p ∧ p ≤ a.hi) ∧ ∀ b ∈ bs, b.lo ≤ p ∧ p ≤ b.hi) then bad := bad + 1
  return (live,bad)
#eval (test22 1, test22 2, test22 3, test22 4)
def rev22 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      live := live + 1
      if !decide (overlapsList a bs ↔ ∃ p, (a.lo ≤ p ∧ p ≤ a.hi) ∧ ∀ b ∈ bs, b.lo ≤ p ∧ p ≤ b.hi) then bad := bad + 1
  return (live,bad)
#eval (rev22 1, rev22 2, rev22 3, rev22 4)
def test23 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      live := live + 1
      if !decide (overlapsList a bs ↔ ∀ x ∈ a :: bs, ∀ y ∈ a :: bs, x.lo ≤ y.hi) then bad := bad + 1
  return (live,bad)
#eval (test23 1, test23 2, test23 3, test23 4)
def rev23 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      live := live + 1
      if !decide (overlapsList a bs ↔ ∀ x ∈ a :: bs, ∀ y ∈ a :: bs, x.lo ≤ y.hi) then bad := bad + 1
  return (live,bad)
#eval (rev23 1, rev23 2, rev23 3, rev23 4)
def test24 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      live := live + 1
      if !decide (overlapsList a bs ↔ ∀ x ∈ a :: bs, ∀ y ∈ a :: bs, overlaps x y) then bad := bad + 1
  return (live,bad)
#eval (test24 1, test24 2, test24 3, test24 4)
def rev24 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      live := live + 1
      if !decide (overlapsList a bs ↔ ∀ x ∈ a :: bs, ∀ y ∈ a :: bs, overlaps x y) then bad := bad + 1
  return (live,bad)
#eval (rev24 1, rev24 2, rev24 3, rev24 4)
def test25 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    live := live + 1
    if !decide (overlapsList a []) then bad := bad + 1
  return (live,bad)
#eval (test25 1, test25 2, test25 3, test25 4)
def rev25 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    live := live + 1
    if !decide (overlapsList a []) then bad := bad + 1
  return (live,bad)
#eval (rev25 1, rev25 2, rev25 3, rev25 4)
def test26 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      live := live + 1
      if !decide (overlapsList a [b] ↔ overlaps a b) then bad := bad + 1
  return (live,bad)
#eval (test26 1, test26 2, test26 3, test26 4)
def rev26 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for b in bs0 do
      live := live + 1
      if !decide (overlapsList a [b] ↔ overlaps a b) then bad := bad + 1
  return (live,bad)
#eval (rev26 1, rev26 2, rev26 3, rev26 4)
def test27 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      for ys in ((permutations (a :: bs)).eraseDups) do
        if let c :: ds := ys then
          if h : (a :: bs).Perm (c :: ds) then
            live := live + 1
            if !decide (overlapsList a bs ↔ overlapsList c ds) then bad := bad + 1
  return (live,bad)
#eval (test27 1, test27 2, test27 3, test27 4)
def rev27 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      for ys in ((permutations (a :: bs)).eraseDups) do
        if let c :: ds := ys then
          if h : (a :: bs).Perm (c :: ds) then
            live := live + 1
            if !decide (overlapsList a bs ↔ overlapsList c ds) then bad := bad + 1
  return (live,bad)
#eval (rev27 1, rev27 2, rev27 3, rev27 4)
def test28 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      for ys in (lists (a :: bs).eraseDups 4) do
        if let c :: ds := ys then
          if h : ∀ x ∈ c :: ds, x ∈ a :: bs then
            if hab : overlapsList a bs then
              live := live + 1
              if !decide (overlapsList c ds) then bad := bad + 1
  return (live,bad)
#eval (test28 1, test28 2, test28 3, test28 4)
def rev28 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      for ys in (lists (a :: bs).eraseDups 4) do
        if let c :: ds := ys then
          if h : ∀ x ∈ c :: ds, x ∈ a :: bs then
            if hab : overlapsList a bs then
              live := live + 1
              if !decide (overlapsList c ds) then bad := bad + 1
  return (live,bad)
#eval (rev28 1, rev28 2, rev28 3, rev28 4)
def test29 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for bs in ls do
    live := live + 1
    if !decide (overlapsList? bs ↔ bs ≠ [] ∧ ∃ p, ∀ b ∈ bs, b.lo ≤ p ∧ p ≤ b.hi) then bad := bad + 1
  return (live,bad)
#eval (test29 1, test29 2, test29 3, test29 4)
def rev29 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for bs in ls do
    live := live + 1
    if !decide (overlapsList? bs ↔ bs ≠ [] ∧ ∃ p, ∀ b ∈ bs, b.lo ≤ p ∧ p ≤ b.hi) then bad := bad + 1
  return (live,bad)
#eval (rev29 1, rev29 2, rev29 3, rev29 4)
def test30 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      live := live + 1
      if !decide ((hullInterval a bs).contains a) then bad := bad + 1
  return (live,bad)
#eval (test30 1, test30 2, test30 3, test30 4)
def rev30 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      live := live + 1
      if !decide ((hullInterval a bs).contains a) then bad := bad + 1
  return (live,bad)
#eval (rev30 1, rev30 2, rev30 3, rev30 4)
def test31 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      for b in bs0 do
        if hb : b ∈ bs then
          live := live + 1
          if !decide ((hullInterval a bs).contains b) then bad := bad + 1
  return (live,bad)
#eval (test31 1, test31 2, test31 3, test31 4)
def rev31 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      for b in bs0 do
        if hb : b ∈ bs then
          live := live + 1
          if !decide ((hullInterval a bs).contains b) then bad := bad + 1
  return (live,bad)
#eval (rev31 1, rev31 2, rev31 3, rev31 4)
def test32 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for c in bs0 do
      for bs in ls do
        if hca : c.contains a then
          if hcb : ∀ b ∈ bs, c.contains b then
            live := live + 1
            if !decide (c.contains (hullInterval a bs)) then bad := bad + 1
  return (live,bad)
#eval (test32 1, test32 2, test32 3, test32 4)
def rev32 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for c in bs0 do
      for bs in ls do
        if hca : c.contains a then
          if hcb : ∀ b ∈ bs, c.contains b then
            live := live + 1
            if !decide (c.contains (hullInterval a bs)) then bad := bad + 1
  return (live,bad)
#eval (rev32 1, rev32 2, rev32 3, rev32 4)
def test33 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      live := live + 1
      if !decide (∃ x ∈ a :: bs, (hullInterval a bs).lo = x.lo) then bad := bad + 1
  return (live,bad)
#eval (test33 1, test33 2, test33 3, test33 4)
def rev33 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      live := live + 1
      if !decide (∃ x ∈ a :: bs, (hullInterval a bs).lo = x.lo) then bad := bad + 1
  return (live,bad)
#eval (rev33 1, rev33 2, rev33 3, rev33 4)
def test34 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      live := live + 1
      if !decide (∃ x ∈ a :: bs, (hullInterval a bs).hi = x.hi) then bad := bad + 1
  return (live,bad)
#eval (test34 1, test34 2, test34 3, test34 4)
def rev34 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      live := live + 1
      if !decide (∃ x ∈ a :: bs, (hullInterval a bs).hi = x.hi) then bad := bad + 1
  return (live,bad)
#eval (rev34 1, rev34 2, rev34 3, rev34 4)
def test35 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      for ys in ((permutations (a :: bs)).eraseDups) do
        if let c :: ds := ys then
          if h : (a :: bs).Perm (c :: ds) then
            live := live + 1
            if !decide (hullInterval a bs = hullInterval c ds) then bad := bad + 1
  return (live,bad)
#eval (test35 1, test35 2, test35 3, test35 4)
def rev35 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in bs0 do
    for bs in ls do
      for ys in ((permutations (a :: bs)).eraseDups) do
        if let c :: ds := ys then
          if h : (a :: bs).Perm (c :: ds) then
            live := live + 1
            if !decide (hullInterval a bs = hullInterval c ds) then bad := bad + 1
  return (live,bad)
#eval (rev35 1, rev35 2, rev35 3, rev35 4)
def test36 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for b in cs do
      live := live + 1
      if !decide ((relPos a b).Holds a b) then bad := bad + 1
  return (live,bad)
#eval (test36 1, test36 2, test36 3, test36 4)
def rev36 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for b in cs do
      live := live + 1
      if !decide ((relPos a b).Holds a b) then bad := bad + 1
  return (live,bad)
#eval (rev36 1, rev36 2, rev36 3, rev36 4)
def test37 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for b in cs do
      for k in labels do
        if h : k.Holds a b then
          live := live + 1
          if !decide (relPos a b = k) then bad := bad + 1
  return (live,bad)
#eval (test37 1, test37 2, test37 3, test37 4)
def rev37 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for b in cs do
      for k in labels do
        if h : k.Holds a b then
          live := live + 1
          if !decide (relPos a b = k) then bad := bad + 1
  return (live,bad)
#eval (rev37 1, rev37 2, rev37 3, rev37 4)
def test38 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for b in cs do
      for k in labels do
        live := live + 1
        if !decide (k.Holds a b ↔ relPos a b = k) then bad := bad + 1
  return (live,bad)
#eval (test38 1, test38 2, test38 3, test38 4)
def rev38 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for b in cs do
      for k in labels do
        live := live + 1
        if !decide (k.Holds a b ↔ relPos a b = k) then bad := bad + 1
  return (live,bad)
#eval (rev38 1, rev38 2, rev38 3, rev38 4)
def test39 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for b in cs do
      live := live + 1
      if !decide (relPos b a = swap (relPos a b)) then bad := bad + 1
  return (live,bad)
#eval (test39 1, test39 2, test39 3, test39 4)
def rev39 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for b in cs do
      live := live + 1
      if !decide (relPos b a = swap (relPos a b)) then bad := bad + 1
  return (live,bad)
#eval (rev39 1, rev39 2, rev39 3, rev39 4)
def test40 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    live := live + 1
    if !decide (relPos a a = .coresOverlap) then bad := bad + 1
  return (live,bad)
#eval (test40 1, test40 2, test40 3, test40 4)
def rev40 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    live := live + 1
    if !decide (relPos a a = .coresOverlap) then bad := bad + 1
  return (live,bad)
#eval (rev40 1, rev40 2, rev40 3, rev40 4)
def test41 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for b in cs do
      live := live + 1
      if !decide (relPos a b = .separatedUp ↔ a.hull.hi < b.hull.lo) then bad := bad + 1
  return (live,bad)
#eval (test41 1, test41 2, test41 3, test41 4)
def rev41 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for b in cs do
      live := live + 1
      if !decide (relPos a b = .separatedUp ↔ a.hull.hi < b.hull.lo) then bad := bad + 1
  return (live,bad)
#eval (rev41 1, rev41 2, rev41 3, rev41 4)
def test42 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for b in cs do
      live := live + 1
      if !decide (relPos a b = .expansionUp ↔ a.core.hi < b.core.lo ∧ b.hull.lo ≤ a.hull.hi) then bad := bad + 1
  return (live,bad)
#eval (test42 1, test42 2, test42 3, test42 4)
def rev42 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for b in cs do
      live := live + 1
      if !decide (relPos a b = .expansionUp ↔ a.core.hi < b.core.lo ∧ b.hull.lo ≤ a.hull.hi) then bad := bad + 1
  return (live,bad)
#eval (rev42 1, rev42 2, rev42 3, rev42 4)
def test43 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for b in cs do
      live := live + 1
      if !decide (relPos a b = .coresOverlap ↔ overlaps a.core b.core) then bad := bad + 1
  return (live,bad)
#eval (test43 1, test43 2, test43 3, test43 4)
def rev43 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for b in cs do
      live := live + 1
      if !decide (relPos a b = .coresOverlap ↔ overlaps a.core b.core) then bad := bad + 1
  return (live,bad)
#eval (rev43 1, rev43 2, rev43 3, rev43 4)
def test44 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for b in cs do
      if h : relPos a b = .expansionUp ∨ relPos a b = .expansionDown then
        live := live + 1
        if !decide (overlaps a.hull b.hull) then bad := bad + 1
  return (live,bad)
#eval (test44 1, test44 2, test44 3, test44 4)
def rev44 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for b in cs do
      if h : relPos a b = .expansionUp ∨ relPos a b = .expansionDown then
        live := live + 1
        if !decide (overlaps a.hull b.hull) then bad := bad + 1
  return (live,bad)
#eval (rev44 1, rev44 2, rev44 3, rev44 4)
def test45 (n : Nat) (fs : List (OrderEmb (Fin n) (Fin (n+1)))) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let targets := cores (bars (List.finRange (n+1)))
  let mut live := 0
  let mut bad := 0
  for f in fs do
    for a in cs do
      for a' in targets.filter (fun t => decide (t.core = mapBarEmb f a.core ∧ t.hull = mapBarEmb f a.hull)) do
        for b in cs do
          for b' in targets.filter (fun t => decide (t.core = mapBarEmb f b.core ∧ t.hull = mapBarEmb f b.hull)) do
            live := live + 1
            if !decide (relPos a' b' = relPos a b) then bad := bad + 1
  return (live,bad)
#eval (test45 1 f1, test45 2 f2, test45 3 f3, test45 4 f4)
def rev45 (n : Nat) (fs : List (OrderEmb (OrderDual (Fin n)) (OrderDual (Fin (n+1))))) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let targets := cores (bars ((List.finRange (n+1)).map OrderDual.toDual))
  let mut live := 0
  let mut bad := 0
  for f in fs do
    for a in cs do
      for a' in targets.filter (fun t => decide (t.core = mapBarEmb f a.core ∧ t.hull = mapBarEmb f a.hull)) do
        for b in cs do
          for b' in targets.filter (fun t => decide (t.core = mapBarEmb f b.core ∧ t.hull = mapBarEmb f b.hull)) do
            live := live + 1
            if !decide (relPos a' b' = relPos a b) then bad := bad + 1
  return (live,bad)
#eval (rev45 1 (f1.map dualF), rev45 2 (f2.map dualF), rev45 3 (f3.map dualF), rev45 4 (f4.map dualF))
def test46 (n : Nat) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let targets := cores (bars (ps.map OrderDual.toDual))
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for a' in targets.filter (fun t => decide (t.core = dualBar a.core ∧ t.hull = dualBar a.hull)) do
      for b in cs do
        for b' in targets.filter (fun t => decide (t.core = dualBar b.core ∧ t.hull = dualBar b.hull)) do
          live := live + 1
          if !decide (relPos a' b' = swap (relPos a b)) then bad := bad + 1
  return (live,bad)
#eval (test46 1, test46 2, test46 3, test46 4)
def rev46 (n : Nat) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let targets := cores (bars (ps.map OrderDual.toDual))
  let mut live := 0
  let mut bad := 0
  for a in cs do
    for a' in targets.filter (fun t => decide (t.core = dualBar a.core ∧ t.hull = dualBar a.hull)) do
      for b in cs do
        for b' in targets.filter (fun t => decide (t.core = dualBar b.core ∧ t.hull = dualBar b.hull)) do
          live := live + 1
          if !decide (relPos a' b' = swap (relPos a b)) then bad := bad + 1
  return (live,bad)
#eval (rev46 1, rev46 2, rev46 3, rev46 4)
def test47 (n : Nat) (qs : List (Quantizer (Fin n) (Fin n))) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for q in qs do
    for a in bs0 do
      for b in bs0 do
        if h : a.contains b then
          live := live + 1
          if !decide ((q.mapBar a).contains (q.mapBar b)) then bad := bad + 1
  return (live,bad)
#eval (test47 1 q1, test47 2 q2, test47 3 q3, test47 4 q4)
def rev47 (n : Nat) (qs : List (Quantizer (OrderDual (Fin n)) (OrderDual (Fin n)))) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for q in qs do
    for a in bs0 do
      for b in bs0 do
        if h : a.contains b then
          live := live + 1
          if !decide ((q.mapBar a).contains (q.mapBar b)) then bad := bad + 1
  return (live,bad)
#eval (rev47 1 (q1.map dualQ), rev47 2 (q2.map dualQ), rev47 3 (q3.map dualQ), rev47 4 (q4.map dualQ))
def test48 (n : Nat) (qs : List (Quantizer (Fin n) (Fin n))) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for q in qs do
    for a in bs0 do
      for b in bs0 do
        if h : overlaps a b then
          live := live + 1
          if !decide (overlaps (q.mapBar a) (q.mapBar b)) then bad := bad + 1
  return (live,bad)
#eval (test48 1 q1, test48 2 q2, test48 3 q3, test48 4 q4)
def rev48 (n : Nat) (qs : List (Quantizer (OrderDual (Fin n)) (OrderDual (Fin n)))) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for q in qs do
    for a in bs0 do
      for b in bs0 do
        if h : overlaps a b then
          live := live + 1
          if !decide (overlaps (q.mapBar a) (q.mapBar b)) then bad := bad + 1
  return (live,bad)
#eval (rev48 1 (q1.map dualQ), rev48 2 (q2.map dualQ), rev48 3 (q3.map dualQ), rev48 4 (q4.map dualQ))
def test49 (n : Nat) (qs : List (Quantizer (Fin n) (Fin n))) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for q in qs do
    for a in bs0 do
      for bs in ls do
        if h : overlapsList a bs then
          live := live + 1
          if !decide (overlapsList (q.mapBar a) (bs.map q.mapBar)) then bad := bad + 1
  return (live,bad)
#eval (test49 1 q1, test49 2 q2, test49 3 q3, test49 4 q4)
def rev49 (n : Nat) (qs : List (Quantizer (OrderDual (Fin n)) (OrderDual (Fin n)))) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for q in qs do
    for a in bs0 do
      for bs in ls do
        if h : overlapsList a bs then
          live := live + 1
          if !decide (overlapsList (q.mapBar a) (bs.map q.mapBar)) then bad := bad + 1
  return (live,bad)
#eval (rev49 1 (q1.map dualQ), rev49 2 (q2.map dualQ), rev49 3 (q3.map dualQ), rev49 4 (q4.map dualQ))
def test50 (n : Nat) (qs : List (Quantizer (Fin n) (Fin n))) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for q in qs do
    for a in bs0 do
      for bs in ls do
        live := live + 1
        if !decide (q.mapBar (hullInterval a bs) = hullInterval (q.mapBar a) (bs.map q.mapBar)) then bad := bad + 1
  return (live,bad)
#eval (test50 1 q1, test50 2 q2, test50 3 q3, test50 4 q4)
def rev50 (n : Nat) (qs : List (Quantizer (OrderDual (Fin n)) (OrderDual (Fin n)))) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for q in qs do
    for a in bs0 do
      for bs in ls do
        live := live + 1
        if !decide (q.mapBar (hullInterval a bs) = hullInterval (q.mapBar a) (bs.map q.mapBar)) then bad := bad + 1
  return (live,bad)
#eval (rev50 1 (q1.map dualQ), rev50 2 (q2.map dualQ), rev50 3 (q3.map dualQ), rev50 4 (q4.map dualQ))
def test51 (n : Nat) (qs : List (Quantizer (Fin n) (Fin n))) : Nat × Nat := Id.run do
  let ps := List.finRange n
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for q in qs do
    for a in bs0 do
      for b in bs0 do
        if h : gapUp (q.mapBar a) (q.mapBar b) then
          live := live + 1
          if !decide (gapUp a b) then bad := bad + 1
  return (live,bad)
#eval (test51 1 q1, test51 2 q2, test51 3 q3, test51 4 q4)
def rev51 (n : Nat) (qs : List (Quantizer (OrderDual (Fin n)) (OrderDual (Fin n)))) : Nat × Nat := Id.run do
  let ps := (List.finRange n).map OrderDual.toDual
  let bs0 := bars ps
  let cs := cores bs0
  let ls := lists bs0 3
  let mut live := 0
  let mut bad := 0
  for q in qs do
    for a in bs0 do
      for b in bs0 do
        if h : gapUp (q.mapBar a) (q.mapBar b) then
          live := live + 1
          if !decide (gapUp a b) then bad := bad + 1
  return (live,bad)
#eval (rev51 1 (q1.map dualQ), rev51 2 (q2.map dualQ), rev51 3 (q3.map dualQ), rev51 4 (q4.map dualQ))
