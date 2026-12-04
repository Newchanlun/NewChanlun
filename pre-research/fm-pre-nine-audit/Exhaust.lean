import ChanExplore.RegroupLaws

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup
namespace Audit
local instance : Inhabited (Seg Nat) := ⟨⟨.up,⟨0,0,by decide⟩,⟨0,1,by decide⟩⟩⟩

abbrev Block := Nat × Nat × Nat  -- 层深、原始块首、原始块尾
structure View where
  rows : List (List Nat) := []
  cc : List Block := []
  l1 : Bool := false
  invalid : Bool := false
  deriving Repr, Inhabited

-- 取唯一最高分，不重复计算 preferred 内部的同一份 ends。
def win (es : List (Nat × Nat)) : Option (Nat × Nat) :=
  es.foldl (fun best p => match best with
    | none => some p
    | some q => if p.2 > q.2 then some p else some q) none

def row (r : BlockRule.{0}) (reg : Bool) (k : Nat) (s : Stage Nat) : List Nat × List Block × Bool := Id.run do
  let mut p := []
  let mut i := 0
  let mut marks := [0]
  let mut cc := []
  for _ in [:s.items.length+1] do
    if reg && evalRegroupState s.items p i == .invalid then return (marks.reverse, cc, true)
    let some (j,_) := win (r.ends k s.items p i) | break
    if reg && r.confirmed k s.items p i j then cc := (k,s.raw[i]!,s.raw[j]!) :: cc
    marks := j :: marks
    p := i :: p
    i := j
  return (marks.reverse,cc,false)

def tower (r : BlockRule.{0}) (reg : Bool) (xs : List (Seg Nat)) : View := Id.run do
  let mut t : View := {}
  let mut s : Stage Nat := ⟨xs,List.range (xs.length+1)⟩
  for k in [:xs.length+1] do
    let (loc,cc,bad) := row r reg k s
    if bad then t := {t with invalid := true}
    if loc.length < 2 then break
    let raw := loc.map (s.raw[·]!)
    let some (_, up) := s.ascend .firstSegment raw | panic! "ascend"
    t := {t with rows := t.rows ++ [raw], cc := cc ++ t.cc, l1 := t.l1 || (k == 0 && (firstSeedFrom up.items 0).isSome)}
    s := up
  return t

def tests (xs : List (Seg Nat)) : Bool := Id.run do
  for i in [:xs.length] do
    let sd := Center.CanSeedCenter xs i
    if i+3 ≤ xs.length then
      if sd != decide (overlaps xs[i]!.range xs[i+2]!.range) then return false
      if !sd && i+4 ≤ xs.length && !(Center.CanSeedCenter xs (i+1)) then return false
    if i+9 ≤ xs.length then
      let w9 := (Center.window? xs i (i+9)).isSome
      if nineAt xs i != w9 then return false
      if w9 && !(Center.CanSeedCenter xs (i+3)) then return false
      let up := upgradeLenOddInner? xs i
      if up.isSome && up != some 9 && up != some 11 then return false
      if w9 && ((up == some 9) != Center.CanSeedCenter xs (i+6)) then return false
      if (Center.window? xs i (i+11)).isSome && up != (if Center.CanSeedCenter xs (i+6) then some 9 else some 11) then return false
  return true

structure Count where
  n : Nat := 0
  c1 : Nat := 0
  r1 : Nat := 0
  same : Nat := 0
  diff : Nat := 0
  inv : Nat := 0
  gap : Nat := 0
  gapOther : Nat := 0
  changed : Nat := 0
  checked : Nat := 0
  badN : Nat := 0
  deep : Nat := 0
  deriving Repr, Inhabited
abbrev Counts := Array Count

def visit (ps : List Nat) (old : List (List Block)) (cs : Counts) : IO (Counts × List (List Block)) := do
  let xs := segsOfPrices ps
  let n := xs.length
  let rv := tower regroupRule true xs
  if n < 9 then return (cs, rv.cc :: old)
  let cv := tower carryDef false xs
  let gap := rv.rows.isEmpty && !cv.rows.isEmpty
  let wait9 := (firstSeedFrom xs 0).any fun s =>
      nineAt xs s && !Center.CanSeedCenter xs (s+6) && s+extRun xs s == n
  let changed := old.any (·.any (!rv.cc.contains ·))
  let bn := !tests xs
  let c := cs[n]!
  if (changed && c.changed == 0) || (bn && c.badN == 0) || (rv.invalid && c.inv == 0) ||
      (gap && !wait9 && c.gapOther == 0) then
    IO.println s!"COUNTER {ps} rows={rv.rows} cc={rv.cc} old={old} inv={rv.invalid} bn={bn} gapOther={gap && !wait9}"
  let x (b : Bool) := if b then 1 else 0
  let c' : Count := ⟨c.n+1,c.c1+x cv.l1,c.r1+x rv.l1,c.same+x (cv.rows==rv.rows),
       c.diff+x (cv.rows != rv.rows),c.inv+x rv.invalid,c.gap+x gap,c.gapOther+x (gap && !wait9),
       c.changed+x changed,c.checked+(old.map List.length).sum,c.badN+x bn,c.deep+x (rv.rows.length≥2)⟩
  return (cs.set! n c', rv.cc :: old)

def dfs (v : Nat) (rp : List Nat) (old : List (List Block)) (cs : Counts) : Nat → IO Counts
  | 0 => return cs
  | fuel+1 => do
    let a := rp[0]!
    let b := rp[1]!
    let mut agg := cs
    for x in [:v+1] do
      if (b<a && x<a) || (a<b && a<x) then
        let q := x::rp
        let (next,hs) ← visit q.reverse old agg
        agg ← dfs v q hs next fuel
    return agg

def run (v longest : Nat) (prefixPs : List Nat) : IO Unit := do
  let mut cs : Counts := Array.replicate (longest+1) {}
  let mut hs := [[]] -- 零段前缀
  for m in [2:prefixPs.length+1] do
    let (next,newhs) ← visit (prefixPs.take m) hs cs
    cs := next; hs := newhs
  let out ← dfs v prefixPs.reverse hs cs (longest+1-prefixPs.length)
  for n in [9:longest+1] do
    let c := out[n]!
    IO.println s!"C {v} {n} {c.n} {c.c1} {c.r1} {c.same} {c.diff} {c.inv} {c.gap} {c.gapOther} {c.changed} {c.checked} {c.badN} {c.deep}"
end Audit
