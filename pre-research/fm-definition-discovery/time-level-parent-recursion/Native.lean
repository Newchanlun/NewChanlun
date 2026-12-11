import Cross
import ChanLab.Proved.Tower.RuleComparison

/-! 用已发表子片走两级同一个原生确认、原生粗化；父块不是按端点重新画出的段。 -/
namespace Reach
open Cross Causal Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower

/-- 以下列表只给接点后的新价，共端不重复打拍。 -/
def warm9 : List Q := [8,4,8,4,8,4,8,4,8,4]
def leap9 : List Q := [17,3,17,3,17,3,17,3,16]
def step10 (q : Q) : List Q :=
  [q-1,q+5,q+3,q+5,q+3,q+5,q+3,q+5,q+3,q+4]
def flat9 (q : Q) (down : Bool) : List Q :=
  let a := if down then q-1 else q+1
  let b := if down then q+1 else q-1
  [a,b,a,b,a,b,a,b,q]

def price (k : Nat) : Q := 16+4*(k:Q)
def quotes (k t : Nat) : List Q :=
  warm9 ++ leap9 ++ (List.range k).flatMap (fun h => step10 (price h)) ++
    (List.range t).flatMap (fun h => flat9 (price k) (h%2 == 0)) ++
    [if t%2 == 0 then price k - 1 else price k + 1]
def tape (k t : Nat) : Tape := feed initial ((quotes k t).drop 4)
def stops (k t : Nat) : List Nat :=
  [9,18] ++ (List.range k).map (fun h => 18+10*(h+1)) ++
    (List.range t).map (fun h => 18+10*k+9*(h+1))

/-- 局部切点经本层 raw 映回底层边界；保持 confirmedCutsGo 的空行停止语义。 -/
def next (k : Nat) (s : Stage Q) : Option (List Nat × Stage Q) := do
  let cs := confirmedRow rule k s.items
  if cs.isEmpty then none else s.ascend .firstSegment ((0::cs).map (fun j => s.raw[j]?.getD 0))

def zig (xs : List (Seg Q)) : Bool :=
  (xs.zip xs.tail).all (fun p => decide (p.1.dir ≠ p.2.dir ∧ p.1.zigEnd = p.2.zigStart))
def endpoints (xs : List (Seg Q)) : Bool :=
  (xs.zip xs.tail).all (fun p => decide (p.1.exit = p.2.entry ∧ p.1.source.last = p.2.source.first))

structure Receipt where
  clock : Nat
  lowerLen : Nat
  lowerOK : Bool
  parentCuts : List Nat
  parents : List Block
  realSeams : Bool
  parentZig : Bool
  seed : Option Nat
  second : List Nat
  upperRaw : List Nat
  upper : List Block
  deriving Repr, DecidableEq

def readTape (tp : Tape) : Option Receipt := do
  let xs ← alt? tp
  let (cuts,s) ← next 0 (Stage.bottom xs)
  let upperCuts := confirmedRow rule 1 s.items
  let (raw2,upper) ← if upperCuts.isEmpty then pure ([],[]) else do
    let (ii,v) ← next 1 s
    pure (v.raw,(ii.zip ii.tail).zipWith block v.items)
  return ⟨tp.clock,xs.items.length,zig xs.items && endpoints xs.items &&
    xs.items.all (fun x => decide (0<x.range.lo ∧ x.range.lo < x.range.hi)),
    cuts,(cuts.zip cuts.tail).zipWith block s.items,endpoints s.items,zig s.items,
    firstSeedFrom s.items 0,upperCuts,raw2,upper⟩

def read (k t : Nat) := readTape (tape k t)

def stairBlock (h : Nat) : Block :=
  ⟨18+10*h,18+10*(h+1),false,18+10*h,18+10*(h+1),price h-1,price h+5,price h,price h+4⟩
def flatBlock (k h : Nat) : Block :=
  let i := 18+10*k+9*h
  ⟨i,i+9,h%2 != 0,i,i+9,price k-1,price k+1,price k,price k⟩
def parentBook (k t : Nat) : List Block :=
  [⟨0,9,false,0,9,4,8,8,4⟩,⟨9,18,true,9,18,3,17,4,16⟩] ++
  (List.range k).map stairBlock ++ (List.range t).map (flatBlock k)

def expected (k t : Nat) : Receipt :=
  let n := 18+10*k+9*t
  let done_ := t == 8
  ⟨n+2,n,true,0 :: stops k t,parentBook k t,true,false,
    if t < 2 then none else some (k+1),
    if done_ then [k+10] else [],
    if done_ then [0,n] else [],
    if done_ then [⟨0,k+10,false,0,n,3,price k+1,8,price k⟩] else []⟩

end Reach
