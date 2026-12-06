import ChanExplore.ByTime
import ChanExplore.Compare
import ChanExplore.RawMain

namespace FM33.Absorb
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

/-- 用原首笔的起分型和末笔的止分型重接 previous；保留两端原 K 线出处。 -/
def splice? (f p : Pen P) : Option (Pen P) :=
  if h : f.start.pivot.kind ≠ p.stop.pivot.kind ∧
      f.start.pivot.first + 3 ≤ p.stop.pivot.first then
    some ⟨f.start, ⟨p.stop.pivot, some f.start.pivot, by simpa using h⟩, rfl⟩
  else none

/-- 扫描已见的确认前缀。i 是下一笔在 f::xs 中的零基位置；0 表示没有并入。 -/
def mark (d : Dir) (tip L : P) (i last : Nat) : List (Pen P) → Nat
  | [] => last
  | p :: ps =>
    if p.dir ≠ d then
      if p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme then last
      else if advances d L p.stop.pivot.extreme ∨ p.stop.pivot.extreme = L then
        mark d tip p.stop.pivot.extreme (i+1) i ps
      else mark d tip L (i+1) last ps
    else mark d tip L (i+1) last ps

/-- 冻结并入处方。extra 是删掉的净笔数；一份处方也能作用在同前缀的更长输入上。 -/
structure Cut (P : Type _) [LinearOrder P] where
  head : Pen P
  extra : Nat
  deriving DecidableEq

def Cut.apply (c : Cut P) (xs : List (Pen P)) := c.head :: xs.drop c.extra

def cutAt (d : Dir) (f : Pen P) (xs : List (Pen P)) (k : Nat) : Option (Cut P) := do
  let j := mark d f.start.pivot.extreme f.stop.pivot.extreme 1 0 (xs.take k)
  if j = 0 then return ⟨f,0⟩
  let p ← (f::xs)[j]?
  let g ← splice? f p
  return ⟨g,j⟩

/-- k 以 after = f::xs 为零基，xs.take k 包含命中笔；未确认时不改写。 -/
def reduce (d : Dir) (f : Pen P) (xs : List (Pen P)) : Option (Cut P) :=
  match fracIdx d f.start.pivot.extreme f.stop.pivot.extreme 1 xs with
  | none => some ⟨f,0⟩
  | some k => cutAt d f xs k

/-- 判候选走实际分型观察器，而非假定所有输入都满足闭式所需的 geometry。 -/
def breakPure (d : Dir) (before after : List (Pen P)) : Option SegTermKind :=
  match (stdFeatureSeq d (featureSeq d before)).getLast?, after with
  | some l, f::s::t::rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range,t.range])
      then none
    else
      let tip := f.start.pivot.extreme
      if !advances d (if d = .up then l.range.hi else l.range.lo) tip then none
      else
        let m := elem f before.length
        let mode := if hasFeatureGap l m then SegTermKind.secondFractal else SegTermKind.noGap
        observeBreakFractal d mode tip f.stop.pivot.extreme (before.length+1) [m] [] false false (s::t::rest)
  | _, _ => none

/-- firstPen 为原笔下标；段内笔记录是约化后的，原终点需读 endVertex。 -/
structure Row (P : Type _) [LinearOrder P] where
  seg : Segment P
  endVertex : Nat
  confirmIdx : Option Nat
  deriving DecidableEq

structure Win (P : Type _) [LinearOrder P] where
  row : Row P
  size : Nat
  cut : Cut P

def sizes (n : Nat) := (List.range ((n-1)/2)).map (fun j => 3+2*j)

def atTime (i carry : Nat) (ps : List (Pen P)) : Option (Win P) := do
  let a ← ps.head?
  (sizes ps.length).findSome? fun n => do
    let chunk := ps.take n
    let after := ps.drop n
    let r ← breakPure a.dir chunk after
    let s ← segmentOfPens i (some r) chunk
    let f ← after.head?
    let k := after.length - 1
    let c ← if r = .noGap then cutAt a.dir f after.tail k else some ⟨f,0⟩
    return ⟨⟨s,i+carry+n,some k⟩,n,c⟩

def winner (i carry : Nat) (ps : List (Pen P)) :=
  ps.inits.findSome? (atTime i carry)

def openRow (i carry : Nat) (ps : List (Pen P)) : Option (Row P) :=
  (sizes ps.length).reverse.findSome? fun n =>
    (segmentOfPens i none (ps.take n)).map (fun s => ⟨s,i+carry+n,none⟩)

def walk (i carry : Nat) (ps : List (Pen P)) : Nat → List (Row P)
  | 0 => []
  | fuel+1 =>
    match winner i carry ps with
    | none => (openRow i carry ps).toList
    | some w => w.row :: walk w.row.endVertex w.cut.extra
        (w.cut.apply (ps.drop (w.size+1))) fuel

def trace (pens : List (Pen P)) (start : Nat) :=
  let ps := pens.drop start
  walk start 0 ps ps.length

end FM33.Absorb
