import ChanTest.ClosedFixtures
import ChanExplore.ByTime
namespace FM33.Study
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33.Eval FM33.Stable

def extreme (bc : BreakConfirmRule := .thirdPenBreaksFirst) : SegRuleConfig := ⟨bc,.extremeVertex⟩

def fmt (ss : List (Segment Int)) := ss.map fun s =>
  (s.firstPen,3+s.more.length, match s.endedBy with
    | none => "O" | some .noGap => "N" | some .secondFractal => "F")

/-- 原候选必须能成为真实闭段，不把裸 segmentBreak 阳性算成候选。 -/
def eligible (cfg : SegRuleConfig) (i n : Nat) (xs : List (Pen Int)) : Option (Segment Int) := do
  let p ← xs.head?
  guard (3 ≤ n && n % 2 == 1 && n ≤ xs.length)
  let chunk := xs.take n
  guard (cfg.pivot != .extremeVertex || isExtremeVertex p.dir chunk)
  let r ← segmentBreak cfg p.dir chunk (xs.drop n)
  segmentOfPens i (some r) chunk

/-- 可观测竞争：某个旧闭段的同一起点，在新输入上出现更靠前的合格候选。 -/
def exposed (old : List (Segment Int)) (xs : List (Pen Int)) : Bool := old.any fun s =>
  (List.range (3+s.more.length)).any fun n => (eligible .main s.firstPen n (xs.drop s.firstPen)).isSome

def seedNext (s : Nat) := (48271*s) % 2147483647

def sample (n s : Nat) : List Int × Nat := Id.run do
  let mut s := seedNext s
  let mut x := s%8
  let mut up := true
  let mut acc := [Int.ofNat x]
  for _ in [:n] do
    s := seedNext s
    x := if up then x+1+s%(8-x) else s%x
    acc := Int.ofNat x :: acc
    up := !up
  return (acc.reverse,s)

/-- 独立的字典序实现：先按原位置枚举合法候选，再比较全段时钟 n+t。 -/
def indexedNext (cfg : SegRuleConfig) (i : Nat) (ps : List (Pen Int)) : Option (Segment Int) := Id.run do
  let some p := ps.head? | return none
  let mut best : Option (Nat × Segment Int) := none
  for j in [:((ps.length-1)/2)] do
    let n := 3+2*j
    let chunk := ps.take n
    if cfg.pivot == .extremeVertex && !isExtremeVertex p.dir chunk then continue
    let some (t,r) := segmentBreakIdx cfg p.dir chunk (ps.drop n) | continue
    let some seg := segmentOfPens i (some r) chunk | continue
    if best.all (fun v => n+t < v.1) then best := some (n+t,seg)
  return (best.map Prod.snd).orElse fun _ => nextSegment cfg i ps

structure Stats where
  counts : Array Nat := Array.replicate 12 0
  witness : Array (Option (List Int)) := Array.replicate 12 none
  deriving Inhabited

def record (st : Stats) (j : Nat) (x : List Int) (flag : Bool) : Stats := Id.run do
  if !flag then return st
  return ⟨st.counts.modify j (·+1), st.witness.modify j (fun old =>
    if old.all (fun y => x.length < y.length) then some x else old)⟩

def assess (st : Stats) (x : List Int) : Stats := Id.run do
  let ps := pens x
  let m := segmentTrace .main ps 0
  let t := segmentTraceByTime .main ps 0
  let e := segmentTrace (extreme) ps 0
  let a := segmentTrace (extreme .anyThreePens) ps 0
  let cm := confirmed m
  let mut bad := false
  let mut err := false
  let mut eb := false
  let mut ab := false
  for k in [6:ps.length] do
    let pre := ps.take k
    let old := closed .main pre
    let b := !old.isPrefixOf cm
    bad := bad || b
    err := err || (b != exposed old ps)
    eb := eb || !(closed (extreme) pre).isPrefixOf (confirmed e)
    ab := ab || !(closed (extreme .anyThreePens) pre).isPrefixOf (confirmed a)
  let flags := [bad,t != m,e != m,t != e,confirmed t != cm,confirmed e != cm,confirmed t != confirmed e,
    err,eb,ab,!loyal x ps,t != walkWith (indexedNext .main) 0 ps ps.length]
  let mut st := st
  for (b,j) in flags.zipIdx do st := record st j x b
  return st

def showLine (x : List Int) : IO Unit := do
  let ps := pens x
  IO.println s!"{x} M={repr (fmt (segmentTrace .main ps 0))} T={repr (fmt (segmentTraceByTime .main ps 0))} E={repr (fmt (segmentTrace extreme ps 0))}"
  for k in [6:ps.length] do
    let c := closed .main (ps.take k)
    unless c.isPrefixOf (closed .main ps) do IO.println s!"  k={k} old={repr (fmt c)}"

-- 单一价位表 0..3，首笔向上；反射给首笔向下。按长度生成，流式折叠。
partial def enumUp (f : List Int → Bool) (n x : Nat) (up : Bool) (rev : List Int) :
    Nat × Nat := Id.run do
  if n = 0 then return (1,(f rev.reverse).toNat)
  let mut total := 0
  let mut bad := 0
  for y in [:4] do
    if (if up then x < y else y < x) then
      let (a,b) := enumUp f (n-1) y (!up) (Int.ofNat y::rev)
      total := total+a; bad := bad+b
  return (total,bad)

def anyRewrite (x : List Int) : Bool :=
  let ps := pens x
  let full := closed .main ps
  (List.range (ps.length+1)).any fun k => !(closed .main (ps.take k)).isPrefixOf full
end FM33.Study

open FM33.Study in
def main (args : List String) : IO Unit := do
  if args.head? = some "cross" then
    let mut seed := 4153
    for n in [6:13] do
      for row in [:192] do
        let (xs,s) := sample n seed; seed := s
        let x := if row%2 == 1 then xs.map Neg.neg else xs
        let ps := FM33.Eval.pens x
        let bits := (List.range ((n-4)/2)).map fun j => ((eligible .main 0 (3+2*j) ps).isSome).toNat
        IO.println s!"{x}|{bits}"
  else if args.head? = some "enum" then
    for n in [1:13] do
      let mut cnt := 0; let mut bad := 0
      for x in [:3] do
        let (a,b) := enumUp anyRewrite n x true [x]; cnt := cnt+a; bad := bad+b
      IO.println s!"n={n} up={cnt} rewrite={bad}"
  else
    let mut seed := 12192026
    let mut st : Stats := {}
    for n in [6:17] do
      let mut localSt : Stats := {}
      for _ in [:((args.head?.bind String.toNat?).getD 3000)] do
        let (x,s) := sample n seed; seed := s
        localSt := assess localSt x
      IO.println s!"n={n} {localSt.counts}"
      for j in [:12] do
        if let some x := localSt.witness[j]! then
          if st.witness[j]!.isNone then
            IO.println s!"first {j}"
            showLine x
          st := record st j x true
