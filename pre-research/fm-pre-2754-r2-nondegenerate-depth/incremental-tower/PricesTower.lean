import Refinement
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Proofs.CanonicalTower
open ChanLab.Tower R2.CanonDeep R2.StreamDepth R2.RowZero Scratch.WF1M9RevLive
namespace R2.IncTower
variable {P:Type} [LinearOrder P]
def number (i:Nat):List (Seg P)→List (Token P)
 | []=>[]
 | a::rest=>(a,i+1)::number (i+1) rest
theorem shapesNumber (i:Nat) (xs:List (Seg P)):shapes (number i xs)=xs:=by
 induction xs generalizing i with | nil=>rfl | cons a xs ih=>exact congrArg (List.cons a) (ih (i+1))
theorem numberSnoc (i:Nat) (xs:List (Seg P)) (a:Seg P):
 number i (xs++[a])=number i xs++[(a,i+xs.length+1)] := by
 induction xs generalizing i with | nil=>simp [number] | cons b xs ih=>simp [number,ih];omega
theorem timesNumber (i:Nat) (xs:List (Seg P)):(number i xs).map Prod.snd=List.range' (i+1) xs.length := by
 induction xs generalizing i with | nil=>rfl | cons a xs ih=>simpa only [number,List.map_cons,List.length_cons,List.range'_succ] using congrArg (List.cons (i+1)) (ih (i+1))
theorem fromBottom (b:AltSeq P):stage (number 0 b.items)=Stage.bottom b:=by
 unfold stage Stage.bottom;rw [shapesNumber];congr 1
 simp [raw,timesNumber,List.range_eq_range',List.range'_succ]
structure Live where
 seen:Nat
 sealed:Nat
 tail:Option R2.IncrementalTicks.Tail
 cells:List (Cell ℚ)
def new (d:Nat):Live:=⟨0,0,none,List.replicate d init⟩
def takeTick (s:Live) (x:Obs):Live:=
 let (t,e):=R2.IncrementalTicks.emit s.tail x
 match e with
 | none=>⟨s.seen+1,s.sealed,some t,s.cells⟩
 | some a=>⟨s.seen+1,s.sealed+1,some t,pulse (some 19) s.cells (a,s.sealed+1)⟩
def push (s:Live) (v:ℚ):Live:=takeTick s (point v s.seen)
def observe (d:Nat) (h:List ℚ):Live:=h.foldl push (new d)
theorem snoc (d:Nat) (h:List ℚ) (v:ℚ):observe d (h++[v])=push (observe d h) v:=by simp [observe,List.foldl_append]
open R2.IncrementalTicks in
theorem track (d:Nat) (xs:List Obs) (s:Live) (m:Machine) (ht:s.tail=m.tail)
 (hl:s.sealed=(closedList m).length) (hs:s.cells=runCells (some 19) d (number 0 (closedList m))):
 let f:=xs.foldl takeTick s
 let g:=xs.foldl put m
 f.tail=g.tail ∧ f.sealed=(closedList g).length ∧ f.cells=runCells (some 19) d (number 0 (closedList g)) := by
 induction xs generalizing s m with
 | nil=>exact ⟨ht,hl,hs⟩
 | cons o xs ih=>
   apply ih
   · cases ev:(emit m.tail o).2 <;> simp [takeTick,ht,put,ev]
   · rw [eventLaw];cases ev:(emit m.tail o).2 <;> simp [takeTick,ht,hl,ev]
   · rw [eventLaw];cases ev:(emit m.tail o).2 <;> simp [takeTick,ht,hl,hs,ev,numberSnoc,runCells,List.foldl_append]
theorem clock (h:List ℚ) (q:Live):h.foldl push q=(obsFrom q.seen h).foldl takeTick q:=by
 induction h generalizing q with
 | nil=>rfl
 | cons v h ih=>change h.foldl push (push q v)=(obsFrom (q.seen+1) h).foldl takeTick (push q v)
                have e:(push q v).seen=q.seen+1:=by cases ez:(R2.IncrementalTicks.emit q.tail (point v q.seen)).2 <;> simp [push,takeTick,ez]
                rw [←e];exact ih _
theorem realState (d:Nat) (h:List ℚ):
 (observe d h).cells=runCells (some 19) d (number 0 (closedTicks h).items) := by
 let os:=obsFrom 0 h
 have t:=track d os (new d) R2.IncrementalTicks.empty rfl rfl rfl
 have eq:observe d h=os.foldl takeTick (new d):=clock _ _
 rw [eq,t.2.2]
 change runCells _ _ (number 0 (R2.IncrementalTicks.closedList (R2.IncrementalTicks.run os)))=_
 rw [R2.IncrementalTicks.closedCorrect];rfl
theorem everyRow (d:Nat) (h:List ℚ) (k:Nat) (hk:k<d):
 line (observe d h).cells k=(confirmedCuts rule .firstSegment (closedTicks h))[k]? := by
 rw [realState]
 let b:=closedTicks h
 have gn:=good_bottom b
 have gg:Good b.items.length (stage (number 0 b.items)):=by rw [fromBottom];exact gn
 let z:Zigzag ℚ:=⟨b,sealedZigzag h⟩
 have lic:Licensing (some 19) (shapes (number 0 b.items)):=by
   rw [shapesNumber];intro L e p i j hc;cases e;exact bounded (zz:=z) hc
 have same:(number 0 b.items).length=b.items.length:=by have:=congrArg List.length (shapesNumber 0 b.items);simpa [shapes] using this
 have eq:=finiteRows d (some 19) 0 b.items.length b.items.length (number 0 b.items) gg lic same.le k hk
 rw [fromBottom] at eq
 exact eq
def ids (s:List (Cell ℚ)) (k:Nat) := pairs ((line s k).getD [])
theorem idsEveryPrefix (d k:Nat) (hk:k<d) (h:List ℚ) (n:Nat):
 ids (observe d (h.take n)).cells k=reader.val.confirmedOn k (h.take n):=by
 unfold ids;rw [everyRow d _ k hk];rfl
#print axioms everyRow
#print axioms idsEveryPrefix
end R2.IncTower
