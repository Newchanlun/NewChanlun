import Engine
import Interface
import Chan.Proofs.BaseInstanceBasics
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Base
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower Chan.Proofs.BaseInstanceBasics ChanLab.Tower
open R2.CanonDeep R2.StreamDepth
namespace R2.RowZero
variable {P:Type} [LinearOrder P]
def asRow (s:Cursor P):Option (List Nat):=if s.startsRev.isEmpty then none else some (marksOf s)
theorem project {base:AltSeq P} {s:Cursor P} (he:marksOf s=0::confirmedRow rule 0 base.items):
 asRow s=(confirmedCuts rule .firstSegment base)[0]? := by
 have el:=congrArg List.length he
 simp only [marksOf,List.length_reverse,List.length_cons] at el
 cases hr:confirmedRow rule 0 base.items with
 | nil=>
   have h:s.startsRev=[]:=List.length_eq_zero_iff.mp (by simpa [hr] using el)
   rw [asRow,h];simp only [List.isEmpty_nil,ite_true]
   unfold confirmedCuts
   cases base.items.length with
   | zero=>rfl
   | succ t=>simp [confirmedCutsGo,Stage.bottom,hr]
 | cons j js=>
   have ne:s.startsRev≠[]:= by intro hz;rw [hz,hr] at el;simp at el
   have hn:confirmedRow rule 0 base.items≠[]:=by simp [hr]
   rw [confirmedCuts_head base hn,asRow,ite_eq_right (by simpa using ne),he]

theorem generalRow (s:AltSeq P) :
 asRow (scan none s.items)=(confirmedCuts rule .firstSegment s)[0]? :=
 project (correct none _ (by intro L h;contradiction))
theorem zigzagRow (z:Zigzag P) :
 asRow (scan (some 19) z.val.items)=(confirmedCuts rule .firstSegment z.val)[0]? :=
 project (correct (some 19) _ (by intro L he p i j h;cases he;exact bounded (zz:=z) h))
theorem paired_prefix {α:Type} : ∀ (l more:List α),l.zip l.tail <+: (l++more).zip (l++more).tail
 | [],_=>List.nil_prefix
 | [_],_=>List.nil_prefix
 | _a::b::l,m=>List.cons_prefix_cons.mpr ⟨rfl,paired_prefix (b::l) m⟩
theorem sealedZigzag (h:List ℚ):∀ p∈(closedTicks h).items.zip (closedTicks h).items.tail,
 p.1.zigEnd=p.2.zigStart := by
 let full:=(tickBase.build (timeTicks h)).seq
 have he:(closedTicks h).items=full.items.dropLast:=tick_actual h
 have good:= (tickBase_strictPriceDir_zigzag_joined_spans (timeTicks h)).2.1
 intro p hp;apply good p
 have pref:(closedTicks h).items<+:full.items:=by rw [he];exact List.dropLast_prefix _
 obtain ⟨tail,ht⟩:=pref
 rw [←ht]
 exact (paired_prefix _ _).subset hp

/-- 实际逐笔态不归档已封段：旧传感器仅发增量事件；第 0 行仅保留切点及未定几何。 -/
structure Ticker where
 seen:Nat
 tail:Option R2.IncrementalTicks.Tail
 row:Cursor ℚ
def tickStart:Ticker:=⟨0,none,start⟩
def ingest (q:Ticker) (o:Obs):Ticker:=
 let z:=R2.IncrementalTicks.emit q.tail o
 ⟨q.seen+1,some z.1,match z.2 with | none=>q.row | some a=>feed (some 19) q.row a⟩
def addPrice (q:Ticker) (v:ℚ):Ticker:=ingest q (point v q.seen)
def fromPrices (xs:List ℚ):Ticker:=xs.foldl addPrice tickStart
theorem continued (h:List ℚ) (v:ℚ):fromPrices (h++[v])=addPrice (fromPrices h) v:=by
 simp [fromPrices,List.foldl_append]

open R2.IncrementalTicks in
theorem track {q:Ticker} {m:Machine} (os:List Obs)
 (ht:q.tail=m.tail) (hr:q.row=scan (some 19) (closedList m)):
 let r:=os.foldl ingest q
 let m':=os.foldl put m
 r.tail=m'.tail ∧ r.row=scan (some 19) (closedList m') := by
 induction os generalizing q m with
 | nil=>exact ⟨ht,hr⟩
 | cons o os ih=>
   apply ih (q:=ingest q o) (m:=put m o)
   · simp [ingest,put,ht]
   · change (match (emit q.tail o).2 with | none=>q.row | some a=>feed (some 19) q.row a)=_
     rw [eventLaw,ht,hr]
     cases (emit m.tail o).2 <;> simp [scan,List.foldl_append]
theorem clocked (q:Ticker) (h:List ℚ):
 h.foldl addPrice q=(obsFrom q.seen h).foldl ingest q := by
 induction h generalizing q with | nil=>rfl | cons v h ih=>exact ih (ingest q (point v q.seen))
theorem actual (h:List ℚ):asRow (fromPrices h).row=(confirmedCuts rule .firstSegment (closedTicks h))[0]? := by
 let obs:=obsFrom 0 h
 have sim:=track (q:=tickStart) (m:=R2.IncrementalTicks.empty) obs rfl rfl
 change _ ∧ _=scan (some 19) (R2.IncrementalTicks.closedList (R2.IncrementalTicks.run obs)) at sim
 have eq:fromPrices h=obs.foldl ingest tickStart:=clocked _ _
 rw [eq,sim.2,R2.IncrementalTicks.closedCorrect]
 exact zigzagRow ⟨closedTicks h,sealedZigzag h⟩
#print axioms zigzagRow
#print axioms generalRow
#print axioms actual
end R2.RowZero
