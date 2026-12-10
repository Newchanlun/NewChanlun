import Stream
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Order
open R2.StreamDepth
namespace R2.IncrementalTicks
def makeSeg (d:Dir) (a:Obs):Seg ℚ :=
 ⟨d,a.1,a.2,if d=.up then a.1.lo else a.1.hi,if d=.up then a.1.hi else a.1.lo,
 (alternateRanges_ends_inside d a.1).1,(alternateRanges_ends_inside d a.1).2⟩
structure Tail where
 prev : Obs
 cur : Obs
 dir : Option Dir
/-- 在一次 tick 上只读前一个观测及当前待封段，返回新尾和至多一个真封口段。 -/
def emit : Option Tail→Obs→Tail × Option (Seg ℚ)
 | none,a=>(⟨a,a,none⟩,none)
 | some t,a=>
   match rangeStep t.prev.1 a.1 with
   | none=>(⟨a,mergeO t.cur a,t.dir⟩,none)
   | some d=>
     match t.dir with
     | none=>(⟨a,mergeO t.cur a,some d⟩,none)
     | some old=>if old=d then (⟨a,mergeO t.cur a,some d⟩,none)
                 else (⟨a,mergeO t.prev a,some d⟩,some (makeSeg old t.cur))
structure Machine where
 tail : Option Tail
 sealedRev : List (Seg ℚ)
def empty : Machine:=⟨none,[]⟩
def put (m:Machine) (a:Obs):Machine :=
 let (t,ev):=emit m.tail a
 ⟨some t,match ev with | none=>m.sealedRev | some s=>s::m.sealedRev⟩
def run (xs:List Obs) := xs.foldl put empty
def closedList (m:Machine) := m.sealedRev.reverse
def live (m:Machine) : Option (Seg ℚ) := m.tail.bind fun t=>t.dir.map fun d=>makeSeg d t.cur
def allList (m:Machine) := closedList m ++ (live m).toList

theorem eventLaw (m:Machine) (a:Obs) :
 closedList (put m a)=closedList m++(emit m.tail a).2.toList := by
 unfold put closedList
 cases e:emit m.tail a with
 | mk t ev=>cases ev <;> simp

def nextDir (d:Dir):List Obs→Dir | []=>d | _::l=>nextDir d.flip l
theorem nextSnoc (d:Dir) (l:List Obs) (a:Obs) : nextDir d (l++[a])=(nextDir d l).flip := by
 induction l generalizing d with | nil=>rfl | cons _ l ih=>exact ih d.flip
theorem rangesSnoc (d:Dir) (l:List Obs) (a:Obs) :
 (alternateRanges d (l++[a])).val.items=(alternateRanges d l).val.items++[makeSeg (nextDir d l) a] := by
 induction l generalizing d with
 | nil=>rfl
 | cons z l ih=>rcases z with ⟨r,s⟩;simp only [List.cons_append,alternateRanges,nextDir];rw [ih]
def asTail (s:State):Tail := ⟨s.prev,s.cur,s.dir⟩
def closedOf (s:State) : List (Seg ℚ) :=
 match s.first with | none=>[] | some d=>(alternateRanges d s.rev.reverse).val.items
def Good (s:State) :Prop :=
 match s.first with | none=> s.dir=none ∧ s.rev=[] | some d=>s.dir=some (nextDir d s.rev.reverse)
def relates (m:Machine) (s:State):Prop :=
 m.tail=some (asTail s) ∧ closedList m=closedOf s ∧ Good s
theorem initial_ok (a:Obs):relates (put empty a) (initial a) := by
 exact ⟨rfl,rfl,rfl,rfl⟩
theorem flip_eq {d e:Dir} (h:d≠e): d.flip=e := by cases d <;> cases e <;> simp_all [Dir.flip]

theorem one (m:Machine) (s:State) (a:Obs) (hr:relates m s) :
 relates (put m a) (advance s a) := by
 obtain ⟨tailE,listE,good⟩:=hr
 constructor
 · unfold put;rw [tailE];cases h:rangeStep s.prev.1 a.1 with
   | none=>simp [advance,emit,asTail,h]
   | some d=>
     cases od:s.dir with
     | none=>simp [advance,emit,asTail,h,od]
     | some old=>by_cases eq:old=d <;> simp [advance,emit,asTail,h,od,eq]
 constructor
 · rw [eventLaw,tailE,listE]
   cases h:rangeStep s.prev.1 a.1 with
   | none=>simp [advance,emit,asTail,h,closedOf]
   | some d=>
     cases fd:s.first with
     | none=>
       simp [Good,fd] at good
       simp [advance,emit,asTail,h,closedOf,fd,good.1,good.2,alternateRanges]
     | some first=>
       simp [Good,fd] at good
       by_cases eq:nextDir first s.rev.reverse=d
       · simp [advance,emit,asTail,h,closedOf,fd,good,eq]
       · simp [advance,emit,asTail,h,closedOf,fd,good,eq,rangesSnoc]
 · cases h:rangeStep s.prev.1 a.1 with
   | none=>simpa [Good,advance,h] using good
   | some d=>
     cases fd:s.first with
     | none=>
       simp [Good,fd] at good
       simp [advance,h,Good,fd,good.1,good.2,nextDir]
     | some first=>
       simp [Good,fd] at good
       by_cases eq:nextDir first s.rev.reverse=d
       · simp [advance,h,Good,fd,good,eq]
       · have fl:=flip_eq eq
         simp [advance,h,Good,fd,good,eq,nextSnoc,fl]

theorem iter (m:Machine) (s:State) (xs:List Obs) (hr:relates m s) :
 relates (xs.foldl put m) (xs.foldl advance s) := by
 induction xs generalizing m s with
 | nil=>exact hr
 | cons a xs ih=>exact ih _ _ (one _ _ _ hr)
theorem closedCorrect (xs:List Obs) : closedList (run xs)=(closedObs xs).items := by
 cases xs with
 | nil=>rfl
 | cons a xs=>
   have hr:=iter (put empty a) (initial a) xs (initial_ok a)
   have hh:=hr.2.1
   refine hh.trans ?_
   simp only [closedOf,closedObs]
   cases (xs.foldl advance (initial a)).first <;> rfl
theorem fullCorrect (xs:List Obs) : allList (run xs)=(priceRuns xs).items := by
 cases xs with
 | nil=>rfl
 | cons a xs=>
   let m:=xs.foldl put (put empty a)
   let s:=xs.foldl advance (initial a)
   have hr:relates m s:=iter _ _ xs (initial_ok a)
   have e:=walkFold (initial a) xs
   change priceRuns.walk a a none none [] xs=(s.first,s.cur::s.rev) at e
   change closedList m ++ (live m).toList=_
   simp only [priceRuns,e]
   rw [hr.2.1];unfold live;rw [hr.1]
   have good:=hr.2.2
   cases fd:s.first with
   | none=>
     simp [Good,fd] at good
     simp [closedOf,fd,asTail,good.1]
   | some d=>
     simp [Good,fd] at good
     simp [closedOf,fd,asTail,good,rangesSnoc]
#print axioms closedCorrect
#print axioms fullCorrect
#print axioms eventLaw
end R2.IncrementalTicks
