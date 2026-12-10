import Units
import Raw
import SegContract
import Fixtures
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Path Chan.Exec R2.Wipe
namespace R2.SegEmpty
abbrev chainOK {n:Nat} (pol:InitIncludePolicy) (r:PenRule) (h:History (GridBar n)):Prop:=
 let bs:=klineNormalize pol h
 (scanLocalFractals bs).IsChain (ValidPenPair r bs)
abbrev blank {n:Nat} (pol:InitIncludePolicy) (p:PenExecParams) (h:History (GridBar n)):Bool:=(segView n pol p .main h).isEmpty
theorem bitEq {n:Nat} (pol:InitIncludePolicy) (p:PenExecParams) (h:History (GridBar n)):
 blank pol p h=(reader.eval ((parsePens p.rule (klineNormalize pol h) p.tie).map letter)):=by
 simpa [blank,segView] using (wordEq p.rule (klineNormalize pol h) p.tie).symm
theorem domainEq {n:Nat} (pol:InitIncludePolicy) (p:PenExecParams) (h:History (GridBar n)) (ok:chainOK pol p.rule h):
 blank pol p h=(Raw.rawReader pol).eval h:=by simp [blank,segView,Raw.rawChain _ _ p.tie _ ok]
/-- 两个前缀的受限原始读数器状态相等时，它们的每个真正区分后缀都至少使一侧违反相邻分型皆合法。 -/
theorem obstruction {n:Nat} (pol:InitIncludePolicy) (p:PenExecParams) (h k:History (GridBar n))
 (same:(Raw.rawReader pol).run h=(Raw.rawReader pol).run k)
 (t:History (GridBar n)) (dist:blank pol p (h++t)≠blank pol p (k++t)):
 ¬chainOK pol p.rule (h++t) ∨ ¬chainOK pol p.rule (k++t):=by
 by_contra! good
 apply dist
 rw [domainEq pol p _ good.1,domainEq pol p _ good.2]
 unfold Machine.run at same
 simp only [Machine.eval,Machine.run,List.foldl_append,same]
theorem everyWitnessNeedsSelection {n:Nat} (pol:InitIncludePolicy) (p:PenExecParams) (hs:Nat→History (GridBar n))
 (w:Pairwise fun i j=>Distinguishes (blank pol p) (hs i) (hs j)):
 ∃i j,i≠j ∧ Distinguishes (blank pol p) (hs i) (hs j) ∧
 ∀t,blank pol p (hs i++t)≠blank pol p (hs j++t)→¬chainOK pol p.rule (hs i++t) ∨ ¬chainOK pol p.rule (hs j++t):=by
 have :Finite (Raw.rawReader (P:=Fin n) pol).State:=inferInstanceAs (Finite (Raw.Cache (Fin n)))
 obtain ⟨i,j,e,s⟩:=Finite.exists_ne_map_eq_of_infinite (fun i=>(Raw.rawReader pol).run (hs i))
 exact ⟨i,j,e,w e,obstruction pol p _ _ s⟩
theorem conjectureRestriction (pol:InitIncludePolicy) (p:PenExecParams) (h:SegEmptyNerodeConj pol p .main):
 ∃n,∃ x y:History (GridBar n),Distinguishes (blank pol p) x y ∧
 ∀t,blank pol p (x++t)≠blank pol p (y++t)→¬chainOK pol p.rule (x++t) ∨ ¬chainOK pol p.rule (y++t):=by
 obtain ⟨n,hs,pair⟩:=h
 obtain ⟨i,j,_,diff,all⟩:=everyWitnessNeedsSelection pol p hs pair
 exact ⟨n,hs i,hs j,diff,all⟩
abbrev pol:InitIncludePolicy:=⟨.up⟩
abbrev pr:PenExecParams:=⟨oldPenRule,.preferEarlier⟩
abbrev stateN (h:History (GridBar 19)):S (Fin 19):=reader.run ((parsePens pr.rule (klineNormalize pol h) pr.tie).map letter)
theorem yesOnly (h:History (GridBar 19)) (e:blank pol pr h=false):stateN h=.yes:=by
 rw [bitEq] at e;change Bool.not (accepts (stateN h))=false at e
 cases s:stateN h <;> simp_all [accepts]
theorem sameSpike (m:Nat):blank pol pr (actualBars (m+1)).dropLast=false ∧
 blank pol pr ((actualBars (m+1)).dropLast++[pt 1])=true:=by
 have prior:= (priorSegments (m+1) pol pr.tie).1
 constructor
 · simp [blank,segView,List.isEmpty_eq_false_iff,←List.length_pos_iff_ne_nil,prior]
 · rw [←lastUnit];simp [blank,segView,(collapseAfterSegments (m+1) oldPenRule pol pr.tie).2.1]
def hgood:History (GridBar 19):=R2.SegChecks.raw [5,10,0,6] 6 5
theorem sameSummaryDifferentFuture (m:Nat):
 stateN (actualBars (m+1)).dropLast=stateN hgood ∧
 blank pol pr ((actualBars (m+1)).dropLast++[pt 1])≠blank pol pr (hgood++[pt 1]):=by
 have e:blank pol pr hgood=false:=by decide +kernel
 have f:blank pol pr (hgood++[pt 1])=false:=by decide +kernel
 rw [yesOnly _ (sameSpike m).1,yesOnly _ e,(sameSpike m).2,f];simp
/-- 缺实际取笔条件时，扫描全部分型的有限机确会给错。 -/
theorem notUnconditional:
 (Raw.rawReader pol).eval (actualBars 1)≠blank pol pr (actualBars 1):=by decide +kernel
theorem domainBoth:
 chainOK pol pr.rule hgood ∧ blank pol pr hgood=false ∧
 chainOK pol pr.rule (R2.SegChecks.raw [5,10,1,5] 6 4) ∧ blank pol pr (R2.SegChecks.raw [5,10,1,5] 6 4)=true:=by decide +kernel
#print axioms conjectureRestriction
#print axioms sameSummaryDifferentFuture
#print axioms notUnconditional
#print axioms domainBoth
end R2.SegEmpty
