import HeadPeriod
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs
namespace R2.Head
universe u v
variable {P:Type u} [LinearOrder P] {S:Type v} [DecidableEq S]
theorem zipCert {A:Type u} {B:Type v} {r:A→B→Prop} {ls:List A} {ts:List B} (ok:List.Forall₂ r ls ts):
 ∀z∈ls.zip ts,r z.1 z.2:=by
 induction ok with
 | nil=>simp
 | cons h _ ih=>intro z hz;rcases List.mem_cons.mp hz with eq|old
                · subst z;exact h
                · exact ih _ old
def nodes (m:Reader P S) (pol:InitIncludePolicy) (h:List (Bar P)):List (Node P S):=
 (scanLocalFractals (norm pol h)).zip (rawTags m pol h)
/-- nodes 仅作规格绑定：实现入口接收已封分型随附的标签，不在原始行情里重搜。 -/
theorem actualPair (m:Reader P S) (pol:InitIncludePolicy) (h:List (Bar P)) (a b:Node P S)
 (ma:a∈nodes m pol h) (mb:b∈nodes m pol h) (valid:ValidPenPair oldPenRule (norm pol h) a.1 b.1)
 (tie:PenTiePolicy) (tail:List (Fr P)):
 ∃w,Actual tie (eAt (norm pol h)) (scanLocalFractals (norm pol h)) (a.1::b.1::tail) (w++b.1::tail) ∧
 val m w=resolve m a.2.named a.2.own b.2.byMark:=by
 have good:=zipCert (correctness m pol h)
 have ha:=good a ma;have hb:=good b mb
 obtain ⟨w,rr,eq⟩:=consume _ _ _ a b ha hb (decide_eq_true valid)
 exact ⟨w,traces rr _ _,ha.2.2.symm ▸ eq⟩
theorem actualSolo (m:Reader P S) (pol:InitIncludePolicy) (h:List (Bar P)) (a:Node P S) (ma:a∈nodes m pol h):
 ∃w,Solo (eAt (norm pol h)) (scanLocalFractals (norm pol h)) a.1 w ∧
 val m w=resolve m a.2.named a.2.own (viewMemo m (play (estep m) (estart pol) h).1):=by
 have all:=correctness m pol h
 have ha:=zipCert all a ma
 rw [memoOnline,ha.2.2]
 exact soloConsume _ _ _ _ _ _ all ha
open R2.SegEmpty
def gate:Reader F (Raw.G F):=⟨Raw.beginG,Raw.add⟩
instance gateDec:DecidableEq (R2.SegEmpty.S F):=fun a b=>decidable_of_iff (code a=code b) ⟨fun he=>codeInj he,congrArg R2.SegEmpty.code⟩
theorem useGate (w t:List (Fr F)):judge ((w++t).map mark)=accepts ((t.map mark).foldl Raw.add (val gate w)).2:=by
 simp only [judge,List.map_append,List.foldl_append,List.foldl_map,val,gate]
#print axioms actualPair
#print axioms actualSolo
#print axioms useGate
end R2.Head
