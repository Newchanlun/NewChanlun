import Quiet
import EntryCheck
import LossGate
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs T3Local
namespace Corridor
abbrev B:=Bar F
abbrev Word:=List (Fr F)
abbrev Books:=List (K F)
def sealedIn (bs:Books) (w:Word):Bool:=w.all (fun x=>decide (x∈scanLocalFractals bs))
/-- 只扫有冻结右邻的槽；最后一端交给未知尾，绝不拿它当单端修补。 -/
def inside (tie:PenTiePolicy) (bs:Books) (prior:Option (Fr F)):Word→Option Word
 | a::b::t => slot tie (rawEdge oldPenRule bs) (scanLocalFractals bs) prior a b t
                ((inside tie bs (some a) (b::t)).map (a::·))
 | _=>none
def clear (tie:PenTiePolicy) (bs:Books) (prior:Option (Fr F)) (a b:Fr F):Bool:=
  let e:=rawEdge oldPenRule bs;let ds:=scanLocalFractals bs
  (beforeChoice e ds prior a b).isNone && (preferChoice tie e ds prior a b).isNone && (midChoice e ds a b).isNone
theorem slotCases (tie:PenTiePolicy) (bs:Books) (prior:Option (Fr F)) (a b:Fr F) (w v:Word) (k k':Option Word):
   slot tie (rawEdge oldPenRule bs) (scanLocalFractals bs) prior a b (w++v) k' =
   if clear tie bs prior a b then k' else (slot tie (rawEdge oldPenRule bs) (scanLocalFractals bs) prior a b w k).map (·++v):=by
  cases j:beforeChoice (rawEdge oldPenRule bs) (scanLocalFractals bs) prior a b with
  | some pair=>cases pair;simp [clear,slot,j]
  | none=>cases p:preferChoice tie (rawEdge oldPenRule bs) (scanLocalFractals bs) prior a b with
    | some x=>simp [clear,slot,j,p]
    | none=>cases m:midChoice (rawEdge oldPenRule bs) (scanLocalFractals bs) a b with
      | some pair=>cases pair;simp [clear,slot,j,p,m]
      | none=>simp [clear,slot,j,p,m]
theorem pull {tie bs prior w r} (localize:inside tie bs prior w=some r)
    (mem:∀x∈w,x∈scanLocalFractals bs) (post:Books) (tail:Word):
    repairAt oldPenRule tie (bs++post) prior (w++tail)=some (r++tail):=by
  match w with
  | []|[_]=>contradiction
  | a::b::t=>
    have sa:=mem a (by simp);have sb:=mem b (by simp)
    change slot _ _ _ _ a b t _=some r at localize
    change penPivots.penRepair _ _ _ _ (a::b::(t++tail))=_
    rw [fullSlot,stableSlotRaw _ _ _ _ _ _ _ sa sb,slotCases _ _ _ _ _ t tail ((inside tie bs (some a) (b::t)).map (a::·))]
    cases c:clear tie bs prior a b with
    | false=>rw [localize];rfl
    | true=>
      have e:=slotCases tie bs prior a b t [] ((inside tie bs (some a) (b::t)).map (a::·)) ((inside tie bs (some a) (b::t)).map (a::·))
      simp only [c,ite_true,List.append_nil] at e
      rw [e] at localize
      obtain ⟨l,h,rfl⟩:=Option.map_eq_some_iff.mp localize
      have inner:=pull h (fun x hx=>mem x (by simp [hx])) post tail
      change penPivots.penRepair _ _ _ _ (b::(t++tail))=some (l++tail) at inner
      simp only [ite_true,inner,Option.map_some,List.cons_append]
termination_by w.length

def Head (w:Word) (rev:Word):Prop:=∃x z,rev.reverse=w++x::z
theorem closedHead (w:Word) (x:Fr F) (v:Word) (h:Head w v):Head w (x::v):=by
  obtain ⟨u,t,e⟩:=h;exact ⟨u,t++[x],by simp [e]⟩
theorem headAnchor (w:Word) {s:st F} (ok:TopTwo (Head w) s):∃x z,R2.Wipe.anchor s=w++x::z:=by
  match s with
  | []|[_]=>contradiction
  | a::b::t=>exact ok.1 a.first (by simp [members])
def membersB (w:Word) : st F→Bool
 | a::b::_=>[a,b].all (fun f=>(members f).all (fun m=>decide (w <+: (m.1::m.2).reverse) && decide (w.length < (m.1::m.2).length)))
 | _=>false
theorem asHead {w v:Word} (pf:w <+: v.reverse) (sz:w.length<v.length):Head w v:=by
  obtain ⟨t,e⟩:=pf
  cases t with
  | nil=>simp only [List.append_nil] at e;rw [←List.length_reverse (as:=v),←e] at sz;omega
  | cons a t=>exact ⟨a,t,e.symm⟩
theorem membersOK {w s} (yes:membersB w s=true):TopTwo (Head w) s:=by
  match s with
  | []|[_]=>contradiction
  | a::b::t=>
    simp only [membersB,List.all_cons,List.all_nil,Bool.and_true,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
    exact ⟨fun m hm=>asHead (yes.1 m hm).1 (yes.1 m hm).2,fun m hm=>asHead (yes.2 m hm).1 (yes.2 m hm).2⟩
#print axioms pull
end Corridor
