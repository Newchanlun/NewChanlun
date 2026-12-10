import Spine
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.SegEmpty
namespace R2.TernObs
abbrev F:=Fin 3
abbrev V:=M F
def dir (a:V):Dir:=if a.1=.bottom then .up else .down
def Geo (a b:V):Prop:=a.1≠b.1 ∧ advances (dir a) a.2 b.2=true
def zone (a:V):Prop:=if a.1=.bottom then a.2<2 else 0<a.2
def hit (a b:V):Prop:=a.1≠b.1 ∧ advances (dir a) a.2 b.2=true
def live:List V→Prop
 | a::_::t=>∃x∈t,hit a x
 | _=>False
instance geoDec (a b:V):Decidable (Geo a b):=inferInstanceAs (Decidable (_ ∧ _))
instance zoneDec (a:V):Decidable (zone a):=by unfold zone;split <;> infer_instance
theorem zones {a b:V} (g:Geo a b):zone a ∧ zone b:=by
 rcases a with ⟨ka,p⟩;rcases b with ⟨kb,q⟩;cases ka <;> cases kb <;> revert p q <;> decide +kernel
theorem notBack {a b:V} (a0:zone a) (b0:zone b) (ne:a.1≠b.1):advances (dir a) b.2 a.2=false:=by
 rcases a with ⟨ka,p⟩;rcases b with ⟨kb,q⟩;cases ka <;> cases kb <;> revert p q <;> decide +kernel
theorem geo {r:PenRule} {bars:List (K F)} {u v:Fr F} (e:ValidPenPair r bars u v):Geo (mark u) (mark v):=by
 have neq:=e.1;have c:=e.2.2.2.2.1;refine ⟨neq,?_⟩
 cases ku:u.kind with
 | top=>
   have kv:v.kind=.bottom:=by cases k:v.kind <;> simp_all
   simp only [ku,reduceCtorEq,ite_false,Bar.strictUp] at c
   simpa [mark,dir,advances,ku,kv,LocalFractal.extreme] using v.middle.range.ordered.trans_lt c.2
 | bottom=>
   have kv:v.kind=.top:=by cases k:v.kind <;> simp_all
   simp only [ku,ite_true,Bar.strictUp] at c
   simpa [mark,dir,advances,ku,kv,LocalFractal.extreme] using u.middle.range.ordered.trans_lt c.2
def judge (ms:List V):Bool:=accepts (ms.foldl Raw.add Raw.beginG).2
def readTail (_a last:V) (state:S F) (t:List V):Bool:=accepts (t.foldl Raw.add (some last,state)).2
def phase (a last:V):S F:=if last.1=a.1 then .test (dir a) a.2 else .skip (dir a) a.2
theorem yesTail (a last:V) (l:List V):readTail a last .yes l=true:=by
 induction l generalizing last with | nil=>rfl | cons x t ih=>exact ih x
theorem tailHit (a last:V) (t:List V) (ok:(last::t).IsChain Geo):
 readTail a last (phase a last) t=true ↔ ∃x∈t,hit a x:=by
 induction t generalizing last with
 | nil=>simp [readTail,phase];split <;> rfl
 | cons b t ih=>
   obtain ⟨ab,ch⟩:=List.isChain_cons_cons.mp ok
   have shift: last.1=a.1 ↔ b.1≠a.1:=by
     have:=ab.1;cases k:last.1 <;> cases l:b.1 <;> cases j:a.1 <;> simp_all
   simp only [List.mem_cons,exists_eq_or_imp]
   change readTail a b (R2.SegEmpty.step (phase a last) (Raw.pairEdge last b)) t=true ↔ _
   by_cases old:last.1=a.1
   · have ne: a.1≠b.1:=Ne.symm (shift.mp old)
     rw [phase,ite_eq_left old];change readTail a b (if advances (dir a) a.2 b.2 then .yes else .skip (dir a) a.2) t=true ↔ _
     cases h:advances (dir a) a.2 b.2 with
     | true=>simp [yesTail,hit,ne,h]
     | false=>simpa [phase,ne.symm,hit,h] using ih b ch
   · have be:b.1=a.1:=Classical.not_not.mp (fun no=>old (shift.mpr no))
     rw [phase,ite_eq_right old];simpa [R2.SegEmpty.step,phase,be,hit] using ih b ch
theorem acceptable (l:List V) (ch:l.IsChain Geo):judge l=true ↔ live l:=by
 match l with
 | [] | [_] | [_,_]=>simp [judge,live,Raw.beginG,Raw.add,accepts,R2.SegEmpty.step]
 | [a,b,c]=>obtain ⟨ab,ch⟩:=List.isChain_cons_cons.mp ch
            obtain ⟨bc,_⟩:=List.isChain_cons_cons.mp ch
            have same:a.1=c.1:=by have:=ab.1;have:=bc.1;cases ea:a.1 <;> cases eb:b.1 <;> cases ec:c.1 <;> simp_all
            simp [judge,live,Raw.beginG,Raw.add,accepts,R2.SegEmpty.step,hit,same]
 | a::b::c::d::t=>
   obtain ⟨ab,ch⟩:=List.isChain_cons_cons.mp ch;obtain ⟨bc,ch⟩:=List.isChain_cons_cons.mp ch;obtain ⟨cd,tail⟩:=List.isChain_cons_cons.mp ch
   have same:a.1=c.1:=by have:=ab.1;have:=bc.1;cases ea:a.1 <;> cases eb:b.1 <;> cases ec:c.1 <;> simp_all
   have ne:a.1≠d.1:=same ▸ cd.1
   have back:=notBack (zones ab).1 (zones cd).2 ne
   change readTail a d (if advances (dir a) d.2 a.2 then .no else if advances (dir a) a.2 d.2 then .yes else .skip (dir a) a.2) t=true ↔ _
   rw [back];simp only [Bool.false_eq_true,ite_false,live,List.mem_cons,exists_eq_or_imp]
   cases f:advances (dir a) a.2 d.2 with
   | true=>simp [yesTail,hit,ne,same.symm,f]
   | false=>simpa [phase,ne.symm,hit,same.symm,f] using tailHit a d t tail
theorem trueGate (r:PenRule) (bars:List (K F)) (tie:PenTiePolicy):
 (segmentTrace .main (parsePens r bars tie) 0).isEmpty=false ↔ live ((penPivots r bars tie).map mark):=by
 have ch:=Chan.Proofs.PenBridge.penPivots_isChain_validPenPair r bars tie
 have gs:((penPivots r bars tie).map mark).IsChain Geo:=((List.isChain_map _).mpr (ch.imp (fun {_ _} h=>geo h)))
 rw [←acceptable _ gs,←wordEq];unfold parsePens;cases z:penPivots r bars tie with
 | nil=>decide
 | cons a t=>
   rw [z] at ch
   have q:=Raw.connected r bars ⟨a,none,by simp⟩ t .start ch
   change (!accepts _) = false ↔ accepts _ = true
   simp only [Bool.not_eq_false'];exact iff_of_eq (congrArg (fun state=>accepts state=true) q.symm)
#print axioms trueGate
end R2.TernObs
