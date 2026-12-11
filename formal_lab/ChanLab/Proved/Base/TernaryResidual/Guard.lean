module

public import ChanLab.Proved.Base.TernaryResidual.Scan

/-! 三档极值和饱和修补：已锁定前缀的段非空性。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order ScanCore Fold PenRead

namespace Guard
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
   change readTail a b (PenRead.step (phase a last) (Raw.pairEdge last b)) t=true ↔ _
   by_cases old:last.1=a.1
   · have ne: a.1≠b.1:=Ne.symm (shift.mp old)
     rw [phase,ite_eq_left old];change readTail a b (if advances (dir a) a.2 b.2 then .yes else .skip (dir a) a.2) t=true ↔ _
     cases h:advances (dir a) a.2 b.2 with
     | true=>simp [yesTail,hit,ne,h]
     | false=>simpa [phase,ne.symm,hit,h] using ih b ch
   · have be:b.1=a.1:=Classical.not_not.mp (fun no=>old (shift.mpr no))
     rw [phase,ite_eq_right old];simpa [PenRead.step,phase,be,hit] using ih b ch
theorem acceptable (l:List V) (ch:l.IsChain Geo):judge l=true ↔ live l:=by
 match l with
 | [] | [_] | [_,_]=>simp [judge,live,Raw.beginG,Raw.add,accepts,PenRead.step]
 | [a,b,c]=>obtain ⟨ab,ch⟩:=List.isChain_cons_cons.mp ch
            obtain ⟨bc,_⟩:=List.isChain_cons_cons.mp ch
            have same:a.1=c.1:=by have:=ab.1;have:=bc.1;cases ea:a.1 <;> cases eb:b.1 <;> cases ec:c.1 <;> simp_all
            simp [judge,live,Raw.beginG,Raw.add,accepts,PenRead.step,hit,same]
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
end Guard
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore

namespace Fold
universe u v
variable {P:Type u} [LinearOrder P]
def beforeChoice (e:Fr P→Fr P→Bool) (data:List (Fr P)) (prior:Option (Fr P)) (a b:Fr P):Option (Fr P×Fr P):=
 if prior.isNone then (a::data).findSome? (fun x=>if penPivots.equalExtreme x a && e x b then (data.find? (e · x)).map (·,x) else none) else none
def preferChoice (tie:PenTiePolicy) (e:Fr P→Fr P→Bool) (data:List (Fr P)) (prior:Option (Fr P)) (a b:Fr P):Option (Fr P):=
 data.find? (fun x=>penPivots.preferPivot tie x a && prior.all (e · x) && e x b)
def midChoice (e:Fr P→Fr P→Bool) (data:List (Fr P)) (a b:Fr P):Option (Fr P×Fr P):=
 let pool:=data.filter (fun x=>a.first<x.first && x.first<b.first)
 pool.findSome? (fun x=>if e a x then (pool.find? (fun y=>e x y && e y b)).map (x,·) else none)
def slot (tie:PenTiePolicy) (e:Fr P→Fr P→Bool) (data:List (Fr P)) (prior:Option (Fr P)) (a b:Fr P) (t:List (Fr P)) (k:Option (List (Fr P))):Option (List (Fr P)):=
 match beforeChoice e data prior a b with
 | some (x,y)=>some (x::y::b::t)
 | none=>match preferChoice tie e data prior a b with
   | some x=>some (x::b::t)
   | none=>match midChoice e data a b with
     | some (x,y)=>some (a::x::y::b::t)
     | none=> k
theorem fullSlot (tie:PenTiePolicy) (e:Fr P→Fr P→Bool) (data:List (Fr P)) (prior:Option (Fr P)) (a b:Fr P) (t:List (Fr P)):
 penPivots.penRepair tie e data prior (a::b::t)=slot tie e data prior a b t ((penPivots.penRepair tie e data (some a) (b::t)).map (a::·)):=by
 rw [penPivots.penRepair]
 let k:=(penPivots.penRepair tie e data (some a) (b::t)).map (a::·)
 let fallback := match preferChoice tie e data prior a b with
   | some x=>some (x::b::t)
   | none=> match midChoice e data a b with
     | some (x,y)=>some (a::x::y::b::t)
     | none=>k
 change (match beforeChoice e data prior a b,(none:Option (Fr P×Fr P)) with
   | some (x,y),_=>some (x::y::b::t)
   | _,some (x,y)=>some [x,y]
   | _,_=>fallback) = (match beforeChoice e data prior a b with
   | some (x,y)=>some (x::y::b::t)
   | none=>fallback)
 cases beforeChoice e data prior a b <;> rfl

section Lists
variable {A:Type u} {B:Type v}
theorem sameSome (xs ys:List A) (f g:A→Option B) (start:∀x∈xs,f x=g x) (end':∀y∈ys,f y=none):
 (xs++ys).findSome? f=xs.findSome? g:=by
 rw [List.findSome?_append,List.findSome?_eq_none_iff.mpr end',Option.or_none]
 induction xs with
 | nil=>rfl
 | cons x t ih=>simp only [List.findSome?_cons,start x (by simp),ih (fun z h=>start z (by simp [h]))]
theorem sameFind (xs ys:List A) (f g:A→Bool) (start:∀x∈xs,f x=g x) (end':∀y∈ys,f y=false):
 (xs++ys).find? f=xs.find? g:=by
 have z:ys.find? f=none:=List.find?_eq_none.mpr (fun y hy=>by simp [end' y hy])
 rw [List.find?_append,z,Option.or_none]
 induction xs with
 | nil=>rfl
 | cons x t ih=>simp only [List.find?_cons,start x (by simp),ih (fun z h=>start z (by simp [h]))]
end Lists

/-- 旧终点上的边值仍等于原前缀；新增候选绝不能形成向旧终点的边。 -/
theorem localStable (tie:PenTiePolicy) (e f:Fr P→Fr P→Bool) (pre extra:List (Fr P)) (prior:Option (Fr P)) (a b:Fr P)
 (am:a∈pre) (bm:b∈pre)
 (agree:∀z∈pre,∀x,f x z=e x z)
 (back:∀x∈extra,∀z∈pre,f x z=false)
 (order:∀x∈extra,b.first≤x.first):
 beforeChoice f (pre++extra) prior a b=beforeChoice e pre prior a b ∧
 preferChoice tie f (pre++extra) prior a b=preferChoice tie e pre prior a b ∧
 midChoice f (pre++extra) a b=midChoice e pre a b:=by
 constructor
 · unfold beforeChoice;split
   · change ((a::pre)++extra).findSome? _=_
     apply sameSome
     · intro x hx;have h:x∈pre:=(List.mem_cons.mp hx).elim (fun eq=>eq ▸ am) id
       rw [agree b bm x];split
       · rw [sameFind pre extra _ _ (fun y _=>agree _ h y) (fun y hy=>back y hy _ h)]
       · rfl
     · intro x hx;simp [back x hx b bm]
   · rfl
 constructor
 · unfold preferChoice;apply sameFind
   · intro x hx;rw [agree b bm x];cases prior <;> simp [agree x hx]
   · intro x hx;simp [back x hx b bm]
 · unfold midChoice
   have no:(extra.filter (fun x=>decide (a.first<x.first) && decide (x.first<b.first)))=[]:=by
     apply List.filter_eq_nil_iff.mpr;intro x hx;simp [not_lt_of_ge (order x hx)]
   rw [List.filter_append,no,List.append_nil]
   let pool:=pre.filter (fun x=>decide (a.first<x.first) && decide (x.first<b.first))
   have all:∀ {x},x∈pool→x∈pre:=fun h=>List.mem_of_mem_filter h
   change pool.findSome? _=pool.findSome? _
   apply (show ∀f g:Fr P→Option (Fr P×Fr P), (∀x∈pool,f x=g x)→pool.findSome? f=pool.findSome? g from fun f g h=>by simpa using sameSome pool [] f g h (by simp))
   intro x hx;rw [agree _ (all hx) a]
   split
   · congr 1;apply (show ∀f g:Fr P→Bool, (∀x∈pool,f x=g x)→pool.find? f=pool.find? g from fun f g h=>by simpa using sameFind pool [] f g h (by simp));intro y hy;rw [agree _ (all hy) x,agree _ bm y]
   · rfl
theorem stableSlotRaw (r:PenRule) (tie:PenTiePolicy) (bars rest:List (K P)) (prior:Option (Fr P)) (a b:Fr P)
 (ma:a∈scanLocalFractals bars) (mb:b∈scanLocalFractals bars)
 (list:List (Fr P)) (k:Option (List (Fr P))):
 slot tie (fun x y=>decide (ValidPenPair r (bars++rest) x y)) (scanLocalFractals (bars++rest)) prior a b list k=
 slot tie (fun x y=>decide (ValidPenPair r bars x y)) (scanLocalFractals bars) prior a b list k:=by
 obtain ⟨extra,eq,late⟩:=suffixScan bars rest
 have early (z:Fr P) (mz:z∈scanLocalFractals bars):z.center+1<bars.length:=by
   have:= (List.getElem?_eq_some_iff.mp (Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem? bars mz).2.2).1
   unfold LocalFractal.center;omega
 have d:=localStable tie (fun x y=>decide (ValidPenPair r bars x y)) (fun x y=>decide (ValidPenPair r (bars++rest) x y)) _ extra prior a b ma mb
 obtain ⟨l,m,n⟩:=d (fun z mz x=>decide_eq_decide.mpr (validPenPair_congr_take r _ _ bars.length x z (by simp) (by have:=early z mz;omega)))
  (fun x hx z hz=>by
    apply decide_eq_false;intro h;have t:=h.2.1;have i:=late x hx;have j:=early z hz
    unfold LocalFractal.center at i j;omega)
  (fun x hx=>by have i:=late x hx;have j:=early b mb;unfold LocalFractal.center at i j;omega)
 simp only [slot,eq,l,m,n]
end Fold
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore

namespace Fold
universe u
variable {P:Type u} [LinearOrder P]
abbrev rawEdge (r:PenRule) (bars:List (K P)) (a b:Fr P):Bool:=decide (ValidPenPair r bars a b)
abbrev repairAt (r:PenRule) (tie:PenTiePolicy) (bars:List (K P)):=penPivots.penRepair tie (rawEdge r bars) (scanLocalFractals bars)
end Fold
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Fold

namespace Guard
universe u
variable {P:Type u} [LinearOrder P]
def Dom (a b:Fr P):Prop:=a.kind=b.kind ∧ (if a.kind=.bottom then b.extreme≤a.extreme else a.extreme≤b.extreme)
theorem drefl (a:Fr P):Dom a a:=by simp [Dom]
theorem dtrans {a b c:Fr P} (h:Dom a b) (j:Dom b c):Dom a c:=by
 obtain ⟨h,i⟩:=h;obtain ⟨j,k⟩:=j;refine ⟨h.trans j,?_⟩;rw [←h] at k;by_cases eq:a.kind=.bottom <;> simp only [eq,ite_true,ite_false] at *
 · exact k.trans i
 · exact i.trans k
theorem eqDom {x a:Fr P} (eq:penPivots.equalExtreme x a=true):Dom a x:=by
 simp only [penPivots.equalExtreme,Bool.and_eq_true,decide_eq_true_eq] at eq;simp [Dom,eq.1,eq.2]
theorem prefDom {tie:PenTiePolicy} {x a:Fr P} (eq:penPivots.preferPivot tie x a=true):Dom a x:=by
 simp only [penPivots.preferPivot,Bool.or_eq_true,Bool.and_eq_true] at eq
 rcases eq with h|h
 · simp only [penPivots.betterExtreme,Bool.and_eq_true,decide_eq_true_eq] at h
   rcases h with ⟨hk,hi⟩;refine ⟨hk.symm,?_⟩;cases k:a.kind <;> simp_all <;> exact hi.le
 · exact eqDom h.1
inductive Emb:List (Fr P)→List (Fr P)→Prop
 | nil (ys):Emb [] ys
 | keep {a b xs ys}:Dom a b→Emb xs ys→Emb (a::xs) (b::ys)
 | skip {b xs ys}:Emb xs ys→Emb xs (b::ys)
theorem erefl (l:List (Fr P)):Emb l l:=by induction l with | nil=>exact .nil _ | cons a t h=>exact .keep (drefl a) h
theorem etrans {x y z:List (Fr P)} (a:Emb x y) (b:Emb y z):Emb x z:=by
 induction b generalizing x with
 | nil ys=>cases a;exact .nil _
 | keep rel _ ih=>cases a with
   | nil=>exact .nil _
   | keep eq p=>exact .keep (dtrans eq rel) (ih p)
   | skip p=>exact .skip (ih p)
 | skip _ ih=>exact .skip (ih a)
theorem repairEmbed (tie:PenTiePolicy) (e:Fr P→Fr P→Bool) (all:List (Fr P)) (xs:List (Fr P))
 (prior:Option (Fr P)) (ys:List (Fr P)) (rep:penPivots.penRepair tie e all prior xs=some ys):Emb xs ys:=by
 induction xs generalizing prior ys with
 | nil=>exact .nil _
 | cons a rest ih=>
   unfold penPivots.penRepair at rep;dsimp only at rep
   split at rep
   · rename_i x y hit
     cases Option.some.inj rep
     split at hit
     · obtain ⟨z,_,hz⟩:=List.exists_of_findSome?_eq_some hit
       split at hz
       · rename_i ok;obtain ⟨u,_,eq⟩:=Option.map_eq_some_iff.mp hz;cases eq
         exact .skip (.keep (eqDom ((Bool.and_eq_true _ _).mp ok).1) (erefl _))
       · contradiction
     · contradiction
   · rename_i x y hap _
     have empty:rest=[]:=by cases rest <;> simp_all
     subst rest;cases Option.some.inj rep
     simp only [List.head?_nil,Option.isNone_none,↓reduceIte] at hap
     obtain ⟨z,_,hz⟩:=List.exists_of_findSome?_eq_some hap
     split at hz
     · rename_i ok;obtain ⟨u,_,eq⟩:=Option.map_eq_some_iff.mp hz;cases eq
       exact .keep (eqDom ((Bool.and_eq_true _ _).mp ok).1) (.nil _)
     · contradiction
   · split at rep
     · rename_i x hx;cases Option.some.inj rep
       have p:=List.find?_some hx;exact .keep (prefDom ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp p).1).1) (erefl _)
     · split at rep
       · cases Option.some.inj rep;exact .keep (drefl _) (.skip (.skip (erefl _)))
       · obtain ⟨zs,hr,rfl⟩:=Option.map_eq_some_iff.mp rep
         exact .keep (drefl _) (ih _ _ hr)
theorem satEmbed (tie:PenTiePolicy) (e:Fr P→Fr P→Bool) (all:List (Fr P)) (fuel:Nat) (xs:List (Fr P)):
 Emb xs (penPivots.saturatePivots tie e all fuel xs):=by
 induction fuel generalizing xs with
 | zero=>exact erefl _
 | succ n ih=>rw [penPivots.saturatePivots];split
              · exact erefl _
              · rename_i ys z;exact etrans (repairEmbed _ _ _ _ _ _ z) (ih _)
end Guard
end

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order ScanCore Fold

namespace Guard
def bottom:V:=(.bottom,0)
def top:V:=(.top,2)
def Twin (a b:V):Prop:=(a=bottom ∧ b=top) ∨ (a=top ∧ b=bottom)
def Both (xs:List V):Prop:=bottom∈xs.drop 2 ∧ top∈xs.drop 2
theorem liveOfBoth (xs:List V) (ch:xs.IsChain Geo) (has:Both xs):live xs:=by
 match xs with
 | []|[_]=>simp [Both] at has
 | a::b::rest=>
   have h:= (zones (List.isChain_cons_cons.mp ch).1).1
   change bottom∈rest ∧ top∈rest at has
   cases k:a.1
   · exact ⟨bottom,has.1,by simp [hit,bottom,k,dir,advances];exact decide_eq_true (by simpa [zone,k] using h)⟩
   · exact ⟨top,has.2,by simp [hit,top,k,dir,advances];exact decide_eq_true (by simpa [zone,k] using h)⟩
theorem embMember {xs ys:List (Fr F)} (z:Fr F) (m:z∈xs) (en:Emb xs ys):∃v∈ys,Dom z v:=by
 induction en with
 | nil=>simp at m
 | keep d h ih=>
   rcases List.mem_cons.mp m with rfl|mem
   · exact ⟨_,by simp,d⟩
   · obtain ⟨v,hv,dv⟩:=ih mem;exact ⟨v,by simp [hv],dv⟩
 | skip _ ih=>obtain ⟨v,hv,dv⟩:=ih m;exact ⟨v,by simp [hv],dv⟩
theorem embDropLeft {xs ys:List (Fr F)} (em:Emb xs ys): Emb xs.tail ys:=by
  induction em with
  | nil=>exact .nil _
  | keep _ h _=>exact .skip h
  | skip _ ih=>exact .skip ih
theorem embTail {xs ys:List (Fr F)} (en:Emb xs ys):Emb xs.tail ys.tail:=by
 cases en with
 | nil=>exact .nil _
 | keep _ h=>exact h
 | skip h=>
   cases h with
   | nil=>exact .nil _
   | keep _ h=>exact .skip h
   | skip h=>
     exact .skip (embDropLeft h)
theorem embMem2 {xs ys:List (Fr F)} {x:Fr F} (h:Emb xs ys) (mem:x∈xs.drop 2):∃y∈ys.drop 2,Dom x y:=by
 have e:=embTail (embTail h)
 have tail2 (ls:List (Fr F)):ls.tail.tail=ls.drop 2:=by cases ls with | nil=>rfl | cons x t=>cases t <;> rfl
 simpa [tail2] using embMember x (by simpa [tail2] using mem) e
theorem preserveExt {x y:Fr F} (dom:Dom x y) (p:V) (out:p=bottom ∨ p=top) (m:mark x=p):mark y=p:=by
 obtain ⟨k,price⟩:=dom
 rcases out with rfl|rfl
 · change (x.kind,x.extreme)=(FractalKind.bottom,0) at m;obtain ⟨k₁,v⟩:=Prod.mk.inj m
   have h:y.extreme≤0:=by simpa [k₁,v] using price
   exact Prod.ext (k.symm.trans k₁) (le_antisymm h (Fin.zero_le _))
 · change (x.kind,x.extreme)=(FractalKind.top,2) at m;obtain ⟨k₁,v⟩:=Prod.mk.inj m
   have h:(2:F)≤y.extreme:=by simpa [k₁,v] using price
   exact Prod.ext (k.symm.trans k₁) (le_antisymm (by change y.extreme.val≤2;have:=y.extreme.isLt;omega) h)
theorem embBoth {xs ys:List (Fr F)} (emb:Emb xs ys) (bs:Both (xs.map mark)):Both (ys.map mark):=by
 have mem (p:V) (outer:p=bottom ∨ p=top) (h:p∈(xs.map mark).drop 2):p∈(ys.map mark).drop 2:=by
   rw [←List.map_drop] at h ⊢
   obtain ⟨x,m,eq⟩:=List.mem_map.mp h;obtain ⟨y,mem,d⟩:=embMem2 emb m
   exact List.mem_map.mpr ⟨y,mem,preserveExt d p outer eq⟩
 exact ⟨mem _ (Or.inl rfl) bs.1,mem _ (Or.inr rfl) bs.2⟩
theorem shieldBoth {s:st F} {a:Fr F×List (Fr F)} {b:C F} {old:st F}
 (shield:Anchored a b old s) (pair:Twin (mark a.1) (mark b.first.1)) (deep:2≤old.length):Both (spine s).reverse:=by
 obtain ⟨front,alt,rfl⟩:=shield
 simp only [spine,List.map_append,List.map_cons,List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append,Both]
 have pre:2≤(List.map (fun c:C F=>mark c.first.1) old).reverse.length:=by simpa using deep
 rw [List.drop_append_of_le_length pre]
 rcases pair with ⟨p,q⟩|⟨p,q⟩ <;> simp [p,q]
theorem cannotBeat (x a:Fr F) (out:mark a=bottom ∨ mark a=top):penPivots.betterExtreme x a=false:=by
 rcases out with m|m
 · obtain ⟨k,v⟩:=Prod.mk.inj m
   have h:¬x.extreme<(0:F):=not_lt_of_ge (Fin.zero_le _)
   simp [penPivots.betterExtreme,k,v,h]
 · obtain ⟨k,v⟩:=Prod.mk.inj m
   have h:¬(2:F)<x.extreme:=by change ¬2<x.extreme.val;have:=x.extreme.isLt;omega
   simp [penPivots.betterExtreme,k,v,h]
def Locked (s:st F):Prop:=∃a b old,Anchored a b old s ∧ Twin (mark a.1) (mark b.first.1) ∧ 2≤old.length
def base (pol:InitIncludePolicy) (h:List (Bar F)):=stack oldPenRule ((norm pol h).dropLast)
theorem allSuffixes (pol:InitIncludePolicy) (tie:PenTiePolicy) (h:List (Bar F)) (lock:Locked (base pol h)) (u:List (Bar F)):
 emptyAt pol tie (h++u)=false:=by
 obtain ⟨a,b,old,now,pair,size⟩:=lock
 let bars:=norm pol (h++u)
 obtain ⟨extra,ext⟩:=extendFold pol h u
 have protect:Anchored a b old (stack oldPenRule bars):=by
   rw [ext];apply foldAnchored _ extra a b old _ now
   intro x _;rcases pair with ⟨ap,bp⟩|⟨ap,bp⟩
   · exact ⟨cannotBeat _ _ (.inl ap),cannotBeat _ _ (.inr bp)⟩
   · exact ⟨cannotBeat _ _ (.inr ap),cannotBeat _ _ (.inl bp)⟩
 have keep:=shieldBoth protect pair size
 rw [←anchorSpine _ (actual oldPenRule bars)] at keep
 have sat:Emb (Anchor.anchor (stack oldPenRule bars)) (penPivots oldPenRule bars tie):=satEmbed _ _ _ _ _
 have geom:=Chan.Proofs.PenBridge.penPivots_isChain_validPenPair oldPenRule bars tie
 have c:((penPivots oldPenRule bars tie).map mark).IsChain Geo:=(List.isChain_map _).mpr (geom.imp (fun {_ _} h=>geo h))
 have gate:=(trueGate oldPenRule bars tie).mpr (liveOfBoth _ c (embBoth sat keep))
 simpa only [emptyAt,rows] using gate
end Guard
end

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order ScanCore Fold Chan.Proofs.KlineBasics

namespace Guard
def stableBars (pol:InitIncludePolicy) (h:List (Bar F)) := (norm pol h).dropLast
end Guard
end

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order ScanCore Fold

namespace Guard.Market
abbrev B:=Bar F
def A:B:=⟨0,0,by decide⟩
def C1:B:=⟨1,1,by decide⟩
def D:B:=⟨1,2,by decide⟩
def E:B:=⟨2,2,by decide⟩
set_option maxRecDepth 9000
end Guard.Market
end

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order ScanCore Fold Guard

namespace Cycle
universe u v w
def repeatWord {A:Type u} (block:List A):Nat→List A
 | 0=>[]
 | n+1=> repeatWord block n++block
end Cycle
end

section
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order ScanCore Fold Guard Guard.Market PenRead

namespace Cycle.Checked
def pol:InitIncludePolicy:=⟨.up⟩
def pulseBlock:List B:=[A,C1]
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
end Cycle.Checked
end

end ChanLab.Base.TernaryResidual
