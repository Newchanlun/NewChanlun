module

public import Chan.Proofs.SegLandMain
public import Chan.Proofs.PenBridge
public import Chan.Proofs.KlineBasics
public import Chan.Proofs.PenInvariantsBase
public import Chan.Proofs.PenSublist
public import Chan.Defs.Path.Symmetry

/-! 从真实笔链读取开放段，保留笔端与段行的连接条件。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual

open Chan.Defs.Base Chan.Defs.Order

/-- 直接读取正式段表：旧笔、主线段规则，从第 0 笔起，保留开放尾。 -/
def rows {P : Type} [LinearOrder P] (pol : InitIncludePolicy) (tie : PenTiePolicy)
    (bars : List (Bar P)) : List (Segment P) :=
  segmentTrace .main (parsePens oldPenRule (klineNormalize pol bars) tie) 0

def emptyAt {P : Type} [LinearOrder P] (pol : InitIncludePolicy) (tie : PenTiePolicy)
    (bars : List (Bar P)) : Bool := (rows pol tie bars).isEmpty

abbrev observe {P : Type} [LinearOrder P] := @emptyAt P _ ⟨.up⟩ .preferEarlier

section
namespace ScanCore
open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
universe u

section Layers
variable {P : Type u} [LinearOrder P]
/-- 末三根合并 K 线上的窗口分型（至多一个）；`i` 为左根在合并序列中的下标。复用主干扫描器。 -/
def window3 (i : Nat) (a b c : MergedBar P) : List (LocalFractal P) := scanFractalsFrom i [a, b, c]

end Layers

end ScanCore
end

section
open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path

namespace ScanCore
universe u
variable {P:Type u} [LinearOrder P]
def endWindow (rev:List (MergedBar P)) : List (LocalFractal P) :=
 match rev with
 | c::b::a::_=>window3 (rev.length-3) a b c
 | _=>[]
theorem scanHead (i:Nat) (a b c:MergedBar P) (t:List (MergedBar P)):
 scanFractalsFrom i (a::b::c::t)=window3 i a b c++scanFractalsFrom (i+1) (b::c::t):=by
 simp only [scanFractalsFrom,window3]
 split <;> rfl
theorem appendWindow (i:Nat) (pref:List (MergedBar P)) (a b c:MergedBar P):
 scanFractalsFrom i (pref++[a,b,c])=scanFractalsFrom i (pref++[a,b])++window3 (i+pref.length) a b c:=by
 induction pref generalizing i with
 | nil=>simp [window3,scanFractalsFrom]
 | cons p pref ih=>
   have recur:=ih (i+1)
   cases pref with
   | nil=>simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil] at *
          rw [scanHead i p a b [c],scanHead i p a b []];simp [window3,scanFractalsFrom]
   | cons z tail=>
     cases tail with
     | nil=>simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil] at *
            rw [scanHead i p z a [b,c],scanHead i p z a [b],recur,List.append_assoc]
     | cons w t=>
       simp only [List.cons_append] at *
       rw [scanHead i p z w _,scanHead i p z w _,recur,List.append_assoc]
       simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem scanSnoc (rev:List (MergedBar P)) (b:MergedBar P):
 scanLocalFractals (b::rev).reverse=scanLocalFractals rev.reverse++endWindow (b::rev) := by
 cases rev with
 | nil=>rfl
 | cons a t=>cases t with
   | nil=>rfl
   | cons z p=>
     simpa [scanLocalFractals,endWindow,List.append_assoc] using appendWindow 0 p.reverse z a b
theorem centerBound (i:Nat) (l:List (MergedBar P)) (f:LocalFractal P) (hf:f∈scanFractalsFrom i l):
 f.center<i+l.length := by
 match l with
 | []|[_]|[_,_]=>simp [scanFractalsFrom] at hf
 | a::b::c::t=>
   rw [scanHead] at hf;rcases List.mem_append.mp hf with here|later
   · simp only [window3,scanFractalsFrom] at here
     split at here <;> simp_all [LocalFractal.center]
   · have:=centerBound (i+1) (b::c::t) f later;simp at *;omega
termination_by l.length
end ScanCore
end

section
open Chan.Defs Chan.Defs.Order Chan.Defs.Base

namespace ScanCore
universe u
variable {P:Type u} [LinearOrder P]
theorem validPenPair_congr_take (r : PenRule) (bars₁ bars₂ : List (MergedBar P)) (n : Nat)
    (a b : LocalFractal P) (hpre : bars₁.take n = bars₂.take n) (hb : b.center < n) :
    ValidPenPair r bars₁ a b ↔ ValidPenPair r bars₂ a b := by
 by_cases hi:a.first+3≤b.first
 · have LE:a.center≤b.center:=by dsimp [LocalFractal.center];omega
   have len:a.center+(b.center-a.center+1)≤n:=by omega
   have pre (m:Nat) (hm:m≤n):bars₁.take m=bars₂.take m:=by
     simpa [List.take_take,Nat.min_eq_left hm] using congrArg (List.take m) hpre
   unfold ValidPenPair;rw [List.take_drop,List.take_drop,pre _ len]
 · simp [ValidPenPair,hi]
abbrev Edge (P:Type u) [LinearOrder P] := LocalFractal P→LocalFractal P→Bool
theorem linkRight {e₁ e₂:Edge P} {x:LocalFractal P} (he:∀a,e₁ a x=e₂ a x) (p:Option (PenPivotCluster P)):
 penPivots.linkPivot e₁ p x=penPivots.linkPivot e₂ p x:=by
 cases p <;> simp [penPivots.linkPivot,he]
theorem rewindRight {e₁ e₂:Edge P} {x:LocalFractal P} (he:∀a,e₁ a x=e₂ a x) (s:List (PenPivotCluster P)):
 penPivots.rewindPivots e₁ x s=penPivots.rewindPivots e₂ x s:=by
 match s with
 | []=>rfl
 | [p]=>simp [penPivots.rewindPivots,linkRight he]
 | p::q::t=>simp only [penPivots.rewindPivots,linkRight he,rewindRight he t]
termination_by s.length
theorem foldRight {e₁ e₂:Edge P} (l:List (LocalFractal P)) (s:List (PenPivotCluster P))
 (he:∀x∈l,∀a,e₁ a x=e₂ a x):
 l.foldl (penPivots.stepPivots e₁) s=l.foldl (penPivots.stepPivots e₂) s:=by
 induction l generalizing s with
 | nil=>rfl
 | cons x t ih=>
   have hx:=he x (by simp)
   have eq:penPivots.stepPivots e₁ s x=penPivots.stepPivots e₂ s x:=by
     cases s with
     | nil=>rfl
     | cons a st=>simp only [penPivots.stepPivots,linkRight hx,rewindRight hx]
   simp only [List.foldl_cons,eq]
   exact ih _ (fun y hy=>he y (List.mem_cons_of_mem _ hy))
end ScanCore
end

section
open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Proofs.PenSublist

namespace Anchor
universe u
variable {P:Type u} [LinearOrder P]
def anchor (st:List (PenPivotCluster P)):= (st.head?.map fun c=>(c.first.1::c.first.2).reverse).getD []
end Anchor
end


section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt ScanCore Chan.Proofs.SegLand Chan.Proofs.PenBridge

namespace PenRead
universe u
variable {P:Type u} [LinearOrder P]
def Admits (ps:List (Pen P)):Prop:=∃k∈sizes ps.length, ∃s,segmentOfPens 0 none (ps.take k)=some s
theorem forgetReason (i:Nat) (r:Option SegTermKind) (ps:List (Pen P)) (s:Segment P)
 (h:segmentOfPens i r ps=some s):∃s',segmentOfPens i none ps=some s':=by
 match ps with
 | []|[_]|[_,_]=>simp [segmentOfPens] at h
 | a::b::c::t=>
   rw [segmentOfPens] at h ⊢;split at h
   · rename_i ok
     rw [dite_eq_left ok];exact ⟨_,rfl⟩
   · contradiction
theorem sizeMem {k n:Nat}: k∈sizes n ↔ 3≤k ∧ k%2=1 ∧ k≤n:=by
 simp only [sizes,List.mem_map,List.mem_range]
 constructor
 · rintro ⟨j,h,rfl⟩;omega
 · rintro ⟨a,b,c⟩;exact ⟨(k-3)/2,by omega,by omega⟩
theorem winnerImplies (ps:List (Pen P)) (w:WorkWin P) (hw:modelWinner 0 0 ps=some w):Admits ps:=by
 obtain ⟨h3,ho,hlen,_,_,seg,_⟩:=modelWinner_base_props ps w hw
 exact ⟨_,sizeMem.mpr ⟨h3,ho,by omega⟩,forgetReason _ _ _ _ seg⟩
theorem openIff (ps:List (Pen P)):openRow 0 0 ps ≠ none ↔ Admits ps:=by
 rw [←not_iff_not]
 simp only [not_not,openRow,List.findSome?_eq_none_iff,List.mem_reverse,Option.map_eq_none_iff]
 unfold Admits
 push Not
 constructor
 · intro h k hk s;rw [h k hk];simp
 · intro h k hk;cases eq:segmentOfPens 0 none (ps.take k) with
   | none=>rfl
   | some s=>exact (h k hk s eq).elim
theorem firstOnly (ps:List (Pen P)) (ch:ps.IsChain penLinks) (geom:∀d,penGeometry d ps):
 segmentTrace .main ps 0≠[] ↔ Admits ps:=by
 have len:=segmentTrace_main_length_eq ps 0 ch geom
 rw [←List.length_pos_iff_ne_nil, len]
 unfold modelRowTrace
 simp only [List.drop_zero]
 cases sz:ps.length with
 | zero=>have hp:=List.length_eq_zero_iff.mp sz;subst ps;simp [modelWalk,Admits,sizes]
 | succ n=>
   rw [modelWalk]
   cases wh:modelWinner 0 0 ps with
   | some w=>simp [winnerImplies ps w wh]
   | none=>rw [←openIff];cases eq:openRow 0 0 ps <;> simp
end PenRead
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Proofs.PenBridge

namespace PenRead
universe u
variable {P:Type u} [LinearOrder P]
def linked {a b:Pen P}:Prop:=a.dir≠b.dir ∧ a.stop.pivot=b.start.pivot
theorem makeSeg (q:List (Pen P)):
 (∃s,segmentOfPens 0 none q=some s) ↔
 match q with
 | a::b::c::t=>overlapsList a.range [b.range,c.range] ∧ t.length%2=0 ∧ q.IsChain (fun x y=>x.dir≠y.dir ∧ x.stop.pivot=y.start.pivot) ∧
      advances a.dir a.start.pivot.extreme ((c::t).getLast (by simp)).stop.pivot.extreme=true
 | _=>False:=by
 match q with
 | []|[_]|[_,_]=>simp [segmentOfPens]
 | a::b::c::t=>
   rw [segmentOfPens];split
   · rename_i ok;exact ⟨fun _=>ok,fun _=>⟨_,rfl⟩⟩
   · rename_i bad;exact ⟨fun ⟨_,h⟩=>by contradiction,fun h=>(bad h).elim⟩
def later (d:Dir) (x:P) (c:Pen P) (t:List (Pen P)):Prop:=
 ∃ j z,(c::t)[2*j]?=some z ∧ advances d x z.stop.pivot.extreme=true
theorem takeLast (c:Pen P) (t:List (Pen P)) {k:Nat} (hk:k≤t.length):
 (c::t.take k).getLast (by simp)=(c::t)[k]'(by simp;omega):=by
 have h:(c::t.take k)=(c::t).take (k+1):=rfl
 apply Option.some.inj
 rw [←List.getLast?_eq_some_getLast,h]
 rw [List.getLast?_take];simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,List.getElem?_eq_getElem (by simp;omega : k<(c::t).length)];rfl
theorem gateIff (a b c:Pen P) (t:List (Pen P))
 (ch:(a::b::c::t).IsChain (fun x y=>x.dir≠y.dir ∧ x.stop.pivot=y.start.pivot)):
 Admits (a::b::c::t) ↔ overlapsList a.range [b.range,c.range] ∧ later a.dir a.start.pivot.extreme c t:=by
 constructor
 · rintro ⟨k,hk,s,hs⟩
   obtain ⟨h3,odd,le⟩:=sizeMem.mp hk
   let j:=(k-3)/2
   have haveK:k=2*j+3:=by dsimp [j];omega
   have bound:2*j≤t.length:=by simp at le;omega
   have eq:(a::b::c::t).take k=a::b::c::t.take (2*j):=by rw [haveK];rfl
   have ok:=(makeSeg _).mp ⟨s,hs⟩
   rw [eq] at ok
   have f:=ok.2.2.2
   rw [takeLast c t bound] at f
   exact ⟨ok.1,j,_,List.getElem?_eq_getElem (by simp;omega),f⟩
 · rintro ⟨o,j,z,hz,adv⟩
   have bound:2*j≤t.length:=by have h:=(List.getElem?_eq_some_iff.mp hz).1;simp at h;omega
   let k:=2*j+3
   have eq:(a::b::c::t).take k=a::b::c::t.take (2*j):=rfl
   refine ⟨k,sizeMem.mpr ⟨by dsimp [k];omega,by dsimp [k];omega,by dsimp [k];simp;omega⟩,(makeSeg _).mpr ?_⟩
   have pref: (a::b::c::t).take k <+: (a::b::c::t):=List.take_prefix _ _
   rw [eq] at pref ⊢
   refine ⟨o,by rw [List.length_take_of_le bound];omega,?_,?_⟩
   · exact ch.prefix pref
   · rw [takeLast c t bound];convert adv using 1
     have hz':(c::t)[2*j]'(by simp;omega)=z:=(List.getElem?_eq_some_iff.mp hz).2
     rw [hz']
end PenRead
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Proofs.PenBridge

namespace PenRead
universe u
variable {P:Type u} [LinearOrder P]
/-- 首三笔闭区间相交恰是首方向的不严格推进。 -/
theorem three (a b c:Pen P) (ab:linked (a:=a) (b:=b)) (bc:linked (a:=b) (b:=c))
 (ha:advances a.dir a.start.pivot.extreme a.stop.pivot.extreme=true)
 (hb:advances b.dir b.start.pivot.extreme b.stop.pivot.extreme=true)
 (hc:advances c.dir c.start.pivot.extreme c.stop.pivot.extreme=true):
 overlapsList a.range [b.range,c.range] ↔ ¬advances a.dir c.stop.pivot.extreme a.start.pivot.extreme=true:=by
 obtain ⟨dab,eab⟩:=ab;obtain ⟨dbc,ebc⟩:=bc
 cases da:a.dir <;> cases db:b.dir <;> cases dc:c.dir <;> simp_all only [ne_eq]
 all_goals simp only [advances,↓reduceIte,decide_eq_true_eq] at *
 all_goals simp only [overlapsList,Pen.range,List.foldl_cons,List.foldl_nil,eab,ebc]
 all_goals grind
theorem batchPrices (r:PenRule) (bars:List (MergedBar P)) (tie:PenTiePolicy)
 (a b c:Pen P) (t:List (Pen P)) (e:parsePens r bars tie=a::b::c::t):
 segmentTrace .main (parsePens r bars tie) 0≠[] ↔
 (¬ advances a.dir c.stop.pivot.extreme a.start.pivot.extreme=true) ∧ later a.dir a.start.pivot.extreme c t:=by
 have chain:=parsePens_isChain_dir_links r bars tie
 have allAdv:=parsePens_advances r bars tie
 rw [e] at chain allAdv
 rw [firstOnly _ (parsePens_isChain_links _ _ _) (parsePens_penGeometry _ _ _),e,gateIff a b c t chain]
 rw [three a b c (List.isChain_cons_cons.mp chain).1 (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp chain).2).1
        (allAdv a (by simp)) (allAdv b (by simp)) (allAdv c (by simp))]
end PenRead
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Proofs.PenBridge ScanCore Chan.Proofs.SegLand

namespace PenRead
universe u
variable {P:Type u} [LinearOrder P]
/-- 输入只保留方向与两端极值；不保存原始位置、完整价列或笔表。 -/
abbrev Letter (P:Type u):=Dir × P × P
def letter (p:Pen P):Letter P:=(p.dir,p.start.pivot.extreme,p.stop.pivot.extreme)
inductive S (P:Type u) where
| start | yes | no
| one (d:Dir) (x:P) | two (d:Dir) (x:P) | skip (d:Dir) (x:P) | test (d:Dir) (x:P)
def step : S P→Letter P→S P
 | .start,(d,x,_)=>.one d x
 | .yes,_=>.yes | .no,_=>.no
 | .one d x,_=>.two d x
 | .two d x,(_,_,z)=>if advances d z x then .no else if advances d x z then .yes else .skip d x
 | .skip d x,_=>.test d x
 | .test d x,(_,_,z)=>if advances d x z then .yes else .skip d x
def accepts:S P→Bool | .yes=>true | _=>false
/-- 某个从零数偶位的笔终点严格顺向。 -/
def evenHit (d:Dir) (x:P) (l:List (Pen P)):Prop:=
 ∃ j z,l[2*j]?=some z ∧ advances d x z.stop.pivot.extreme=true
theorem hit0 (d:Dir) (x:P):¬evenHit d x []:=by simp [evenHit]
theorem hit1 (d:Dir) (x:P) (a:Pen P):evenHit d x [a] ↔ advances d x a.stop.pivot.extreme=true:=by
 constructor
 · rintro ⟨j,z,hz,ha⟩
   have bound:2*j<1:=List.getElem?_eq_some_iff.mp hz |>.1
   have eq:j=0:=by omega
   subst j;simp only [Nat.mul_zero,List.getElem?_cons_zero,Option.some.injEq] at hz;subst z;exact ha
 · intro h;exact ⟨0,a,rfl,h⟩
theorem hitMore (d:Dir) (x:P) (a b:Pen P) (t:List (Pen P)):
 evenHit d x (a::b::t) ↔ advances d x a.stop.pivot.extreme=true ∨ evenHit d x t:=by
 constructor
 · rintro ⟨j,z,hz,h⟩;cases j with
   | zero=>simp only [Nat.mul_zero,List.getElem?_cons_zero,Option.some.injEq] at hz;subst z;exact Or.inl h
   | succ j=>exact Or.inr ⟨j,z,by simpa only [Nat.mul_succ,List.getElem?_cons_succ] using hz,h⟩
 · rintro (h|⟨j,z,hz,h⟩)
   · exact ⟨0,a,rfl,h⟩
   · exact ⟨j+1,z,by simpa only [Nat.mul_succ,List.getElem?_cons_succ] using hz,h⟩
def readFrom (s:S P) (xs:List (Pen P)):Bool:=accepts ((xs.map letter).foldl step s)
theorem readCons (s:S P) (a:Pen P) (xs:List (Pen P)):readFrom s (a::xs)=readFrom (step s (letter a)) xs:=rfl
@[simp] theorem readYes (xs:List (Pen P)): readFrom .yes xs=true:=by induction xs with | nil=>rfl | cons _ _ ih=>exact ih
@[simp] theorem readNo (xs:List (Pen P)): readFrom .no xs=false:=by induction xs with | nil=>rfl | cons _ _ ih=>exact ih
theorem readTest (d:Dir) (x:P) (xs:List (Pen P)): readFrom (.test d x) xs=true ↔ evenHit d x xs:=by
 match xs with
 | []=>simp [readFrom,accepts,hit0]
 | [a]=>rw [hit1,readCons];by_cases h:advances d x a.stop.pivot.extreme=true <;> simp [step,letter,h,readFrom,accepts]
 | a::b::t=>
   rw [hitMore,readCons];by_cases h:advances d x a.stop.pivot.extreme=true
   · simp [step,letter,h]
   · simp only [step,letter,h,ite_false,Bool.false_eq_true, false_or];exact readTest d x t
theorem wordEq (r:PenRule) (bars:List (MergedBar P)) (tie:PenTiePolicy):
 let ps:=parsePens r bars tie
 (!(accepts ((ps.map letter).foldl step .start)))=(segmentTrace .main ps 0).isEmpty:=by
 dsimp only
 have orig:=firstOnly _ (parsePens_isChain_links r bars tie) (parsePens_penGeometry r bars tie)
 cases e:parsePens r bars tie with
 | nil=>
   rw [e] at orig
   have h:segmentTrace .main ([]:List (Pen P)) 0=[]:=by simpa [Admits,sizes] using orig
   rw [h];rfl
 | cons a rest=>
   cases rest with
   | nil=>
     rw [e] at orig
     have h:segmentTrace .main [a] 0=[]:=by simpa [Admits,sizes] using orig
     rw [h];rfl
   | cons b rest=>
     cases rest with
     | nil=>
       rw [e] at orig
       have h:segmentTrace .main [a,b] 0=[]:=by simpa [Admits,sizes] using orig
       rw [h];rfl
     | cons c t=>
       have eq:=batchPrices r bars tie a b c t e
       rw [e] at eq
       have aft: readFrom (.start:S P) (a::b::c::t)=true ↔ (¬advances a.dir c.stop.pivot.extreme a.start.pivot.extreme=true) ∧ evenHit a.dir a.start.pivot.extreme (c::t):=by
         change readFrom (if advances a.dir c.stop.pivot.extreme a.start.pivot.extreme then .no else if advances a.dir a.start.pivot.extreme c.stop.pivot.extreme then .yes else .skip a.dir a.start.pivot.extreme) t=true ↔ _
         rw [←readTest,readCons];simp only [step,letter]
         by_cases back: advances a.dir c.stop.pivot.extreme a.start.pivot.extreme=true <;> simp [back];rfl
       change Bool.not (readFrom .start (a::b::c::t)) = _
       have bi:readFrom .start (a::b::c::t)=true ↔ segmentTrace .main (a::b::c::t) 0≠[]:=aft.trans eq.symm
       cases z:readFrom .start (a::b::c::t) <;> simp_all
end PenRead
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt Chan.Proofs.PenBridge ScanCore

namespace PenRead.Raw
universe u
variable {P:Type u} [LinearOrder P]
abbrev Mark (P:Type u):=FractalKind×P
def mark (f:LocalFractal P):Mark P:=(f.kind,f.extreme)
def pairEdge (s t:Mark P):Letter P:=(if s.1=.bottom then .up else .down,s.2,t.2)
/-- 上次分型及已过价格门状态。 -/
abbrev G (P:Type u):=Option (Mark P)×S P
def add (g:G P) (s:Mark P):G P:=(some s,match g.1 with | none=>g.2 | some t=>step g.2 (pairEdge t s))
def beginG:G P:=(none,.start)
theorem connected (r:PenRule) (bs:List (MergedBar P)) (a:RetainedFractal P) (t:List (LocalFractal P)) (s:S P)
 (chain:(a.pivot::t).IsChain (ValidPenPair r bs)):
 ((t.map mark).foldl add (some (mark a.pivot),s)).2 = (((connectPivots a t).map letter).foldl step s):=by
 induction t generalizing a s with
 | nil=>rfl
 | cons b t ih=>
   obtain ⟨e,c⟩:=List.isChain_cons_cons.mp chain
   have ok:=And.intro e.1 e.2.1
   rw [connectPivots, dite_eq_left ok]
   exact ih ⟨b,some a.pivot,by simpa using ok⟩ _ c
end PenRead.Raw
end


end ChanLab.Base.TernaryResidual
