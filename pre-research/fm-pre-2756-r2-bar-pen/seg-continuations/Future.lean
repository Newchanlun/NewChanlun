import Consume
import Mathlib.SetTheory.Cardinal.Finite
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics Chan.Proofs.PenInvariantsBase
namespace R2.Future
universe u
variable {P:Type u} [LinearOrder P]
abbrev K (P:Type u) [LinearOrder P]:=MergedBar P
abbrev Fr (P:Type u) [LinearOrder P]:=LocalFractal P
abbrev norm (pol:InitIncludePolicy) (h:List (Bar P)):=klineNormalize pol h
theorem rawTime (pol:InitIncludePolicy) (h:List (Bar P)) (a b:Fr P)
 (ma:a∈scanLocalFractals (norm pol h)) (mb:b∈scanLocalFractals (norm pol h)) (ab:a.first<b.first):
 a.extremeAt < b.extremeAt:=by
 let xs:=norm pol h
 have geta:= (scanLocalFractals_bars_getElem? _ ma).2.1
 have getb:= (scanLocalFractals_bars_getElem? _ mb).2.1
 have m₁:=List.mem_of_getElem? geta;have m₂:=List.mem_of_getElem? getb
 have src:xs.Pairwise (fun p q=>p.source.last<q.source.first):=by
   let : Trans (fun (p q:K P)=>p.source.last<q.source.first) (fun (p q:K P)=>p.source.last<q.source.first) (fun (p q:K P)=>p.source.last<q.source.first):=⟨fun {_ b _} f g=>lt_trans (lt_of_lt_of_le f b.source.ordered) g⟩
   apply List.isChain_iff_pairwise.mp
   exact (klineNormalize_source_chain pol h).imp (fun {_ _} eq=>by omega)
 have early:=List.pairwise_iff_getElem.mp src a.center b.center (List.getElem?_eq_some_iff.mp geta).1 (List.getElem?_eq_some_iff.mp getb).1 (by unfold LocalFractal.center;omega)
 rw [(List.getElem?_eq_some_iff.mp geta).2,(List.getElem?_eq_some_iff.mp getb).2] at early
 have l₁:=(klineNormalize_lowAt pol h a.middle m₁).2.1;have h₁:=(klineNormalize_highAt pol h a.middle m₁).2.1
 have l₂:=(klineNormalize_lowAt pol h b.middle m₂).1;have h₂:=(klineNormalize_highAt pol h b.middle m₂).1
 cases e:a.kind <;> cases f:b.kind <;> simp [LocalFractal.extremeAt,e,f] <;> omega
def mergeBox (a b:Bar P):Bar P:=⟨min a.lo b.lo,max a.hi b.hi,(min_le_left _ _).trans (a.ordered.trans (le_max_left _ _))⟩
def covers (v w:P) (a:Bar P):Prop:=v≤a.lo ∧ a.hi≤w
theorem coversMerge (v w:P) (a b:Bar P):covers v w (mergeBox a b) ↔ covers v w a ∧ covers v w b:=by
 simp only [covers,mergeBox,le_min_iff,max_le_iff];tauto
def wrap (o:Option (Bar P)) (a:K P):Option (Bar P):=some (o.elim a.range (mergeBox · a.range))
def boxOK (v w:P) (o:Option (Bar P)):Prop:=∀b∈o,covers v w b
theorem boxFold (v w:P) (xs:List (K P)) (o:Option (Bar P)):
 boxOK v w (xs.foldl wrap o) ↔ boxOK v w o ∧ ∀b∈xs,covers v w b.range:=by
 induction xs generalizing o with
 | nil=>simp
 | cons a t ih=>
   rw [List.foldl_cons,ih];cases o <;> simp [boxOK,wrap,coversMerge,and_assoc]
structure Key (P:Type u) [LinearOrder P] where
 kind:FractalKind
 mid:Bar P
 age:Fin 5
 box:Option (Bar P)
 deriving DecidableEq
def cap (n:Nat):Fin 5:=⟨min n 4,by omega⟩
def atCut (pre:List (K P)) (a:Fr P):Key P:=
 ⟨a.kind,a.middle.range,cap (pre.length-a.center),(pre.drop a.center).foldl wrap none⟩
def extend (k:Key P) (xs:List (K P)):Key P:=
 {k with age:=cap (k.age.val+xs.length),box:=xs.foldl wrap k.box}
theorem app (pre tail:List (K P)) (a:Fr P) (h:a.center≤pre.length):
 atCut (pre++tail) a=extend (atCut pre a) tail:=by
 simp only [atCut,extend,List.length_append,List.drop_append_of_le_length h,List.foldl_append,Key.mk.injEq,true_and,and_true]
 apply Fin.ext;change min (pre.length+tail.length-a.center) 4=min (min (pre.length-a.center) 4+tail.length) 4;omega
def extreme (k:Key P):P:=match k.kind with | .top=>k.mid.hi | .bottom=>k.mid.lo
theorem ex (pre:List (K P)) (a:Fr P):extreme (atCut pre a)=a.extreme:=by cases e:a.kind <;> simp [extreme,atCut,LocalFractal.extreme,e]
def Test (k:Key P) (age:Nat) (post:List (K P)) (b:Fr P):Prop:=
 let lo:=min (extreme k) b.extreme
 let hi:=max (extreme k) b.extreme
 k.kind≠b.kind ∧ 4≤k.age.val+age ∧
 (if k.kind=.bottom then k.mid.strictUp b.middle.range else b.middle.range.strictUp k.mid) ∧
 boxOK lo hi k.box ∧ ∀q∈post,covers lo hi q.range
theorem splitSlice (pre tail:List (K P)) (i j:Nat) (hi:i≤pre.length) (hj:pre.length≤j):
 ((pre++tail).drop i).take (j-i+1)=pre.drop i++tail.take (j-pre.length+1):=by
 rw [List.drop_append_of_le_length hi,List.take_append,List.take_of_length_le]
 · simp only [List.length_drop];congr 2;omega
 · simp;omega
theorem edge (pol:InitIncludePolicy) (h:List (Bar P)) (pre tail:List (K P)) (eq:norm pol h=pre++tail)
 (a b:Fr P) (ma:a∈scanLocalFractals (norm pol h)) (mb:b∈scanLocalFractals (norm pol h))
 (ia:a.center≤pre.length) (ib:pre.length≤b.center):
 ValidPenPair oldPenRule (norm pol h) a b ↔ Test (atCut pre a) (b.center-pre.length) (tail.take (b.center-pre.length+1)) b:=by
 unfold Test;dsimp only;rw [ex]
 have guard : 4≤(cap (pre.length-a.center)).val+(b.center-pre.length) ↔ a.center+4≤b.center:=by change 4≤min (pre.length-a.center) 4+(b.center-pre.length) ↔ _;omega
 unfold ValidPenPair
 simp only [oldPenRule,atCut,guard,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,Bool.false_eq_true,false_implies,true_and,eq,splitSlice _ _ _ _ ia ib,List.mem_append]
 rw [boxFold];simp only [boxOK,Option.not_mem_none,false_implies]
 constructor
 · rintro ⟨k,_,span,_,geom,all⟩
   refine ⟨k,span,geom,⟨fun _=>trivial,?_⟩,?_⟩
   · intro q hq;exact all q (Or.inl hq)
   · intro q hq;exact all q (Or.inr hq)
 · rintro ⟨k,span,geom,⟨_,old⟩,new⟩
   have f:a.first+3≤b.first:=by unfold LocalFractal.center at span;omega
   exact ⟨k,f,span,by have:=rawTime pol h a b ma mb (by omega);omega,geom,fun q v=>v.elim (old q) (new q)⟩
end R2.Future
