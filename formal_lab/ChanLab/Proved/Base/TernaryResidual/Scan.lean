module

public import ChanLab.Proved.Base.TernaryResidual.Native

/-! 已封规范窗与折栈：后缀如何延长稳定前缀。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Chan.Proofs.KlineBasics Chan.Proofs.PenInvariantsBase

namespace Fold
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
end Fold
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore

namespace Fold
universe u
variable {P:Type u} [LinearOrder P]
abbrev C (P:Type u) [LinearOrder P]:=PenPivotCluster P
abbrev st (P:Type u) [LinearOrder P]:=List (C P)
def members (c:C P):=c.first::c.laterRev
def link (ok:Fr P→Bool) (p:Option (C P)):Option (List (Fr P)):=
 match p with
 | none=>some []
 | some c=>((members c).filter (fun m=>ok m.1)).head?.map (fun m=>m.1::m.2)
def undo (ok better:Fr P→Bool):st P→Option (List (Fr P)×st P)
 | []=>none
 | p::t=>
   if better p.first.1 then
     match link ok t.head? with
     | some back=>some (back,t)
     | none=>match t with | []=>none | _::earlier=>undo ok better earlier
   else none
inductive Edit (P:Type u) [LinearOrder P] where
 | keep | augment (back:List (Fr P)) | attach (back:List (Fr P)) (retained:st P)
def applied (e:Edit P) (x:Fr P) (s:st P):st P:=
 match e with
 | .keep=>s
 | .augment back=>match s with | []=>[] | a::t=>{a with laterRev:=(x,back)::a.laterRev}::t
 | .attach back t=>⟨(x,back),[]⟩::t
def onUndo : Option (List (Fr P)×st P)→Edit P | none=>.keep | some (w,t)=>.attach w t
def plan (kind:FractalKind) (ok same better:Fr P→Bool) (s:st P):Edit P:=
 match s with
 | []=>.attach [] []
 | a::t=>
   if same a.first.1 then (link ok t.head?).elim .keep .augment
   else if kind=a.first.1.kind then onUndo (undo ok better s)
   else match link ok (some a) with
     | some p=>.attach p s
     | none=>onUndo (undo ok better t)
theorem linkReal (e:Fr P→Fr P→Bool) (x:Fr P) (p:Option (C P)):
 penPivots.linkPivot e p x=(link (e · x) p).map (fun v=>(x,v)):=by
 cases p with
 | none=>rfl
 | some a=>simp [penPivots.linkPivot,link,members,Function.comp_def]
theorem undoReal (e:Fr P→Fr P→Bool) (x:Fr P) (s:st P):
 penPivots.rewindPivots e x s=(undo (e · x) (penPivots.betterExtreme x) s).map (fun ⟨b,t⟩=>(⟨(x,b),[]⟩:C P)::t):=by
 match s with
 | []=>rfl
 | [a]=>
   rw [penPivots.rewindPivots.eq_def,undo];simp only [linkReal]
   split <;> rfl
 | a::b::t=>
   rw [penPivots.rewindPivots.eq_def,undo];simp only [linkReal]
   split
   · cases z:link (e · x) (some b) with
     | none=>simpa [z] using undoReal e x t
     | some m=>simp [z]
   · rfl
termination_by s.length
theorem useUndo (e:Fr P→Fr P→Bool) (x:Fr P) (s original:st P):
 applied (onUndo (undo (e · x) (penPivots.betterExtreme x) s)) x original=(penPivots.rewindPivots e x s).getD original:=by
 rw [undoReal];cases undo (e · x) (penPivots.betterExtreme x) s <;> rfl
theorem trueStep (e:Fr P→Fr P→Bool) (x:Fr P) (s:st P):
 applied (plan x.kind (e · x) (penPivots.equalExtreme x) (penPivots.betterExtreme x) s) x s=penPivots.stepPivots e s x:=by
 cases s with
 | nil=>rfl
 | cons a t=>
   unfold plan;rw [penPivots.stepPivots]
   simp only [linkReal]
   split
   · cases link (e · x) t.head? <;> rfl
   · split
     · exact useUndo _ _ _ _
     · cases link (e · x) (some a) with
       | none=>exact useUndo _ _ _ _
       | some w=>rfl
end Fold
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Chan.Proofs.PenInvariantsBase

namespace Fold
universe u
variable {P:Type u} [LinearOrder P]
/-- 异性端点成对保护：紧邻新帧仅允许补等价位替身，旧帧及更老前缀不变。栈表以新帧在左。 -/
def Anchored (a:Fr P×List (Fr P)) (b:C P) (old s:st P):Prop:=
 ∃front alt,s=front++⟨a,alt⟩::b::old
theorem unchanged {s:st P} {a:C P} {b:C P} {old:st P} (tail:a::b::old <:+ s):
 Anchored a.first b old s:=by rcases tail with ⟨front,rfl⟩;exact ⟨front,a.laterRev,rfl⟩
theorem undoProtect (e:Fr P→Fr P→Bool) (x:Fr P) (a b:C P) (old front:st P)
 (da:penPivots.betterExtreme x a.first.1=false) (db:penPivots.betterExtreme x b.first.1=false)
 (out:st P) (res:penPivots.rewindPivots e x (front++a::b::old)=some out): a::b::old <:+ out:=by
 match front with
 | []=>rw [List.nil_append,penPivots.rewindPivots.eq_def] at res;simp [da] at res
 | [p]=>
   rw [List.cons_append,List.nil_append,penPivots.rewindPivots.eq_def] at res
   simp only [List.head?_cons] at res
   split at res
   · cases h:penPivots.linkPivot e (some a) x with
     | some m=>simp only [h,Option.some.injEq] at res;subst out;exact ⟨[_],rfl⟩
     | none=>simp only [h] at res;rw [penPivots.rewindPivots.eq_def] at res;simp [db] at res
   · contradiction
 | p::q::t=>
   simp only [List.cons_append] at res
   rw [penPivots.rewindPivots.eq_def] at res
   simp only [List.head?_cons] at res
   split at res
   · cases h:penPivots.linkPivot e (some q) x with
     | some m=>simp only [h,Option.some.injEq] at res;subst out;exact ⟨_::q::t,rfl⟩
     | none=>simp only [h] at res;exact undoProtect e x a b old t da db out res
   · contradiction
termination_by front.length
theorem undoGet (e:Fr P→Fr P→Bool) (x:Fr P) (a b:C P) (old front fallback:st P)
 (da:penPivots.betterExtreme x a.first.1=false) (db:penPivots.betterExtreme x b.first.1=false)
 (h:Anchored a.first b old fallback):
 Anchored a.first b old ((penPivots.rewindPivots e x (front++a::b::old)).getD fallback):=by
 cases z:penPivots.rewindPivots e x (front++a::b::old) with
 | none=>exact h
 | some v=>exact unchanged (undoProtect e x a b old front da db v z)
theorem nextAnchored (e:Fr P→Fr P→Bool) (x:Fr P) (a:Fr P×List (Fr P)) (b:C P) (old s:st P)
 (h:Anchored a b old s) (da:penPivots.betterExtreme x a.1=false) (db:penPivots.betterExtreme x b.first.1=false):
 Anchored a b old (penPivots.stepPivots e s x):=by
 obtain ⟨front,alt,rfl⟩:=h
 let u:C P:=⟨a,alt⟩
 have oldA (front:st P):Anchored a b old (front++u::b::old):=⟨front,alt,rfl⟩
 cases front with
 | nil=>
   rw [List.nil_append,penPivots.stepPivots]
   split
   · split <;> exact ⟨[],_,rfl⟩
   · split
     · exact undoGet e x u b old [] _ da db (oldA [])
     · split
       · exact ⟨[_],alt,rfl⟩
       · rw [penPivots.rewindPivots.eq_def];simp only [db,Bool.false_eq_true,ite_false,Option.getD_none];exact oldA []
 | cons p t=>
   rw [List.cons_append,penPivots.stepPivots]
   split
   · split <;> exact ⟨_::t,alt,rfl⟩
   · split
     · exact undoGet e x u b old (p::t) _ da db (oldA (p::t))
     · split
       · exact ⟨_::p::t,alt,rfl⟩
       · exact undoGet e x u b old t _ da db (oldA (p::t))
theorem foldAnchored (e:Fr P→Fr P→Bool) (xs:List (Fr P)) (a:Fr P×List (Fr P)) (b:C P) (old s:st P)
 (h:Anchored a b old s) (no:∀x∈xs,penPivots.betterExtreme x a.1=false ∧ penPivots.betterExtreme x b.first.1=false):
 Anchored a b old (xs.foldl (penPivots.stepPivots e) s):=by
 induction xs generalizing s with
 | nil=>exact h
 | cons x t ih=>
   obtain ⟨f,g⟩:=no x (by simp)
   exact ih _ (nextAnchored e x a b old _ h f g) (fun z hz=>no z (by simp [hz]))
def Shared (a b:Fr P):Prop:=a.kind=b.kind ∧ a.extreme=b.extreme
end Fold
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Chan.Proofs.PenInvariantsBase

namespace Fold
universe u
variable {P:Type u} [LinearOrder P]
def walk (r:PenRule) (bs:List (K P)) (s:st P) (xs:List (Fr P)):=xs.foldl (penPivots.stepPivots (fun a b=>decide (ValidPenPair r bs a b))) s
end Fold
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Chan.Proofs.KlineBasics

namespace Fold
universe u
variable {P:Type u} [LinearOrder P]
def Good (A:Fr P→Prop) (s:st P):Prop:=∀c∈s,∀m∈members c,A m.1 ∧ Shared m.1 c.first.1
theorem undoSub (f d:Fr P→Bool) (s:st P) (w:List (Fr P)) (t:st P) (h:undo f d s=some (w,t)):t<:+s:=by
 match s with
 | []=>simp [undo] at h
 | [p]=>simp only [undo,link,List.head?_nil] at h
        split at h <;> simp_all
 | p::q::z=>
   rw [undo] at h;simp only [List.head?_cons] at h
   split at h
   · cases e:link f (some q) with
     | some v=>simp only [e,Option.some.injEq,Prod.mk.injEq] at h;rw [←h.2];exact ⟨[p],rfl⟩
     | none=>simp only [e] at h;exact (undoSub f d z w t h).trans ⟨[p,q],rfl⟩
   · contradiction
termination_by s.length
theorem pushGood (A:Fr P→Prop) (x:Fr P) (w:List (Fr P)) (t:st P) (g:Good A t) (ax:A x):
 Good A (⟨(x,w),[]⟩::t):=by
 intro c hc m hm;rcases List.mem_cons.mp hc with rfl|hc
 · simp only [members,List.mem_singleton] at hm;subst m;exact ⟨ax,rfl,rfl⟩
 · exact g c hc m hm
theorem rewindGood (A:Fr P→Prop) (s fallback:st P) (e:Fr P→Fr P→Bool) (x:Fr P)
 (ax:A x) (g:Good A s) (fb:Good A fallback):Good A ((penPivots.rewindPivots e x s).getD fallback):=by
 rw [undoReal];cases he:undo (e · x) (penPivots.betterExtreme x) s with
 | none=>exact fb
 | some v=>
   obtain ⟨w,t⟩:=v
   have suf:=undoSub _ _ s w t he
   exact pushGood A x w t (fun c hc=>g c (suf.subset hc)) ax
theorem heads (e:Fr P→Fr P→Bool) (p:Option (C P)) (x:Fr P) (v:Fr P×List (Fr P))
 (h:penPivots.linkPivot e p x=some v):v.1=x:=by rw [linkReal] at h;obtain ⟨w,_,rfl⟩:=Option.map_eq_some_iff.mp h;rfl
theorem goodStep (A:Fr P→Prop) (e:Fr P→Fr P→Bool) (x:Fr P) (s:st P)
 (g:Good A s) (ax:A x):Good A (penPivots.stepPivots e s x):=by
 cases s with
 | nil=>exact pushGood A x [] [] (fun _ h=>False.elim (List.not_mem_nil h)) ax
 | cons c t=>
   have rest:Good A t:=fun a ha=>g a (by simp [ha])
   rw [penPivots.stepPivots];split
   · rename_i sm;simp only [penPivots.equalExtreme,Bool.and_eq_true,decide_eq_true_eq] at sm
     cases le:penPivots.linkPivot e t.head? x with
     | none=>exact g
     | some w=>
       have hw:=heads _ _ _ _ le
       intro a ha m hm
       rcases List.mem_cons.mp ha with rfl|ht
       · simp only [members,List.mem_cons] at hm
         rcases hm with rfl|rfl|mem
         · exact g c (by simp) c.first (by simp [members])
         · exact ⟨hw ▸ ax,hw ▸ sm⟩
         · exact g c (by simp) m (by simp [members,mem])
       · exact rest a ht m hm
   · split
     · exact rewindGood A _ _ e x ax g g
     · cases le:penPivots.linkPivot e (some c) x with
       | none=>exact rewindGood A t _ e x ax rest g
       | some w=>have eq:=heads _ _ _ _ le;rcases w with ⟨v,l⟩;change v=x at eq;subst v;exact pushGood A x l _ g ax
theorem goodFold (A:Fr P→Prop) (e:Fr P→Fr P→Bool) (s:st P) (l:List (Fr P))
 (g:Good A s) (xs:∀x∈l,A x):Good A (l.foldl (penPivots.stepPivots e) s):=by
 induction l generalizing s with
 | nil=>exact g
 | cons a t ih=>exact ih _ (goodStep A e a s g (xs a (by simp))) (fun x hx=>xs x (by simp [hx]))
def stack (r:PenRule) (pre:List (K P)):st P:=
 (scanLocalFractals pre).foldl (penPivots.stepPivots (fun a b=>decide (ValidPenPair r pre a b))) []
end Fold
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Chan.Proofs.KlineBasics

namespace Fold
universe u
variable {P:Type u} [LinearOrder P]
theorem endBound (v:K P) (l:List (K P)) (b:Fr P) (mem:b∈endWindow (v::l.reverse)):
 l.length-1≤b.center:=by
 generalize e:l.reverse=r at mem
 have size:=List.length_reverse (as:=l);rw [e] at size
 cases r with
 | nil=>simp [endWindow] at mem
 | cons a t=>cases t with
   | nil=>simp [endWindow] at mem
   | cons z rest=>
     simp only [endWindow,window3,scanFractalsFrom] at mem
     split at mem <;> simp_all [LocalFractal.center]
theorem suffixScan (pre tail:List (K P)):∃extra,
 scanLocalFractals (pre++tail)=scanLocalFractals pre++extra ∧ ∀b∈extra,pre.length-1≤b.center:=by
 induction tail using List.reverseRecOn with
 | nil=>exact ⟨[],by simp,by simp⟩
 | append_singleton l b ih=>
   obtain ⟨z,eq,prop⟩:=ih
   have sn:=scanSnoc (pre++l).reverse b
   simp only [List.reverse_cons,List.reverse_reverse] at sn
   refine ⟨z++endWindow (b::(pre++l).reverse),?_,?_⟩
   · rw [←List.append_assoc,sn,eq,List.append_assoc]
   · intro v hv;rcases List.mem_append.mp hv with h|h
     · exact prop _ h
     · have le:=endBound b (pre++l) v h;simp at le;omega
theorem sameFold (r:PenRule) (pre tail:List (K P)):
 (scanLocalFractals pre).foldl (penPivots.stepPivots (fun a b=>decide (ValidPenPair r (pre++tail) a b))) []=stack r pre:=by
 unfold stack
 apply ScanCore.foldRight
 intro x mem a
 have eq: (pre++tail).take pre.length=pre.take pre.length:=by simp
 exact decide_eq_decide.mpr (validPenPair_congr_take r _ _ pre.length a x eq (by simpa [scanLocalFractals] using centerBound 0 pre x mem))
/-- 追加原始棒后，可从此前已封前缀的栈继续扫描。此处只需要真实折栈，不建查询表。 -/
theorem extendFold (pol : InitIncludePolicy) (h t : List (Bar P)) :
    let pre := (norm pol h).dropLast
    let full := norm pol (h++t)
    ∃ extra, stack oldPenRule full = walk oldPenRule full (stack oldPenRule pre) extra := by
  dsimp only
  let pre := (norm pol h).dropLast
  obtain ⟨rest,eq⟩ := klineNormalize_dropLast_prefix pol h t
  have ze : norm pol (h++t) = pre++rest := eq.symm
  obtain ⟨extra,sc,_⟩ := suffixScan pre rest
  refine ⟨extra,?_⟩
  rw [ze]; unfold stack walk; rw [sc,List.foldl_append,sameFold]; rfl
end Fold
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Fold

namespace Guard
universe u
variable {P:Type u} [LinearOrder P]
abbrev M (P:Type u):=FractalKind×P
def mark (x:Fr P):M P:=(x.kind,x.extreme)
def spine (s:st P):List (M P):=s.map (fun c=>mark c.first.1)
/-- 真实存证前驱可能不是该帧的 first，却必具有相同的极性与价格。 -/
def Sound:st P→Prop
 | []=>True
 | c::t=>(∀m∈members c,mark m.1=mark c.first.1 ∧ m.2.map mark=spine t) ∧ Sound t
theorem linkSpine (e:Fr P→Fr P→Bool) (x:Fr P) (s:st P) (ok:Sound s) (w:List (Fr P))
 (event:link (e · x) s.head?=some w):w.map mark=spine s:=by
 cases s with
 | nil=>simp [link] at event;rw [event];rfl
 | cons a t=>
   simp only [List.head?_cons,link,Option.map_eq_some_iff] at event
   obtain ⟨p,hp,rfl⟩:=event
   have z:=ok.1 p (List.mem_of_mem_filter (List.mem_of_mem_head? hp))
   simp only [List.map_cons,z.1,z.2];rfl
theorem push (s:st P) (x:Fr P) (w:List (Fr P)) (g:Sound s) (eq:w.map mark=spine s):Sound (⟨(x,w),[]⟩::s):=by
 refine ⟨?_,g⟩;intro m hm;simp [members] at hm;subst m;exact ⟨rfl,eq⟩
theorem undoSpine (e:Fr P→Fr P→Bool) (x:Fr P) (s:st P) (g:Sound s) (w:List (Fr P)) (t:st P)
 (res:undo (e · x) (penPivots.betterExtreme x) s=some (w,t)):Sound t ∧ w.map mark=spine t:=by
 match s with
 | []=>simp [undo] at res
 | [p]=>
   simp only [undo,List.head?_nil,link] at res;split at res
   · obtain ⟨rfl,rfl⟩:=Option.some.inj res;exact ⟨trivial,rfl⟩
   · contradiction
 | p::b::l=>
   rw [undo] at res;split at res
   · cases le:link (e · x) (some b) with
     | none=>simp only [List.head?_cons,le] at res;exact undoSpine e x l g.2.2 w t res
     | some v=>simp only [List.head?_cons,le,Option.some.injEq,Prod.mk.injEq] at res
               obtain ⟨rfl,rfl⟩:=res;exact ⟨g.2,linkSpine e x (b::l) g.2 _ le⟩
   · contradiction
termination_by s.length
theorem und (e:Fr P→Fr P→Bool) (x:Fr P) (s orig:st P) (g:Sound s) (saved:Sound orig):
 Sound (applied (onUndo (undo (e · x) (penPivots.betterExtreme x) s)) x orig):=by
 cases eq:undo (e · x) (penPivots.betterExtreme x) s with
 | none=>exact saved
 | some p=>rcases p with ⟨w,t⟩;have z:=undoSpine e x s g w t eq;exact push t x w z.1 z.2
theorem step (e:Fr P→Fr P→Bool) (x:Fr P) (s:st P) (g:Sound s):Sound (penPivots.stepPivots e s x):=by
 rw [←trueStep]
 cases s with
 | nil=>exact push [] x [] trivial rfl
 | cons a t=>
   simp only [plan];split
   · rename_i both;cases le:link (e · x) t.head? with
     | none=>exact g
     | some w=>
       have match':mark x=mark a.first.1:=by simpa [mark,penPivots.equalExtreme] using both
       refine ⟨?_,g.2⟩;intro m hm
       change m∈a.first::(x,w)::a.laterRev at hm
       rcases List.mem_cons.mp hm with rfl|hh
       · exact g.1 _ (by simp [members])
       · rcases List.mem_cons.mp hh with rfl|hh
         · exact ⟨match',linkSpine e x t g.2 w le⟩
         · exact g.1 _ (by simp [members,hh])
   · split
     · exact und e x _ _ g g
     · cases le:link (e · x) (some a) with
       | none=>exact und e x _ _ g.2 g
       | some w=>exact push (a::t) x w g (linkSpine e x _ g w le)
theorem soundFold (e:Fr P→Fr P→Bool) (s:st P) (g:Sound s) (l:List (Fr P)):Sound (l.foldl (penPivots.stepPivots e) s):=by
 induction l generalizing s with
 | nil=>exact g
 | cons x t ih=>exact ih _ (step e x s g)
theorem actual (r:PenRule) (bars:List (K P)):Sound (stack r bars):=soundFold _ [] trivial _
theorem anchorSpine (s:st P) (g:Sound s):(Anchor.anchor s).map mark=(spine s).reverse:=by
 cases s with
 | nil=>rfl
 | cons a t=>
   have z:=g.1 a.first (by simp [members])
   simp [Anchor.anchor,spine,List.map_reverse,List.map_cons,z.2]
end Guard
end

end ChanLab.Base.TernaryResidual
