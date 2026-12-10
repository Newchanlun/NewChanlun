import Episodes
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics
namespace R2.Future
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
theorem actualGood (r:PenRule) (pre:List (K P)):Good (fun a=>a∈scanLocalFractals pre) (stack r pre):=
 goodFold _ _ [] _ (fun _ h=>False.elim (List.not_mem_nil h)) (fun _ h=>h)
theorem joins (r:PenRule) (bs:List (K P)) (x:Fr P) (c:C P) (t:st P) (m:Fr P×List (Fr P))
 (good:∀w∈members c,Shared w.1 c.first.1)
 (e:penPivots.linkPivot (fun a b=>decide (ValidPenPair r bs a b)) (some c) x=some m):
 ∃o,ValidPenPair r bs o x ∧ Shared o c.first.1 ∧ m.1=x ∧ Anchored m c t (⟨m,[]⟩::c::t):=by
 rw [linkReal,link] at e
 obtain ⟨w,pick,eq⟩:=Option.map_eq_some_iff.mp e
 obtain ⟨p,hp,rfl⟩:=Option.map_eq_some_iff.mp pick
 have z:=List.mem_filter.mp (List.mem_of_mem_head? hp)
 exact ⟨p.1,of_decide_eq_true z.2,good _ z.1,congrArg Prod.fst eq.symm,[],[],rfl⟩
#print axioms joins
end R2.Future
