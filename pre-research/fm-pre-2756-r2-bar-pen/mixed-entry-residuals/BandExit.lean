import Paths
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs T3Local
namespace Mixed
abbrev Lows (s:st F):Prop:=match s with
  | a::b::_=>Low (mark a.first.1) ∧ Low (mark b.first.1)
  | _=>False
theorem noBeat {x a:Fr F} (lo:Low (mark a)) (small:mark x≠top) : penPivots.betterExtreme x a=false:=by
  rcases lo with eq|eq
  · exact cannotBeat _ _ (.inl eq)
  · obtain ⟨ka,p⟩:=Prod.mk.inj eq
    change a.kind=.top at ka;change a.extreme=1 at p
    apply Bool.eq_false_iff.mpr;intro yes
    simp only [penPivots.betterExtreme,ka,p,ite_true,Bool.and_eq_true,decide_eq_true_eq] at yes
    have gt:=yes.2;change 1<x.extreme.val at gt
    exact small (Prod.ext yes.1 (by apply Fin.ext;have:=x.extreme.isLt;change x.extreme.val=2;omega))
theorem lowFrom {x a:V} (g:Geo a x) (l:Low a) (no:x≠top):Low x:=by
  rcases place g with p|p|p
  · exact p.2
  · exact False.elim (disjointBand a l p.1)
  · rcases p with ⟨_,k⟩|⟨k,_⟩
    · exact False.elim (no k)
    · rcases l with eq|eq <;> rw [eq] at k <;> contradiction
theorem afterLink (p:InitIncludePolicy) (h:List (Bar F)) (x:Fr F) (a:C F) (t:st F) (w:Path)
    (sd:Sound (a::t)) (linked:link (E p h · x) (some a)=some w):
    Geo (mark a.first.1) (mark x):=by
  obtain ⟨m,hm,v⟩:=(found _ a).mp ⟨w,linked⟩
  rw [←(sd.1 m hm).1];exact geo (of_decide_eq_true v)
theorem linkedFrames (p:InitIncludePolicy) (h:List (Bar F)) (a b:C F) (t:st F)
    (g:Tied (E p h) (a::b::t)) (sd:Sound (a::b::t)):
    Geo (mark b.first.1) (mark a.first.1):=by
  obtain ⟨m,hm,ed⟩:=(List.isChain_cons_cons.mp g).1
  rw [←(sd.2.1 m hm).1];exact geo (of_decide_eq_true ed)

theorem quietStep (p:InitIncludePolicy) (h:List (Bar F)) (x:Fr F) (s:st F)
    (sd:Sound s) (lo:Lows s) (no:mark x≠top):
    let n:=applied (localPlan (E p h) x s) x s
    s.length≤n.length ∧ Lows n := by
  match s with
  | []|[_]=>contradiction
  | a::b::t=>
    simp only [localPlan,List.head?_cons];split
    · cases lk:link (E p h · x) (some b) <;> exact ⟨by simp [applied],lo⟩
    · split
      · simp only [undo₁,noBeat lo.1 no,Bool.false_eq_true,ite_false];exact ⟨le_rfl,lo⟩
      · cases lk:link (E p h · x) (some a) with
        | some w=>exact ⟨by simp [applied],lowFrom (afterLink _ _ _ _ _ _ sd lk) lo.1 no,lo.1⟩
        | none=>simp only [undo₁,noBeat lo.2 no,Bool.false_eq_true,ite_false];exact ⟨le_rfl,lo⟩

theorem breakout (p:InitIncludePolicy) (h:List (Bar F)) (x:Fr F) (s:st F)
    (mx:x∈scanLocalFractals (norm p h)) (seen:Earlier p h x s) (g:Tied (E p h) s) (sd:Sound s)
    (deep:5≤s.length) (lo:Lows s) (hi:mark x=top):
    Locked (applied (localPlan (E p h) x s) x s) := by
  obtain ⟨kx,px⟩:=Prod.mk.inj hi
  change x.kind=.top at kx;change x.extreme=2 at px
  have beat (a:Fr F) (e:mark a=(.top,1)):penPivots.betterExtreme x a=true:=by
    obtain ⟨k,v⟩:=Prod.mk.inj e
    simp only [penPivots.betterExtreme,kx,px,(show a.kind=.top from k),(show a.extreme=1 from v)]
    decide
  have notEqual (a:Fr F) (l:Low (mark a)):penPivots.equalExtreme x a=false:=by
    apply Bool.eq_false_iff.mpr;intro yes
    have eq:mark x=mark a:=by simpa [penPivots.equalExtreme,mark] using yes
    rcases l with k|k <;> rw [hi,k] at eq <;> contradiction
  match s with
  | []|[_]|[_,_]=>simp at deep
  | a::b::c::t=>
    have hd:=lo.1;have second:=lo.2
    have geoPair:=linkedFrames p h a b (c::t) g sd
    rcases hd with ak|ak
    · have ka: a.first.1.kind=.bottom:=congrArg Prod.fst ak
      have bk:mark b.first.1=(.top,1):=by
        rcases second with bk|bk
        · exact False.elim (geoPair.1 (by rw [bk,ak]))
        · exact bk
      simp only [localPlan,notEqual _ (.inl ak),Bool.false_eq_true,ite_false,kx,ka,reduceCtorEq]
      cases le:link (E p h · x) (some a) with
      | some w=>exact ⟨(x,w),a,b::c::t,⟨[],[],rfl⟩,Or.inr ⟨hi,ak⟩,by simp⟩
      | none=>
        obtain ⟨⟨w,lk⟩,tw⟩:=immediate p h x b c t mx (earlyTail seen) g.tail sd.2 (beat _ bk)
        simp only [undo₁,beat _ bk,ite_true,List.head?_cons,lk,Option.map_some]
        exact ⟨(x,w),c,t,⟨[],[],rfl⟩,tw,by simp only [List.length_cons] at deep;omega⟩
    · have ka:a.first.1.kind=.top:=congrArg Prod.fst ak
      obtain ⟨⟨w,lk⟩,tw⟩:=immediate p h x a b (c::t) mx seen g sd (beat _ ak)
      simp only [localPlan,notEqual _ (.inr ak),Bool.false_eq_true,ite_false,kx,ka,ite_true,undo₁,beat _ ak,List.head?_cons,lk,Option.map_some]
      exact ⟨(x,w),b,c::t,⟨[],[],rfl⟩,tw,by simp only [List.length_cons] at deep ⊢;omega⟩

theorem splitWalk (P:Path→Prop) (up:∀x w,P w→P (x::w)) (p:InitIncludePolicy) (h:List (Bar F))
    (pre more:Path) (sc:scanLocalFractals (norm p h)=pre++more)
    (deep:5≤(walkPre p h pre).length) (lo:Lows (walkPre p h pre)) (head:TopTwo P (walkPre p h pre)):
    (top∈more.map mark → Locked (stack oldPenRule (norm p h))) ∧
    (top∉more.map mark → TopTwo P (stack oldPenRule (norm p h))) := by
  induction more generalizing pre with
  | nil=>simp only [List.append_nil] at sc
         have z:stack oldPenRule (norm p h)=walkPre p h pre:=by simp only [stack,walkPre,sc]
         exact ⟨by simp,fun _=>z ▸ head⟩
  | cons x t ih=>
    let s:=walkPre p h pre;let n:=applied (localPlan (E p h) x s) x s
    have ⟨mx,seen,g,sd⟩:=reach p h pre t x sc
    have exactStep:n=penPivots.stepPivots (E p h) s x:=scanExact _ _ _ _ _ sc
    by_cases high:mark x=top
    · have lock:Locked n:=breakout p h x _ mx seen g sd deep lo high
      rw [exactStep] at lock
      refine ⟨fun _=>?_,by simp [high]⟩
      unfold stack;rw [sc,List.foldl_append,List.foldl_cons];exact lockPersists _ _ _ lock
    · obtain ⟨mon,kept⟩:=quietStep p h x s sd lo high
      have path:=transport P up (E p h) x s head mon
      have next:walkPre p h (pre++[x])=n:=by rw [exactStep];simp [walkPre,s]
      have go:=ih (pre++[x]) (by simpa using sc) (next ▸ deep.trans mon) (next ▸ kept) (next ▸ path)
      simpa [high,Ne.symm high] using go
#print axioms splitWalk
end Mixed
