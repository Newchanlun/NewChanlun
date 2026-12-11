module

public import ChanLab.Proved.Base.MixedEntry.Scan

/-! 从两帧低带追踪到真正的顶 2；用首对保护排除后来修补换掉已锁定的顶。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Fold Guard Drop
namespace MixedEntry
abbrev Lows (s:st F):Prop:=match s with
  | a::b::_=>Low (mark a.first.1) ∧ Low (mark b.first.1)
  | _=>False
theorem quietStep (p:InitIncludePolicy) (h:List (Bar F)) (x:Fr F) (s:st F)
    (sd:Sound s) (lo:Lows s) (no:mark x≠top):
    let n:=applied (localPlan (E p h) x s) x s
    s.length≤n.length ∧ Lows n := by
  have afterLink (p:InitIncludePolicy) (h:List (Bar F)) (x:Fr F) (a:C F) (t:st F) (w:Path)
      (sd:Sound (a::t)) (linked:link (E p h · x) (some a)=some w):
      Geo (mark a.first.1) (mark x):=by
    obtain ⟨m,hm,v⟩:=(found _ a).mp ⟨w,linked⟩
    rw [←(sd.1 m hm).1];exact geo (of_decide_eq_true v)
  have lowFrom {x a:V} (g:Geo a x) (l:Low a) (no:x≠top):Low x:=by
    rcases place g with p|p|p
    · exact p.2
    · exact False.elim (disjointBand a l p.1)
    · rcases p with ⟨_,k⟩|⟨k,_⟩
      · exact False.elim (no k)
      · rcases l with eq|eq <;> rw [eq] at k <;> contradiction
  have noBeat {x a:Fr F} (lo:Low (mark a)) (small:mark x≠top) : penPivots.betterExtreme x a=false:=by
    rcases lo with eq|eq
    · exact cannotBeat _ _ (.inl eq)
    · obtain ⟨ka,p⟩:=Prod.mk.inj eq
      change a.kind=.top at ka;change a.extreme=1 at p
      apply Bool.eq_false_iff.mpr;intro yes
      simp only [penPivots.betterExtreme,ka,p,ite_true,Bool.and_eq_true,decide_eq_true_eq] at yes
      have gt:=yes.2;change 1<x.extreme.val at gt
      exact small (Prod.ext yes.1 (by apply Fin.ext;have:=x.extreme.isLt;change x.extreme.val=2;omega))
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
  have linkedFrames (p:InitIncludePolicy) (h:List (Bar F)) (a b:C F) (t:st F)
      (g:Tied (E p h) (a::b::t)) (sd:Sound (a::b::t)):
      Geo (mark b.first.1) (mark a.first.1):=by
    obtain ⟨m,hm,ed⟩:=(List.isChain_cons_cons.mp g).1
    rw [←(sd.2.1 m hm).1];exact geo (of_decide_eq_true ed)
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
end MixedEntry
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Chan.Proofs.KlineBasics Chan.Proofs.PenInvariantsBase Fold Guard Drop
namespace MixedEntry
structure Pin (old:List (K F)) (a b:Fr F):Prop where
  am:a∈scanLocalFractals old
  bm:b∈scanLocalFractals old
  ceiling:mark b=top
  pre:beforeChoice (rawEdge oldPenRule old) (scanLocalFractals old) none a b=none
  prefer:preferChoice .preferEarlier (rawEdge oldPenRule old) (scanLocalFractals old) none a b=none
  inner:midChoice (rawEdge oldPenRule old) (scanLocalFractals old) a b=none
  fixedSecond:∀x∈scanLocalFractals old, ¬(penPivots.preferPivot .preferEarlier x b=true ∧ rawEdge oldPenRule old a x=true)

theorem noMove {old a b} (pin:Pin old a b) (post:List (K F)) (x:Fr F) (mem:x∈scanLocalFractals (old++post)):
    ¬(penPivots.preferPivot .preferEarlier x b=true ∧ rawEdge oldPenRule (old++post) a x=true):=by
  rintro ⟨pr,ed⟩
  have early:x.first<b.first:=by
    have no:=cannotBeat x b (.inr pin.ceiling)
    simp only [penPivots.preferPivot,no,Bool.false_or,Bool.and_eq_true,ite_true,decide_eq_true_eq] at pr
    exact pr.2
  obtain ⟨extra,sc,late⟩:=suffixScan old post
  rcases List.mem_append.mp (sc ▸ mem) with m|m
  · apply pin.fixedSecond _ m ⟨pr,?_⟩
    apply decide_eq_true;apply (validPenPair_congr_take oldPenRule (old++post) old old.length a x (by simp) ?_).mp (of_decide_eq_true ed)
    have le:=centerBound 0 old x m;simp at le;omega
  · have lo:=late x m
    have hi:=centerBound 0 old b pin.bm;simp at hi
    unfold LocalFractal.center at lo hi;omega

theorem slotPin {old a b} (p:Pin old a b) (post:List (K F)) (tail:Path) (k:Option Path):
    slot .preferEarlier (rawEdge oldPenRule (old++post)) (scanLocalFractals (old++post)) none a b tail k=k:=by
  rw [stableSlotRaw _ _ _ _ _ _ _ p.am p.bm]
  change slot .preferEarlier (rawEdge oldPenRule old) (scanLocalFractals old) none a b tail k=k
  simp only [slot,p.pre,p.prefer,p.inner]
theorem fixedPair {old a b} (p:Pin old a b) (post:List (K F)) (c:Fr F) (t out:Path)
    (rep:repairAt oldPenRule .preferEarlier (old++post) none (a::b::c::t)=some out):
    ∃tail,out=a::b::tail:=by
  rw [repairAt,fullSlot,slotPin p] at rep
  obtain ⟨v,hv,rfl⟩:=Option.map_eq_some_iff.mp rep
  rw [fullSlot] at hv
  let e:=rawEdge oldPenRule (old++post)
  let ds:=scanLocalFractals (old++post)
  have no:preferChoice .preferEarlier e ds (some a) b c=none:=by
    apply List.find?_eq_none.mpr;intro x m yes
    simp only [Option.all_some,Bool.and_eq_true] at yes
    exact noMove p post x m yes.1
  simp only [slot,beforeChoice,Option.isNone_some,Bool.false_eq_true,ite_false] at hv
  rw [no] at hv
  cases mi:midChoice e ds b c with
  | none=>rw [show midChoice (rawEdge oldPenRule (old++post)) (scanLocalFractals (old++post)) b c=none from mi] at hv
          obtain ⟨w,_,rfl⟩:=Option.map_eq_some_iff.mp hv;exact ⟨_,rfl⟩
  | some pair=>obtain ⟨i,j⟩:=pair;rw [show midChoice (rawEdge oldPenRule (old++post)) (scanLocalFractals (old++post)) b c=some (i,j) from mi] at hv
               cases hv;exact ⟨_,rfl⟩

def Front (a b:Fr F) (xs:Path):Prop:=∃c t,xs=a::b::c::t
def Prefix (a b:Fr F) (w:Path):Prop:=Front a b w.reverse
theorem prefixUp (a b x:Fr F) (w:Path) (pr:Prefix a b w):Prefix a b (x::w):=by
  obtain ⟨c,t,eq⟩:=pr;exact ⟨c,t++[x],by simp [eq]⟩
theorem embedSize {xs ys:Path} (e:Emb xs ys):xs.length≤ys.length:=by
  induction e with
  | nil=>simp
  | keep _ _ ih=>simpa only [List.length_cons,Nat.add_le_add_iff_right] using ih
  | skip _ ih=>simp only [List.length_cons];omega
theorem saturatedFront {old a b} (p:Pin old a b) (post:List (K F)) (n:Nat) (xs:Path)
    (yes:Front a b xs):
    Front a b (penPivots.saturatePivots .preferEarlier (rawEdge oldPenRule (old++post)) (scanLocalFractals (old++post)) n xs):=by
  induction n generalizing xs with
  | zero=>exact yes
  | succ n ih=>
    rw [penPivots.saturatePivots];split
    · exact yes
    · rename_i ys rep
      obtain ⟨c,t,rfl⟩:=yes
      obtain ⟨r,eq⟩:=fixedPair p post c t ys rep
      have len:=embedSize (repairEmbed _ _ _ _ _ _ rep);rw [eq] at len ⊢
      apply ih
      cases r with
      | nil=>simp at len
      | cons d tail=>exact ⟨d,tail,rfl⟩
end MixedEntry
end

section
open Chan.Defs Chan.Defs.Base Chan.Defs.Order ScanCore Chan.Proofs.KlineBasics
open Fold Guard Drop
namespace MixedEntry
def weak:V:=(.bottom,1)
theorem edgeSpan {bs:List (K F)} {a b:Fr F} (e:ValidPenPair oldPenRule bs a b):a.first+4≤b.first:=by
  have q:=e.2.2.1;change a.first+1+4≤b.first+1 at q;omega
theorem far {bs:List (K F)} (a:Fr F) (t:Path) (g:(a::t).IsChain (ValidPenPair oldPenRule bs)) (x:Fr F) (m:x∈t):a.first+4≤x.first:=by
  cases t with
  | nil=>contradiction
  | cons b rest=>obtain ⟨ed,ch⟩:=List.isChain_cons_cons.mp g
                 have z:=edgeSpan ed
                 rcases List.mem_cons.mp m with rfl|mem
                 · exact z
                 · have :=far b rest ch x mem;omega
termination_by t.length
theorem needLate {bs:List (K F)} {a b:Fr F} {xs:Path} (first:mark a=weak) (second:mark b=top)
    (front:Front a b xs) (g:xs.IsChain (ValidPenPair oldPenRule bs)) (yes:live (xs.map mark)):
    ∃x∈xs,mark x=top ∧ b.first+8≤x.first := by
  have weakHit {v:V} (h:hit weak v):v=top:=by
    rcases v with ⟨k,p⟩;change FractalKind.bottom≠k ∧ decide (1<p)=true at h
    cases k with
    | bottom=>simp at h
    | top=>change (FractalKind.top,p)=(FractalKind.top,(2:F));congr 1;apply Fin.ext;have lt:=of_decide_eq_true h.2
           change 1<p.val at lt;have:=p.isLt;change p.val=2;omega
  obtain ⟨c,t,rfl⟩:=front
  obtain ⟨n,hn,hitN⟩:=yes;rw [first] at hitN
  obtain ⟨x,xm,xe⟩:=List.mem_map.mp hn
  have topX:=xe.trans (weakHit hitN)
  have bc:=(List.isChain_cons_cons.mp g.tail).1
  have step:=edgeSpan bc
  rcases List.mem_cons.mp xm with rfl|rest
  · exact False.elim (bc.1 (congrArg Prod.fst (second.trans topX.symm)))
  · have size:=far c t g.tail.tail x rest
    exact ⟨x,by simp [rest],topX,by omega⟩

/-- 这份条件只检查进入时的已封前缀，不量化未来。 -/
structure Waiting (p:InitIncludePolicy) (h:List (Bar F)) (a b:Fr F):Prop where
  pin:Pin (stableBars p h) a b
  first:mark a=weak
  early:∀x∈scanLocalFractals (stableBars p h),mark x=top → x.first<b.first+8
  deep:5≤(base p h).length
  low:Lows (base p h)
  paths:TopTwo (Prefix a b) (base p h)

def Extra (p:InitIncludePolicy) (h u:List (Bar F)):Path:=
  (scanLocalFractals (norm p (h++u))).drop (scanLocalFractals (stableBars p h)).length

theorem cut (p:InitIncludePolicy) (h u:List (Bar F)) :
    ∃r, norm p (h++u)=stableBars p h++r ∧
      scanLocalFractals (norm p (h++u))=scanLocalFractals (stableBars p h)++Extra p h u ∧
      walkPre p (h++u) (scanLocalFractals (stableBars p h))=base p h := by
  obtain ⟨post,rev⟩:=klineNormalize_dropLast_prefix p h u
  have eq:norm p (h++u)=stableBars p h++post:=rev.symm
  obtain ⟨more,sc,_⟩:=suffixScan (stableBars p h) post
  refine ⟨post,eq,?_,?_⟩
  · simp only [Extra,eq,sc,List.drop_left]
  · change (scanLocalFractals (stableBars p h)).foldl (penPivots.stepPivots (rawEdge oldPenRule (norm p (h++u)))) []=_
    rw [eq];exact sameFold _ _ _

/-- 对满足 Waiting 的历史，旧笔取早时，原生段表为空当且仅当新增扫描中没有顶 2。 -/
theorem law (p:InitIncludePolicy) (h:List (Bar F)) (a b:Fr F) (ok:Waiting p h a b) (u:List (Bar F)):
    emptyAt p .preferEarlier (h++u) = !decide (top ∈ (Extra p h u).map mark) := by
  let bs:=norm p (h++u);let old:=stableBars p h
  obtain ⟨rest,eq,split,bind⟩:=cut p h u
  have z:=splitWalk (Prefix a b) (prefixUp a b) p (h++u) (scanLocalFractals old) (Extra p h u) split
    (bind ▸ ok.deep) (bind ▸ ok.low) (bind ▸ ok.paths)
  by_cases high:top∈(Extra p h u).map mark
  · simp only [high,decide_true,Bool.not_true];exact lockedRead _ _ _ (z.1 high)
  · simp only [high,decide_false,Bool.not_false]
    by_contra neg;have bad:=Bool.eq_false_iff.mpr neg
    have g:=(trueGate oldPenRule bs .preferEarlier).mp (by simpa only [emptyAt,rows] using bad)
    have route:=z.2 high
    have headFront:Front a b (Anchor.anchor (stack oldPenRule bs)):=by
      generalize stE:stack oldPenRule bs=s at *
      match s with
      | []|[_]=>contradiction
      | d::f::t=>exact route.1 d.first (by simp [members])
    have start:Front a b (penPivots oldPenRule bs .preferEarlier):=by
      change Front a b (penPivots.saturatePivots .preferEarlier (rawEdge oldPenRule bs)
        (scanLocalFractals bs) _ (Anchor.anchor (stack oldPenRule bs)))
      change bs=old++rest at eq;rw [eq] at headFront ⊢
      exact saturatedFront ok.pin _ _ _ headFront
    obtain ⟨x,mx,hx,age⟩:=needLate ok.first ok.pin.ceiling start
      (Chan.Proofs.PenBridge.penPivots_isChain_validPenPair oldPenRule bs .preferEarlier) g
    have mem:=Chan.Proofs.PenSublist.penPivots_subset_scanLocalFractals oldPenRule bs .preferEarlier mx
    change scanLocalFractals bs=_ at split;rw [split] at mem
    rcases List.mem_append.mp mem with before|after
    · exact (Nat.not_lt_of_ge age) (ok.early x before hx)
    · exact high (List.mem_map.mpr ⟨x,after,hx⟩)
end MixedEntry
end

end ChanLab.Base.TernaryResidual
