import HeadPin
import Chan.Proofs.PenSublist
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics
open R2.Future R2.TernObs T3Local
namespace Mixed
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
theorem weakHit {v:V} (h:hit weak v):v=top:=by
  rcases v with ⟨k,p⟩;change FractalKind.bottom≠k ∧ decide (1<p)=true at h
  cases k with
  | bottom=>simp at h
  | top=>change (FractalKind.top,p)=(FractalKind.top,(2:F));congr 1;apply Fin.ext;have lt:=of_decide_eq_true h.2
         change 1<p.val at lt;have:=p.isLt;change p.val=2;omega
theorem needLate {bs:List (K F)} {a b:Fr F} {xs:Path} (first:mark a=weak) (second:mark b=top)
    (front:Front a b xs) (g:xs.IsChain (ValidPenPair oldPenRule bs)) (yes:live (xs.map mark)):
    ∃x∈xs,mark x=top ∧ b.first+8≤x.first := by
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

/-- 对任何通过入口检查的历史，每个原生段读数等于“新增扫描是否见过顶 2”。 -/
theorem law (p:InitIncludePolicy) (h:List (Bar F)) (a b:Fr F) (ok:Waiting p h a b) (u:List (Bar F)):
    bit p .preferEarlier (h++u) = !decide (top ∈ (Extra p h u).map mark) := by
  let bs:=norm p (h++u);let old:=stableBars p h
  obtain ⟨rest,eq,split,bind⟩:=cut p h u
  have z:=splitWalk (Prefix a b) (prefixUp a b) p (h++u) (scanLocalFractals old) (Extra p h u) split
    (bind ▸ ok.deep) (bind ▸ ok.low) (bind ▸ ok.paths)
  by_cases high:top∈(Extra p h u).map mark
  · simp only [high,decide_true,Bool.not_true];exact lockedRead _ _ _ (z.1 high)
  · simp only [high,decide_false,Bool.not_false]
    by_contra neg;have bad:=Bool.eq_false_iff.mpr neg
    have g:=(trueGate oldPenRule bs .preferEarlier).mp (by simpa only [bit,segView,List.isEmpty_map] using bad)
    have route:=z.2 high
    have headFront:Front a b (R2.Wipe.anchor (stack oldPenRule bs)):=by
      generalize stE:stack oldPenRule bs=s at *
      match s with
      | []|[_]=>contradiction
      | d::f::t=>exact route.1 d.first (by simp [members])
    have start:Front a b (penPivots oldPenRule bs .preferEarlier):=by
      change Front a b (penPivots.saturatePivots .preferEarlier (rawEdge oldPenRule bs)
        (scanLocalFractals bs) _ (R2.Wipe.anchor (stack oldPenRule bs)))
      change bs=old++rest at eq;rw [eq] at headFront ⊢
      exact saturatedFront ok.pin _ _ _ headFront
    obtain ⟨x,mx,hx,age⟩:=needLate ok.first ok.pin.ceiling start
      (Chan.Proofs.PenBridge.penPivots_isChain_validPenPair oldPenRule bs .preferEarlier) g
    have mem:=Chan.Proofs.PenSublist.penPivots_subset_scanLocalFractals oldPenRule bs .preferEarlier mx
    change scanLocalFractals bs=_ at split;rw [split] at mem
    rcases List.mem_append.mp mem with before|after
    · exact (Nat.not_lt_of_ge age) (ok.early x before hx)
    · exact high (List.mem_map.mpr ⟨x,after,hx⟩)
#print axioms law
end Mixed
