import Quiet
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics R2.Future R2.TernObs R2.TernObs.Market
namespace QuietForm
abbrev B:=Bar F
abbrev BarList:=List (K F)
def Adj (a b:B):Prop:=a.strictUp b ∨ a.strictDown b
def Zig (a b:B):Prop:=(a=A ∧ b=C1) ∨ (a=C1 ∧ b=A)
theorem twoLow (a b:B) (r:Adj a b) (x:a.hi≤1) (y:b.hi≤1):Zig a b:=by
  unfold Adj at r;unfold Zig
  rcases a with ⟨al,ah,ao⟩;rcases b with ⟨bl,bh,bo⟩
  revert al ah bl bh;decide +kernel
theorem highTurn (a b c:B) (r:Adj a b) (s:Adj b c) (z:b.hi=2):classifyTriple a b c=some .top:=by
  have notAbove (d:B):¬b.strictUp d:=by intro u;have l:=u.2;rw [z] at l;change 2<d.hi.val at l;have:=d.hi.isLt;omega
  have ab:=r.resolve_right (notAbove a)
  have bc:=s.resolve_left (notAbove c)
  rw [classifyTriple,ite_eq_left ab,ite_eq_right (notAbove c),ite_eq_left bc]
theorem scanTail (i:Nat) (a:K F) (t:BarList):scanFractalsFrom (i+1) t ⊆ scanFractalsFrom i (a::t):=by
  match t with
  | []|[_]=>simp [scanFractalsFrom]
  | b::c::r=>rw [scanHead];exact List.subset_append_right ..
theorem scanTriple (i:Nat) (pre:BarList) (a b c:K F) (r:BarList) (ct:classifyTriple a.range b.range c.range=some .top) (hi:b.range.hi=2):
    ∃x∈scanFractalsFrom i (pre++a::b::c::r),x.center=i+pre.length+1 ∧ mark x=top:=by
  induction pre generalizing i with
  | nil=>
    let x:Fr F:=⟨i,a,b,c,.top,ct⟩
    refine ⟨x,?_,rfl,Prod.ext rfl hi⟩
    rw [List.nil_append,scanFractalsFrom];split
    · exact List.mem_cons_self
    · rename_i h;rw [ct] at h;contradiction
    · contradiction
  | cons p t ih=>
    obtain ⟨x,m,l,v⟩:=ih (i+1)
    exact ⟨x,scanTail i p _ m,by simp only [List.length_cons];omega,v⟩
theorem noInteriorHigh (old mid:BarList) (cap:K F) (extra:List (Fr F)) (has:old≠[])
    (ch:(old++(mid++[cap])).IsChain (fun a b=>Adj a.range b.range))
    (sc:scanLocalFractals (old++(mid++[cap]))=scanLocalFractals old++extra)
    (quiet:top∉extra.map mark) (b:K F) (mb:b∈mid): b.range.hi≤1:=by
  by_contra bad;have hi:b.range.hi=2:=by apply Fin.ext;change ¬b.range.hi.val≤1 at bad;have:=b.range.hi.isLt;change b.range.hi.val=2;omega
  obtain ⟨l,r,eq⟩:=List.mem_iff_append.mp mb;subst mid
  have left:old++l≠[]:=by simp [has]
  have el:=List.dropLast_append_getLast left
  cases er:r++[cap] with
  | nil=>simp at er
  | cons c rest=>
    let pre:=(old++l).dropLast
    let a:=(old++l).getLast left
    have shape:old++((l++b::r)++[cap])=pre++a::b::c::rest:=by
      calc
        _=(old++l)++b::(r++[cap]) := by simp
        _=pre++a::b::c::rest := by conv_lhs=>rw [←el,er];simp only [List.append_assoc,List.cons_append,List.nil_append];rfl
    rw [shape] at ch sc
    have pos:=List.isChain_cons_cons.mp ch.right_of_append
    obtain ⟨v,m,ct,mk⟩:=scanTriple 0 pre a b c rest (highTurn _ _ _ pos.1 (List.isChain_cons_cons.mp pos.2).1 hi) hi
    change v∈scanLocalFractals _ at m
    rcases List.mem_append.mp (sc ▸ m) with om|em
    · have len:=congrArg List.length el
      change (pre++[a]).length=(old++l).length at len
      simp only [List.length_append,List.length_cons,List.length_nil] at len
      have ub:=centerBound 0 old v om;simp at ub ct;omega
    · exact quiet (List.mem_map.mpr ⟨v,em,mk⟩)

theorem zig (w:BarList) (adj:w.IsChain (fun a b=>Adj a.range b.range)) (low:∀a∈w,a.range.hi≤1):
   (w.map MergedBar.range).IsChain Zig:=by
  match w with
  | []|[_]=>simp
  | a::b::t=>
    obtain ⟨r,rest⟩:=List.isChain_cons_cons.mp adj
    exact List.isChain_cons_cons.mpr ⟨twoLow _ _ r (low a (by simp)) (low b (by simp)),zig _ rest (fun v mv=>low v (by simp [mv]))⟩

/-- 不限制入口的成员、破平、或换首情况。保留实际合并棒，而非虚构的原始后缀。 -/
theorem quietForm {p h} (d:Mixed.DeepLow p h) (u:List B) (q:Mixed.out (Mixed.stateAt p h u)=true):
    ∃post:BarList,norm p (h++u)=stableBars p h++post ∧
      (∀b∈post.dropLast,b.range.hi≤1) ∧ (post.dropLast.map MergedBar.range).IsChain Zig:=by
  obtain ⟨post,eq,sc,_⟩:=Mixed.cut p h u
  have no:top∉(Mixed.Extra p h u).map mark:=by rw [Mixed.deepSignal p h d] at q;simpa only [Bool.not_eq_true',decide_eq_false_iff_not] using q
  have non:stableBars p h≠[]:=by
    intro z;have bad:=d.depth
    change 5≤(stack oldPenRule (stableBars p h)).length at bad;rw [z] at bad;contradiction
  have adj:(norm p (h++u)).IsChain (fun a b=>Adj a.range b.range):=klineNormalize_adjacent_strict p _
  rw [eq] at sc adj
  have low:∀b∈post.dropLast,b.range.hi≤1:=by
    cases post using List.reverseRecOn with
    | nil=>simp
    | append_singleton t c _=>simpa only [List.dropLast_concat] using noInteriorHigh (stableBars p h) t c _ non adj sc no
  exact ⟨post,eq,low,zig _ adj.right_of_append.dropLast low⟩
#print axioms quietForm
end QuietForm
