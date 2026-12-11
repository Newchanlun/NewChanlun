module

public import ChanLab.Proved.Base.MixedEntry.Quiet

/-! 固定已封前史后，用安静后部的根数、首区间与待定末区间重建有序候选及完整合法边。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual.QuietPrefix.Graph
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Proofs.KlineBasics
open ScanCore Fold Guard Drop

open Guard.Market
abbrev B:=Bar F
abbrev BarList:=List (K F)
def Adj (a b:B):Prop:=a.strictUp b ∨ a.strictDown b
def Zig (a b:B):Prop:=(a=A ∧ b=C1) ∨ (a=C1 ∧ b=A)
theorem scanTriple (i:Nat) (pre:BarList) (a b c:K F) (r:BarList) (ct:classifyTriple a.range b.range c.range=some .top) (hi:b.range.hi=2):
    ∃x∈scanFractalsFrom i (pre++a::b::c::r),x.center=i+pre.length+1 ∧ mark x=top:=by
  have scanTail (i:Nat) (a:K F) (t:BarList):scanFractalsFrom (i+1) t ⊆ scanFractalsFrom i (a::t):=by
    match t with
    | []|[_]=>simp [scanFractalsFrom]
    | b::c::r=>rw [scanHead];exact List.subset_append_right ..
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
  have highTurn (a b c:B) (r:Adj a b) (s:Adj b c) (z:b.hi=2):classifyTriple a b c=some .top:=by
    have notAbove (d:B):¬b.strictUp d:=by intro u;have l:=u.2;rw [z] at l;change 2<d.hi.val at l;have:=d.hi.isLt;omega
    have ab:=r.resolve_right (notAbove a)
    have bc:=s.resolve_left (notAbove c)
    rw [classifyTriple,ite_eq_left ab,ite_eq_right (notAbove c),ite_eq_left bc]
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
  have twoLow (a b:B) (r:Adj a b) (x:a.hi≤1) (y:b.hi≤1):Zig a b:=by
    unfold Adj at r;unfold Zig
    rcases a with ⟨al,ah,ao⟩;rcases b with ⟨bl,bh,bo⟩
    revert al ah bl bh;decide +kernel
  match w with
  | []|[_]=>simp
  | a::b::t=>
    obtain ⟨r,rest⟩:=List.isChain_cons_cons.mp adj
    exact List.isChain_cons_cons.mpr ⟨twoLow _ _ r (low a (by simp)) (low b (by simp)),zig _ rest (fun v mv=>low v (by simp [mv]))⟩

/-- 不限制入口的成员、破平、或换首情况。保留实际合并棒，而非虚构的原始后缀。 -/
theorem quietForm {p h} (d:MixedEntry.DeepLow p h) (u:List B) (q:MixedEntry.out (MixedEntry.stateAt p h u)=true):
    ∃post:BarList,norm p (h++u)=stableBars p h++post ∧
      (∀b∈post.dropLast,b.range.hi≤1) ∧ (post.dropLast.map MergedBar.range).IsChain Zig:=by
  obtain ⟨post,eq,sc,_⟩:=MixedEntry.cut p h u
  have no:top∉(MixedEntry.Extra p h u).map mark:=by rw [MixedEntry.deepSignal p h d] at q;simpa only [Bool.not_eq_true',decide_eq_false_iff_not] using q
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

def flip (a:B):B:=if a=A then C1 else A
def weave (n:Nat) (a:B):List B:=match n with
 | 0=>[]
 | n+1=>a::weave n (flip a)
theorem decodeZ (l:List B) (ch:l.IsChain Zig):
    weave l.length (l.head?.getD A)=l:=by
  have target {a b:B} (z:Zig a b):b=flip a:=by
    rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  match l with
  | []|[_]=>rfl
  | a::b::t=>
    have ⟨edge,tail⟩:=List.isChain_cons_cons.mp ch
    change a::weave (b::t).length (flip a)=a::b::t
    rw [←target edge];exact congrArg (a::·) (decodeZ (b::t) tail)
structure Key where
 count:Nat
 initial:Option B
 last:Option B
 deriving DecidableEq
def field (post:BarList):Key:=
 ⟨post.dropLast.length,post.dropLast.head?.map MergedBar.range,post.getLast?.map MergedBar.range⟩
def restore (v:Key):List B:=weave v.count (v.initial.getD A)++v.last.toList
theorem decode (post:BarList) (ch:(post.dropLast.map MergedBar.range).IsChain Zig): restore (field post)=post.map MergedBar.range:=by
  have mid:=decodeZ _ ch
  rw [List.length_map,List.head?_map] at mid
  simp only [restore,field]
  rw [mid]
  cases post using List.reverseRecOn with
  | nil=>rfl
  | append_singleton t a _=>simp
def postOf (p:InitIncludePolicy) (h u:List B):BarList:=(norm p (h++u)).drop (stableBars p h).length
theorem reconstruct {p h} (d:MixedEntry.DeepLow p h) (u:List B) (q:MixedEntry.out (MixedEntry.stateAt p h u)=true):
    (norm p (h++u)).map MergedBar.range=(stableBars p h).map MergedBar.range++restore (field (postOf p h u)):=by
  obtain ⟨post,e,_,z⟩:=quietForm d u q
  have cut:postOf p h u=post:=by simp only [postOf,e,List.drop_left]
  rw [cut,decode post z,e,List.map_append]

structure Node where
  first:Nat
  kind:FractalKind
  mid:B
  deriving DecidableEq
def node (x:Fr F):Node:=⟨x.first,x.kind,x.middle.range⟩
def Node.value (x:Node):F:=match x.kind with | .top=>x.mid.hi | .bottom=>x.mid.lo
def nodes (i:Nat):List B→List Node
 | a::b::c::t=>
   let rest:=nodes (i+1) (b::c::t)
   match classifyTriple a b c with
   | some .top=>⟨i,.top,b⟩::rest
   | some .bottom=>⟨i,.bottom,b⟩::rest
   | _=>rest
 | _=>[]
theorem graphNodes (i:Nat) (bs:BarList):
    (scanFractalsFrom i bs).map node=nodes i (bs.map MergedBar.range):=by
  match bs with
  | []|[_]|[_,_]=>rfl
  | a::b::c::r=>
    have sub:=graphNodes (i+1) (b::c::r)
    change _=nodes i (a.range::b.range::c.range::r.map MergedBar.range)
    rw [nodes,scanFractalsFrom]
    split <;> rename_i h <;> simp_all [node]
termination_by bs.length
def edgeAt (raw:List B) (a b:Node):Bool:=
  let i:=a.first+1;let j:=b.first+1
  decide (a.kind≠b.kind ∧ i+4≤j ∧ (if a.kind=.bottom then a.mid.strictUp b.mid else b.mid.strictUp a.mid)) &&
    ((raw.drop i).take (j-i+1)).all (fun x=>min a.value b.value≤x.lo && x.hi≤max a.value b.value)
theorem graphEdge (p:InitIncludePolicy) (h:List B) {a b:Fr F}
    (a0:a∈scanLocalFractals (norm p h)) (b0:b∈scanLocalFractals (norm p h)):
    rawEdge oldPenRule (norm p h) a b=edgeAt ((norm p h).map MergedBar.range) (node a) (node b):=by
  apply Bool.eq_iff_iff.mpr
  simp only [rawEdge,decide_eq_true_eq,edgeAt,Bool.and_eq_true,←List.map_drop,←List.map_take,List.all_map,Function.comp_def]
  simp only [node,ValidPenPair,oldPenRule,Bool.false_eq_true,false_implies,true_and,Nat.add_zero]
  change (_ ∧ _ ∧ a.center+4≤b.center ∧ _ ∧ _ ∧ _) ↔ (_ ∧ a.center+4≤b.center ∧ _) ∧ _
  constructor
  · rintro ⟨k,_,gap,_,g,r⟩;exact ⟨⟨k,gap,g⟩,r⟩
  · rintro ⟨⟨k,gap,g⟩,r⟩
    have apart:a.first+3≤b.first:=by unfold LocalFractal.center at gap;omega
    exact ⟨k,apart,gap,rawTime p h a b a0 b0 (by omega),g,r⟩
def nativeGraph (p:InitIncludePolicy) (w:List B):List (Node×List Bool):=
  let bs:=norm p w;let ds:=scanLocalFractals bs
  ds.map (fun a=>(node a,ds.map (fun b=>rawEdge oldPenRule bs a b)))
def graph (rs:List B):List (Node×List Bool):=
  let ns:=nodes 0 rs
  ns.map (fun a=>(a,ns.map (fun b=>edgeAt rs a b)))
theorem exactGraph (p:InitIncludePolicy) (w:List B):nativeGraph p w=graph ((norm p w).map MergedBar.range):=by
  unfold nativeGraph graph
  rw [←graphNodes 0 (norm p w)]
  change (scanLocalFractals _).map _ = (((scanLocalFractals _).map node).map _)
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left;intro x hx
  congr 1;apply List.map_congr_left;intro y hy;exact graphEdge p w hx hy
theorem quietGraph {p h} (d:MixedEntry.DeepLow p h) (u:List B) (q:MixedEntry.out (MixedEntry.stateAt p h u)=true):
    nativeGraph p (h++u)=graph ((stableBars p h).map MergedBar.range++restore (field (postOf p h u))):=by
  rw [exactGraph,reconstruct d u q]

/-- 只对实算的深低带入口和未突破后缀签发后部键。 -/
def key? (p : InitIncludePolicy) (h u : List B) : Option Key :=
  if 5 ≤ (base p h).length ∧ MixedEntry.lowFrames (base p h) = true ∧
      MixedEntry.out (MixedEntry.stateAt p h u) = true then some (field (postOf p h u)) else none

theorem key_sound {p h u k} (ok : key? p h u = some k) :
    nativeGraph p (h ++ u) = graph ((stableBars p h).map MergedBar.range ++ restore k) := by
  unfold key? at ok
  split at ok
  · rename_i tests; cases ok
    apply quietGraph ⟨tests.1, ?_⟩ u tests.2.2
    have low := tests.2.1
    generalize base p h = st at *
    cases st with
    | nil => contradiction
    | cons a t => cases t with
      | nil => contradiction
      | cons b tail => exact of_decide_eq_true low
  · contradiction

end ChanLab.Base.TernaryResidual.QuietPrefix.Graph
