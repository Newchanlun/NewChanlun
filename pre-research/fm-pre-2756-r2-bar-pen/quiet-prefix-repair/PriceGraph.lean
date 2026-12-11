import NormalKey
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs
namespace QuietForm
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
theorem quietGraph {p h} (d:Mixed.DeepLow p h) (u:List B) (q:Mixed.out (Mixed.stateAt p h u)=true):
    nativeGraph p (h++u)=graph ((stableBars p h).map MergedBar.range++restore (field (postOf p h u))):=by
  rw [exactGraph,reconstruct d u q]
#print axioms quietGraph
end QuietForm
