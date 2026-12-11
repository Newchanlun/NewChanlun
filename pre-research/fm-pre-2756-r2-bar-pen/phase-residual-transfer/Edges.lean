import Rail
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace Phase.Rail
theorem priceLo (i:Nat):(level i).lo.val=Index.val i:=by unfold level Index.val;split_ifs <;> decide
theorem priceHi (i:Nat):(level i).hi.val=Index.val i:=by unfold level Index.val;split_ifs <;> decide
theorem priceN (i:Nat):((nd i).value).val=Index.val i:=by
  simp only [nd,QuietForm.Node.value];unfold kind;split <;> first | apply priceHi | apply priceLo
theorem rising (i j:Nat): (level i).strictUp (level j) ↔ Index.val i<Index.val j:=by
  change ((level i).lo.val<(level j).lo.val ∧ (level i).hi.val<(level j).hi.val) ↔ _
  simp only [priceLo,priceHi,and_self]
theorem localEdge (i j:Nat):
    (kind i≠kind j ∧ i+4≤j ∧ (if kind i=.bottom then (level i).strictUp (level j) else (level j).strictUp (level i))) ↔ Index.edge i j:=by
  simp only [rising];unfold kind Index.val Index.edge
  split_ifs <;> simp_all <;> omega
theorem hull {i j k:Nat} (e:Index.edge i j) (l:i≤k) (r:k≤j):
    min (Index.val i) (Index.val j)≤Index.val k ∧ Index.val k≤max (Index.val i) (Index.val j):=by
  unfold Index.edge at e;unfold Index.val;split_ifs <;> omega
theorem inside (n i j:Nat) (c:B) (ij:i≤j) (jn:j<n) (v:B)
    (hv:v∈((run 0 n++[c]).drop i).take (j-i+1)):∃k,i≤k ∧ k≤j ∧ v=level k:=by
  obtain ⟨k,hk,rfl⟩:=List.getElem_of_mem hv
  have klt:k<j-i+1:=by simp only [List.length_take] at hk;omega
  have rn:(run 0 n).length=n:=by simp [run]
  refine ⟨i+k,by omega,by omega,?_⟩
  rw [List.getElem_take,List.getElem_drop,List.getElem_append_left (by omega)]
  simp [run]
theorem edgeExact (n i j:Nat) (c:B) (posI : 0 < i) (posJ : 0 < j) (jn : j < n):
    QuietForm.edgeAt (run 0 n++[c]) (nd i) (nd j) = decide (Index.edge i j):=by
  apply Bool.eq_iff_iff.mpr
  simp only [QuietForm.edgeAt,show (nd i).first+1=i from by change i-1+1=i;omega,
     show (nd j).first+1=j from by change j-1+1=j;omega,Bool.and_eq_true,decide_eq_true_eq]
  change ((_ ∧ _ ∧ (if kind i=.bottom then _ else _)) ∧ _) ↔ _
  constructor
  · exact fun h=>(localEdge i j).mp h.1
  · intro e;refine ⟨(localEdge i j).mpr e,List.all_eq_true.mpr ?_⟩
    intro v hv
    have gap:=e.1
    obtain ⟨k,lo,hi,rfl⟩:=inside n i j c (by omega) jn v hv
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    change (min (nd i).value (nd j).value).val≤(level k).lo.val ∧ (level k).hi.val≤(max (nd i).value (nd j).value).val
    simpa only [Fin.val_min,Fin.val_max,priceN,priceLo,priceHi] using (show
       min (Index.val i) (Index.val j)≤Index.val k ∧ Index.val k≤max (Index.val i) (Index.val j) from hull e lo hi)
def matrix (N:Nat):List (QuietForm.Node×List Bool):=
  let is:=List.range' 1 N
  is.map (fun i=>(nd i,is.map (fun j=>decide (Index.edge i j))))
theorem complete (u:List B) (q:Mixed.out (Mixed.stateAt pol Slack.seed u)=true):
    let N:=(scanLocalFractals (norm pol (Slack.seed++u))).length
    35≤N ∧ QuietForm.nativeGraph pol (Slack.seed++u)=matrix N:=by
  obtain ⟨n,c,le,ranges,_⟩:=shape u q
  obtain ⟨N,deep,last,list⟩:=enumerate n le c
  have sizes:=QuietForm.graphNodes 0 (norm pol (Slack.seed++u))
  rw [ranges,list] at sizes
  have sz:(scanLocalFractals (norm pol (Slack.seed++u))).length=N:=by simpa [ns,scanLocalFractals] using congrArg List.length sizes
  dsimp only;rw [sz];refine ⟨deep,?_⟩
  rw [QuietForm.exactGraph,ranges];unfold QuietForm.graph;rw [list]
  simp only [ns,matrix,List.map_map,Function.comp_def]
  apply List.map_congr_left;intro i hi
  congr 1;apply List.map_congr_left;intro j hj
  simp only [List.mem_range',Nat.one_mul] at hi hj
  obtain ⟨a,_,eq⟩:=hi;obtain ⟨b,_,ee⟩:=hj
  exact edgeExact n i j c (by omega) (by omega) (by omega)
#print axioms complete
end Phase.Rail
