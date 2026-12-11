import Counter
import Rigidity
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace Phase.Rail
def level (i:Nat):B:=if i<15 then (if i%2=0 then R2.TernObs.Market.E else C1) else (if i%2=0 then C1 else A)
def run (i n:Nat):List B:=(List.range' i n).map level
theorem consRun (i n:Nat):run i (n+1)=level i::run (i+1) n:=by simp [run,List.range'_succ]
theorem snocRun (i n:Nat):run i (n+1)=run i n++[level (i+n)]:=by simp [run,List.range'_concat]
theorem base: (stableBars pol Slack.seed).map MergedBar.range=run 0 38:=by decide +kernel
theorem nextLow (n:Nat) (ge:37≤n) (b:B) (adj:QuietForm.Adj (level (n-1)) b) (lo:b.hi≤1):b=level n:=by
  have hlo:(level (n-1)).hi≤1:=by unfold level;split_ifs <;> first | omega | decide
  have z:=QuietForm.target (QuietForm.twoLow _ b adj hlo lo)
  rw [z];unfold level;split_ifs <;> first | omega | decide
theorem appendLow (n:Nat) (ge:37≤n) (mid:List B) (cap:B)
    (adj:(level (n-1)::(mid++[cap])).IsChain QuietForm.Adj)
    (lo:∀b∈mid,b.hi≤1):
    run 0 n++mid=run 0 (n+mid.length) ∧ QuietForm.Adj (level (n+mid.length-1)) cap:=by
  induction mid generalizing n with
  | nil=>simpa using (show run 0 n=run 0 n ∧ QuietForm.Adj (level (n-1)) cap from ⟨rfl,(List.isChain_cons_cons.mp adj).1⟩)
  | cons b t ih=>
    have link:=List.isChain_cons_cons.mp adj
    have eq:=nextLow n ge b link.1 (lo b (by simp));subst b
    obtain ⟨a,c⟩:=ih (n+1) (by omega) (by rw [Nat.add_sub_cancel];exact link.2) (fun x hx=>lo _ (by simp [hx]))
    have add:n+(level n::t).length=n+1+t.length:=by simp only [List.length_cons];omega
    rw [add];refine ⟨?_,c⟩;rw [snocRun, Nat.zero_add,List.append_assoc] at a;exact a

/-- 任意六字母 quiet 原棒续串均落在同一条价格轨上，唯一非轨棒只能是最右一根。 -/
theorem shape (u:List B) (q:Mixed.out (Mixed.stateAt pol Slack.seed u)=true):
    ∃n cap,37≤n ∧ (norm pol (Slack.seed++u)).map MergedBar.range=run 0 n++[cap] ∧
      QuietForm.Adj (level (n-1)) cap:=by
  obtain ⟨post,h,low,_⟩:=QuietForm.quietForm seedDeep u q
  have g:(norm pol (Slack.seed++u)).IsChain (fun x y=>QuietForm.Adj x.range y.range):=
    Chan.Proofs.KlineBasics.klineNormalize_adjacent_strict pol _
  have z:= (List.isChain_map MergedBar.range).mpr g
  have price:=congrArg (List.map MergedBar.range) h
  simp only [List.map_append,base] at price
  rw [price] at z
  cases post using List.reverseRecOn with
  | nil=>refine ⟨37,A,by decide,?_,by unfold QuietForm.Adj;decide⟩;simp only [List.map_nil,List.append_nil] at price;exact price.trans (by decide)
  | append_singleton l c _=>
    simp only [List.map_append,List.map_cons,List.map_nil] at price z
    simp only [List.dropLast_concat] at low
    have zl:(level 37::(l.map MergedBar.range++[c.range])).IsChain QuietForm.Adj:=by
      rw [show run 0 38=run 0 37++[level 37] from snocRun 0 37,List.append_assoc] at z
      exact z.right_of_append
    obtain ⟨a,b⟩:=appendLow 38 (by decide) (l.map MergedBar.range) c.range zl
        (fun y hy=>by obtain ⟨x,xm,rfl⟩:=List.mem_map.mp hy;exact low x xm)
    exact ⟨_,_,by omega,by rw [price,←List.append_assoc,a],b⟩
def kind (i:Nat):FractalKind:=if i%2=0 then .top else .bottom
def nd (i:Nat):QuietForm.Node:=⟨i-1,kind i,level i⟩
def ns (i n:Nat):List QuietForm.Node:=(List.range' i n).map nd
theorem kindCases (i:Nat):
    classifyTriple (level i) (level (i+1)) (level (i+2))= (if (i+1)%2=0 then some .top else some .bottom):=by
  unfold level;split_ifs <;> first | omega | decide
def finalNode (i:Nat) (cap:B):List QuietForm.Node:=
  if (R2.Head.turn (level i) (level (i+1)) cap).isSome then [nd (i+1)] else []
theorem finalCase (i:Nat) (cap:B):
    QuietForm.nodes i [level i,level (i+1),cap]=finalNode i cap:=by
  have casesB:=Mixed.alphabet cap
  simp only [Mixed.alpha,List.mem_cons,List.not_mem_nil,or_false] at casesB
  rcases casesB with rfl|rfl|rfl|rfl|rfl|rfl <;>
    by_cases e:i<15 <;> by_cases o:i%2=0 <;> by_cases f:i+1<15 <;> by_cases a:(i+1)%2=0 <;>
    first | omega | (simp only [finalNode,nd,kind,level,e,o,f,a,ite_true,ite_false,Nat.add_sub_cancel];rfl)
theorem scan (i m:Nat) (cap:B):
  QuietForm.nodes i (run i (m+2)++[cap])= ns (i+1) m++finalNode (i+m) cap:=by
  induction m generalizing i with
  | zero=>simpa only [consRun,Nat.add_zero,List.cons_append,show ∀j,run j 0=[] from fun _=>rfl,
       List.nil_append,show ∀j,ns j 0=[] from fun _=>rfl] using finalCase i cap
  | succ m ih=>
    have tail:=ih (i+1)
    have e:i+1+m=i+(m+1):=by omega
    rw [e] at tail
    conv_lhs=>rw [show m+1+2=(m+2)+1 from rfl,consRun]
    rw [show ns (i+1) (m+1)=nd (i+1)::ns ((i+1)+1) m by simp [ns,List.range'_succ]]
    rw [List.cons_append,List.cons_append,←tail]
    rw [consRun,consRun]
    simp only [List.cons_append]
    conv_lhs=>rw [QuietForm.nodes]
    rw [kindCases];by_cases z:(i+1)%2=0 <;> simp [nd,kind,z]
theorem enumerate (n:Nat) (hn:37≤n) (cap:B):
    ∃N,35≤N ∧ N<n ∧ QuietForm.nodes 0 (run 0 n++[cap])=ns 1 N:=by
  obtain ⟨m,rfl⟩:∃m,n=m+2:=⟨n-2,by omega⟩
  rw [scan]
  unfold finalNode
  split
  · refine ⟨m+1,by omega,by omega,?_⟩
    simp [ns,List.range'_concat,Nat.add_comm]
  · exact ⟨m,by omega,by omega,by simp⟩
#print axioms shape
#print axioms scan
end Phase.Rail
