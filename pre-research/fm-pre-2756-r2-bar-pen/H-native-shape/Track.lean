import FoldPeer
import RailPeer
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.Head.Checked
namespace HBridge
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open Phase
abbrev N (u : List B) := (RailPeer.cs u).length
abbrev Q := RailPeer.ok
abbrev edge := RailPeer.E
abbrev X := Fr F
def pre := (stableBars pol Slack.seed).take 22
def fixedCs := scanLocalFractals pre
def fallback : X := fixedCs[0]'(by decide +kernel)
def point (u : List B) (i : Nat) : X := ((RailPeer.cs u)[i-1]?).getD fallback
def fp (i:Nat):X := (fixedCs[i-1]?).getD fallback
theorem fixedLength : fixedCs.length=20 := by decide +kernel
/-- 前 22 根封棒与其中 20 个窗口是原始历史的共同前缀，连同来源位置一起相同。 -/
theorem commonPrefix (u:List B) :
    ∃ ext more, RailPeer.books u=pre++ext ∧ RailPeer.cs u=fixedCs++more := by
  obtain ⟨post,s,_,_⟩:=Mixed.cut pol Slack.seed u
  let ext:=(stableBars pol Slack.seed).drop 22++post
  have book:RailPeer.books u=pre++ext:=by unfold RailPeer.books;rw [s];simp [pre,ext,←List.append_assoc]
  obtain ⟨more,cs,_⟩:=suffixScan pre ext
  exact ⟨ext,more,book,(congrArg scanLocalFractals book).trans cs⟩
theorem initialPoint (u:List B) {i:Nat} (hi:0 < i ∧ i ≤ 20) : point u i=fp i := by
  obtain ⟨_,_,_,c⟩:=commonPrefix u
  simp only [fp,point,c,List.getElem?_append_left (show i-1<fixedCs.length by rw [fixedLength];omega)]
abbrev valid (u : List B) (i : Nat) := 0 < i ∧ i≤N u
theorem get {u i} (v:valid u i) : point u i=(RailPeer.cs u)[i-1]'(by change i-1 < N u;obtain ⟨_,_⟩:=v;omega) := by
  simp [point,List.getElem?_eq_getElem (show i-1<N u by obtain ⟨_,_⟩:=v;omega)]
theorem labels {u} (q:Q u) {i} (v:valid u i) :
    (point u i).center=i ∧ (point u i).kind=Rail.kind i ∧ (point u i).extreme.val=Index.val i := by
  have t:i-1+1=i:=by obtain ⟨_,_⟩:=v;omega
  rw [get v];simpa only [t] using RailPeer.label q (i-1) _
theorem edges {u} (q:Q u) {i j} (v:valid u i) (w:valid u j) :
    edge u (point u i) (point u j)=decide (Index.edge i j) := by
  unfold edge;rw [get v,get w,RailPeer.ed q]
  rcases v with ⟨_,_⟩;rcases w with ⟨_,_⟩
  rw [show i-1+1=i by omega,show j-1+1=j by omega]
theorem prefs {u} (q:Q u) {i j} (v:valid u i) (w:valid u j) :
    penPivots.preferPivot .preferLater (point u i) (point u j)=decide (Index.prefer i j) := by
  rw [get v,get w,RailPeer.preference q]
  rcases v with ⟨_,_⟩;rcases w with ⟨_,_⟩
  rw [show i-1+1=i by omega,show j-1+1=j by omega]
theorem equals {u} (q:Q u) {i j} (v:valid u i) (w:valid u j) :
    penPivots.equalExtreme (point u i) (point u j)=decide (Index.eqv i j) := by
  obtain ⟨_,a,b⟩:=labels q v;obtain ⟨_,c,d⟩:=labels q w
  apply Bool.eq_iff_iff.mpr
  simp only [penPivots.equalExtreme,Bool.and_eq_true,decide_eq_true_eq,a,c,←Fin.val_inj,b,d]
  unfold Rail.kind Index.eqv;split_ifs <;> simp_all
theorem member {u i} (v:valid u i) : point u i ∈ RailPeer.cs u := by rw [get v];exact List.getElem_mem _
theorem liftMem {u x} (m:x∈RailPeer.cs u) : ∃ i, valid u i ∧ x=point u i := by
  obtain ⟨a,ha,rfl⟩:=List.getElem_of_mem m
  have v:valid u (a+1):=⟨by omega,ha⟩
  exact ⟨_,v,by rw [get v];rfl⟩
def span {α:Type} (f:Nat→α) (s n:Nat):List α := (List.range' s n).map f
theorem spAdd {α} (f:Nat→α) (s n m:Nat) : span f s (n+m)=span f s n++span f (s+n) m := by
  simp only [span,← List.map_append];congr 1;simpa only [Nat.one_mul] using (@List.range'_append s n m 1).symm
theorem spCons {α} (f:Nat→α) (s n:Nat) : span f s (n+1)=f s::span f (s+1) n := by simp [span,List.range'_succ]
theorem spAll (u:List B) : span (point u) 1 (N u)=RailPeer.cs u := by
  apply List.ext_getElem
  · simp [span]
  · intro i h h';simp [span,point,List.getElem?_eq_getElem h']
theorem spMem {α} {f:Nat→α} {s n x} (hx:x∈span f s n) : ∃i,s ≤ i ∧ i < s+n ∧ x=f i := by
  obtain ⟨i,im,rfl⟩:=List.mem_map.mp hx
  obtain ⟨j,jl,rfl⟩:=List.mem_range'.mp im
  exact ⟨_,by omega,by simpa only [Nat.one_mul,Nat.add_lt_add_iff_left] using jl,rfl⟩
end HBridge
