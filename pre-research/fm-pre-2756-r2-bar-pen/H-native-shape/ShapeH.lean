import ReplayH
import PulsePeer
import Native
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.Head.Checked
namespace HBridge
open Phase
set_option linter.unusedSimpArgs false
/-- 成功一次恰消耗一格燃料；none 在任何燃料下保留当前链。 -/
theorem spend {u xs ys} (s:repair u none xs=some ys) (f:Nat) :
    sat u (f+1) xs=sat u f ys := by
  unfold sat;rw [penPivots.saturatePivots];change penPivots.penRepair _ _ _ _ _=_ at s;rw [s]
theorem stopped {u xs} (s:repair u none xs=none) (f:Nat) : sat u f xs=xs := by
  cases f with
  | zero=>rfl
  | succ n=>unfold sat;rw [penPivots.saturatePivots];change penPivots.penRepair _ _ _ _ _=_ at s;rw [s]
theorem coldEnds {u} (q:Q u) {k} (hk:7≤k) (lo:5*k≤N u) :
    ∃b t,(wave u k k).map mark=Mixed.weak::b::t ∧ top∉t := by
  let t:=span (fslot u) 3 (k-2)
  have e:wave u k k=point u 5::point u 10::t:=by
    unfold wave;rw [Nat.sub_self,show k=(k-2)+1+1 by omega]
    simp only [spCons,List.cons_append];change point u 5::point u 10::(t++[])=_;rw [List.append_nil]
  have v:valid u 5:=⟨by decide,by omega⟩
  obtain ⟨_,kind,value⟩:=labels q v
  have weak:mark (point u 5)=Mixed.weak:=Prod.ext kind (Fin.ext value)
  refine ⟨mark (point u 10),t.map mark,by rw [e,List.map_cons,weak,List.map_cons],?_⟩
  intro hit
  obtain ⟨x,xm,high⟩:=List.mem_map.mp hit
  obtain ⟨j,jl,jr,rfl⟩:=spMem xm
  have vj:valid u (5*j):=⟨by omega,by omega⟩
  have v2:=congrArg (fun a:V=>a.2.val) high
  change (point u (5*j)).extreme.val=2 at v2
  rw [(labels q vj).2.2] at v2
  unfold Index.val at v2;split_ifs at v2 <;> omega
theorem hotEnds {u} (q:Q u) {k} (hk:7≤k) :
    Both ((point u 2::point u 7::span (ss u) 2 (k-1)).map mark) := by
  have d:35≤N u:=(Rail.complete _ q).1
  obtain ⟨_,kt,vt⟩:=labels q (i:=12) ⟨by decide,by omega⟩
  obtain ⟨_,kb,vb⟩:=labels q (i:=17) ⟨by decide,by omega⟩
  have a:mark (point u 12)=top:=Prod.ext kt (Fin.ext vt)
  have b:mark (point u 17)=bottom:=Prod.ext kb (Fin.ext vb)
  rw [show k-1=(k-3)+1+1 by omega,spCons,spCons]
  change bottom∈mark (point u 12)::mark (point u 17)::_ ∧ top∈mark (point u 12)::mark (point u 17)::_
  simp [a,b]
theorem hotWave {u} (q:Q u) {k} (hk:7≤k) (room:5*k+2≤N u) (h:Nat)
    (pos:1≤h) (lt:h<k) (f:Nat) (enough:h≤f) : Both ((sat u f (wave u h k)).map mark) := by
  induction h,pos using Nat.le_induction generalizing f with
  | base=>
    obtain ⟨g,rfl⟩:∃g,f=g+1:=⟨f-1,by omega⟩
    rw [spend (waveHead q hk)];exact embBoth (satEmbed ..) (hotEnds q hk)
  | succ h ihp ih=>
    obtain ⟨g,rfl⟩:∃g,f=g+1:=⟨f-1,by omega⟩
    rw [spend (waveMiddle q (h:=h+1) (by omega) lt room)]
    exact ih (by omega) _ (by omega)
/-- H 的一般修补预算。停止支只需四次；触发支用四次前缀修补、k−1 次右移、
    一次换首。余下任意燃料均满足保留端点的原始 Ends。 -/
theorem endsOfFuel {u} (q:Q u) (f:Nat)
    (enough:(if N u%5<2 then 4 else 4+(N u/5-1)+1)≤f) :
    Consumer.Ends (N u) ((sat u f (R2.Wipe.anchor (stack oldPenRule (RailPeer.books u)))).map mark) := by
  let k:=N u/5
  have depth:35≤N u:=(Rail.complete _ q).1
  have kb:=FoldPeer.budget (N u) depth
  have k7:7≤k:=kb.1
  have lo:5*k≤N u:=by dsimp [k];omega
  have hi:N u<5*k+5:=by dsimp [k];omega
  by_cases quiet:N u%5<2
  · rw [ite_eq_left quiet] at enough
    obtain ⟨g,rfl⟩:∃g,f=g+4:=⟨f-4,by omega⟩
    rw [afterFour q,Consumer.Ends,ite_eq_left quiet]
    have no:¬5*k+2≤N u:=by dsimp [k];omega
    have s:=waveLast q k7 lo hi
    rw [ite_eq_right no] at s
    rw [stopped s];exact coldEnds q k7 lo
  · rw [ite_eq_right quiet] at enough
    change 4+(k-1)+1≤f at enough
    obtain ⟨g,rfl⟩:∃g,f=(g+1)+4:=⟨f-5,by omega⟩
    rw [afterFour q,Consumer.Ends,ite_eq_right quiet]
    have room:5*k+2≤N u:=by dsimp [k];omega
    have s:=waveLast q k7 lo hi
    rw [ite_eq_left room] at s
    rw [spend s];exact hotWave q k7 room (k-1) (by omega) (by omega) _ (by omega)
theorem shapeLaw : Consumer.ShapeLaw := by
  intro u q
  have depth:35≤N u:=(Rail.complete _ q).1
  have b:=FoldPeer.budget (N u) depth
  apply endsOfFuel q (2*(N u)^2+1)
  split <;> omega
theorem quotient (u v:List B) :
    (∀z:List B,Consumer.native (u++z)=Consumer.native (v++z)) ↔ u.foldl step start=v.foldl step start :=
  Consumer.quotient shapeLaw u v
theorem readout (u:List B) : Consumer.native u=output (u.foldl step start) := Consumer.readout shapeLaw u
theorem broke {u:List B} (hit:top∈(Mixed.Extra pol Slack.seed u).map mark) (z:List B) :
    Consumer.native (u++z)=false := PulsePeer.broke hit z
theorem minimal {S:Type*} (state:List B→S) (read:S→List B→Bool)
    (correct:∀u z,read (state u) z=Consumer.native (u++z)) :
    Function.Injective (fun i=>state (Peer.hist i)) := by
  apply Peer.lower state read
  have e:Peer.h=Slack.seed:=by decide +kernel
  simpa only [Peer.raw,e,Consumer.native,Evidence.native,pol] using correct
#print axioms endsOfFuel
#print axioms shapeLaw
#print axioms quotient
#print axioms readout
#print axioms broke
#print axioms minimal
end HBridge
