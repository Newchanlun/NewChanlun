import BoundTile
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Defs.Limits
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
open R2.Directional R2.Interval R2.AllDepth
namespace R2.Bounded
set_option linter.unusedSimpArgs false
set_option maxRecDepth 16000
structure Lane where
 w : Edges
 u : Edges
 cert : Link w u
abbrev line (t:Lane) (m h:Nat) := st t.w m h
theorem linePre (t : Lane) (h : Nat) {a b : Nat} (le : a ≤ b) :
    (line t a h).items <+: (line t b h).items := by
  unfold line st items
  dsimp only
  rw [show b=a+(b-a) by omega,vl_join]
  exact List.prefix_append _ _

theorem lineConf (t : Lane) (n h k: Nat) (hh:0<h):
 R2.Whole.marks rule k (st t.w (21*n) h).items=bounds n :=by
 let xs:=(st t.w (21*n) h).items
 have go (d i:Nat) (hd:i+d=n) (ps:List Nat):
   confirmedWalk rule k xs ps (21*i)=vlist (2*d) (fun j=>cut (2*i+j+1)):=by
   induction d generalizing i ps with
   | zero=>
     change confirmedWalk _ _ _ _ _=[]
     apply confirmed_stop;apply noEnds
     change (items t.w (21*n) h).length<21*i+3;simp [items];omega
   | succ d ih=>
     have hi:i<n:=by omega
     obtain ⟨w,c⟩:=((tile t.cert n h i k hi hh).1 ps).1
     obtain ⟨w',c'⟩:=((tile t.cert n h i k hi hh).1 ((21*i)::ps)).2
     rw [confirmed_cons w c,confirmed_cons w' c',show 21*i+21=21*(i+1) by omega,ih (i+1) (by omega)]
     rw [show 2*(d+1)=2*d+1+1 by omega,vl_succ,vl_succ]
     simp only [Nat.add_zero,oddCut]
     rw [show 2*i+1+1=2*(i+1) by omega,evenCut]
     congr 2
     apply congrArg (vlist (2*d));funext j;congr 1;omega
 unfold R2.Whole.marks confirmedRow bounds
 rw [vl_succ]
 change 0::confirmedWalk _ _ xs [] 0=0::_
 congr 1
 simpa only [Nat.mul_zero,Nat.zero_add] using go n 0 (by omega) []
theorem fromCells (k n:Nat) (s:Stage ℚ) (hn:0<n)
 (ht:∀i:Fin n,Nonempty (Trio s.items (21*i.val) (21*i.val+10) (21*i.val+21) (flag i.val)))
 (cf:R2.Whole.marks rule k s.items=bounds n):SignedRow k n s:=by
  classical
  let tr (i:Fin n):=Classical.choice (ht i)
  let cap (i:Nat):Fin n:=⟨i%n,Nat.mod_lt _ hn⟩
  let lo (i:Nat):Finished s.items:=(tr (cap i)).l
  let ro (i:Nat):Finished s.items:=(tr (cap i)).r
  let go (i:Nat):Finished s.items:=(tr (cap i)).g
  have fits (i:Nat) (hi:i<n):cap i=⟨i,hi⟩:=Fin.ext (Nat.mod_eq_of_lt hi)
  have gl (i:Nat) (hi:i<n):lo i=(tr ⟨i,hi⟩).l:=congrArg (fun z=>(tr z).l) (fits i hi)
  have gr (i:Nat) (hi:i<n):ro i=(tr ⟨i,hi⟩).r:=congrArg (fun z=>(tr z).r) (fits i hi)
  have gg (i:Nat) (hi:i<n):go i=(tr ⟨i,hi⟩).g:=congrArg (fun z=>(tr z).g) (fits i hi)
  let child (j:Nat) := if j%2=0 then lo (j/2) else ro (j/2)
  let held:=vlist (2*n) child
  let chosen:=vlist n go
  have L:held.length=2*n:=vl_len _ _
  have C:chosen.length=n:=vl_len _ _
  have getL (i:Nat) : child (2*i)=lo i:=by simp [child]
  have getR (i:Nat) : child (2*i+1)=ro i:=by
    simp only [child,show (2*i+1)%2≠0 by omega,ite_false,show (2*i+1)/2=i by omega]
  have atL (i:Nat) (hi:i<n):held[2*i]?=some (lo i):=by
    rw [List.getElem?_eq_getElem (by omega)];simp only [held,vl_get,getL]
  have atR (i:Nat) (hi:i<n):held[2*i+1]?=some (ro i):=by
    rw [List.getElem?_eq_getElem (by omega)];simp only [held,vl_get,getR]
  have atG (i:Nat) (hi:i<n):chosen[i]?=some (go i):=by
    rw [List.getElem?_eq_getElem (by omega)];simp only [chosen,vl_get]
  have bank:netBank s.items (bounds n)=some held:=by
    have zip:(bounds n).zip (bounds n).tail=vlist (2*n) (fun j=>(cut j,cut (j+1))):=by
      apply List.ext_getElem (by simp [bounds]);intro i _ _;simp [bounds,List.getElem_tail]
    unfold netBank;rw [zip]
    apply vl_mapM;intro j hj
    have lt:j/2<n:=by omega
    by_cases z:j%2=0
    · have a:j=2*(j/2):=by omega
      have b:= (tr ⟨j/2,lt⟩).ls
      have c0:cut j=21*(j/2):=by conv_lhs => rw [a,evenCut]
      change sameTrend s.items _ _=some _
      simpa only [c0,show cut (j+1)=21*(j/2)+10 from by conv_lhs => rw [a,oddCut],child,z,ite_true,gl _ lt] using b
    · have a:j=2*(j/2)+1:=by omega
      have b:=(tr ⟨j/2,lt⟩).rs
      change sameTrend s.items _ _=some _
      have c0:cut j=21*(j/2)+10:=by conv_lhs => rw [a,oddCut]
      have c1:cut (j+1)=21*(j/2)+21:=by rw [show j+1=2*(j/2+1) by omega,evenCut];omega
      simp only [c0,c1,child,z,ite_false,gr _ lt];exact b
  have oracle2 (i:Nat) (hi:i<n):fixedF s.items (bounds n) held (2*i) (2*(i+1))=some (go i):=by
    have q (j:Nat) (hj:j≤n):(bounds n)[2*j]?=some (21*j):=by
      rw [List.getElem?_eq_getElem (by simp [bounds];omega)];simp [bounds]
    have w:(held.map Finished.centers).extract (2*i) (2*(i+1))=[(lo i).centers,(ro i).centers]:=by
      apply List.ext_getElem (by simp [L];omega)
      intro j _ hj;have hj':j=0 ∨ j=1:=by simp at hj;omega
      rcases hj' with rfl|rfl <;> simp only [List.extract,List.getElem_take,List.getElem_drop,List.getElem_map,held,vl_get,List.getElem_cons_zero,List.getElem_cons_succ,Nat.add_zero,getL,getR]
    simp only [fixedF,bookOracle,oracle,q _ (by omega : i≤n),q _ (by omega:i+1≤n),Option.bind_some,w,List.flatten_cons,List.flatten_nil,List.append_nil]
    change prescribed s.items (21*i) (21*(i+1)) ((lo i).centers++(ro i).centers)=some (go i)
    simpa only [gg _ hi,gl _ hi,gr _ hi,show 21*(i+1)=21*i+21 by omega] using (tr ⟨i,hi⟩).pg
  have sol:=pairSolve (bounds:=bounds n) n L (fun i h=>by rw [oracle2 i h];rfl) (fun i hi=>by
    simp only [held,vl_get,getL,gl _ hi];exact (tr ⟨i,hi⟩).lk)
  have recov (i d:Nat) (le:i+d=n):books (fixedF s.items (bounds n) held) (2*i) (evens i d)=some (vlist d (fun j=>go (i+j))):=by
    induction d generalizing i with
    | zero=>rfl
    | succ d ih=>
      change (do return (←fixedF _ _ _ _ _)::(←books _ _ (evens (i+1) d)))=_
      rw [oracle2 _ (by omega),ih (i+1) (by omega),vl_succ]
      simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have rec0:books (fixedF s.items (bounds n) held) 0 (evens 0 n)=some chosen:=by simpa [chosen] using recov 0 n (by omega)
  have actual:=readFrom s k (2*n) (bounds n) held chosen (evens 0 n) cf bank (by simp [bounds]) sol rec0
  have mc:marksOut chosen=R2.CanonDeep.marks n 21:=by
    apply List.ext_getElem (by simp [marksOut,chosen,R2.CanonDeep.marks])
    intro j _ hj
    cases j with
    | zero=>simp [marksOut,R2.CanonDeep.marks]
    | succ i=>
      simp only [R2.CanonDeep.marks,vl_len] at hj
      have hi:i<n:=by omega
      simp only [marksOut,List.getElem_cons_succ,List.getElem_map,chosen,vl_get,gg _ hi,R2.CanonDeep.marks]
      have b:=(fixed_hit (tr ⟨i,hi⟩).pg).2.1
      exact b.trans (show 21*i+21=(i+1)*21 by omega)
  refine ⟨cf,held,chosen,bank,actual,mc,L,C,?_⟩
  intro i hi
  refine ⟨tr ⟨i,hi⟩,?_,?_,?_,?_⟩
  · simpa only [gl _ hi] using atL i hi
  · simpa only [gr _ hi] using atR i hi
  · simpa only [gg _ hi] using atG i hi
  · simpa only [gg _ hi] using oracle2 i hi

theorem lineSigned (t:Lane) (n h k:Nat) (hh:0<h) (hn:0<n) : SignedRow k n (line t (21*n) h):=
 fromCells _ _ _ hn (fun i=>(tile t.cert n h i.val k i.isLt hh).2.1) (lineConf t n h k hh)
theorem lineHealthy (t : Lane) (m h : Nat) (hh : 0<h) :
    (result 0 (line t m h)).isSome = true := by
  obtain ⟨_,_,_,ok,_⟩ := (lineSigned t (m+1) h 0 hh (by omega)).ledger
  apply possiblePast (linePre t h (by omega : m ≤ 21*(m+1)))
  rw [ok]; rfl

theorem lineMid (t : Lane) (h n : Nat) (hh : 0<h) :
    R2.LivePair.coords (line t (21*n+10) h) = vlist (2*n+2) cut := by
  have pre := linePre t h (by omega : 21*n+10 ≤ 21*(n+1))
  have eq := marksRestrict pre
  rw [lineConf t (n+1) h 0 hh] at eq
  unfold R2.LivePair.coords
  rw [eq]
  simp only [line,st,items,vl_len]
  unfold bounds
  rw [show 2*(n+1)+1=2*n+2+1 by omega,vl_end,List.filter_append]
  have all : (vlist (2*n+2) cut).filter (· ≤ 21*n+10) = vlist (2*n+2) cut := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
    simp only [vl_len] at hj
    simp only [vl_get,decide_eq_true_eq,cut]
    split <;> omega
  rw [all,show 2*n+2=2*(n+1) by omega,evenCut]
  simp [show ¬21*(n+1)≤21*n+10 by omega]


end R2.Bounded
