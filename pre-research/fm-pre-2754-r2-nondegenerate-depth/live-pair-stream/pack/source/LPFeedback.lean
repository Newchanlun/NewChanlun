import LPSettlement
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Proofs.CanonicalTower
open Chan.Proofs.InterfaceLaws ChanLab.Tower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep
namespace R2.LivePair

/-- 在当前的真实底层 stage 上，只将程序已经发布的相邻父界交给原粗化器。 -/
def sealedRise (q : Nat) :=
  ((tape q).ascend .firstSegment (0::(archive (hist q)).map Prod.snd)).map Prod.snd

theorem idStops (n:Nat) : 0::(ids n).map Prod.snd=R2.CanonDeep.marks n 21 := by
  unfold R2.CanonDeep.marks; rw [vl_succ]
  apply congrArg (List.cons 0)
  apply List.ext_getElem (by simp [ids])
  intro i _ _; simp [ids,cellID];omega

theorem ascendPrefixCells (m n:Nat) (hn:0<n) (fit:21*n≤m) :
    (row 0 m 1).ascend .firstSegment (R2.CanonDeep.marks n 21) =
      some (R2.CanonDeep.marks n 21,row 1 n 21) := by
  let marks := R2.CanonDeep.marks
  have mem : (marks n 21).all (fun j=>(marks m 1).contains j)=true := by
    apply List.all_eq_true.mpr
    intro x hx; obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem hx
    simp [marks,R2.CanonDeep.marks] at hj ⊢
    exact (by simpa [R2.CanonDeep.marks] using (marks_mem (h:=1) (i:=j*21) (n:=m) (by omega)))
  have loc : (marks n 21).map (fun j=>(marks m 1).idxOf j)=marks n 21 := by
    apply List.ext_getElem (by simp)
    intro j hj _
    have jj:j≤n:=by simp [marks,R2.CanonDeep.marks] at hj;omega
    simp only [List.getElem_map,marks,R2.CanonDeep.marks,vl_get]
    simpa only [R2.CanonDeep.marks,Nat.mul_one] using (bound_idx (n:=m) (i:=j*21) (h:=1) (by decide) (by omega))
  have pre:=itemsPre 0 1 fit
  have fn (j:Nat) (lt:j<n) : BlockRule.coarsen (items (spine 0) m 1) (j*21) (j*21+21) .firstSegment
      = some (seg (spine 1 j) j 21) := by
    have old:BlockRule.coarsen (items (spine 0) (21*n) 1) (j*21) (j*21+21) .firstSegment=
        some (seg (spine 1 j) j 21) := by
      rw [Nat.mul_comm j 21];exact (cellData 0 n 1 j 0 lt (by decide)).2.2
    exact (coarsen_prefix pre (by simp [row,st,items];omega) .firstSegment).trans old
  unfold Stage.ascend
  change (do
    if (marks n 21).length<2 || !(marks n 21).all (fun j=>(marks m 1).contains j) then none else
      let lc:=(marks n 21).map (fun j=>(marks m 1).idxOf j)
      let ss←(lc.zip lc.tail).mapM fun (p:Nat×Nat)=>BlockRule.coarsen (items (spine 0) m 1) p.1 p.2 .firstSegment
      some (lc,(⟨ss,marks n 21⟩ : Stage ℚ)))=_
  have len : ¬(marks n 21).length<2 := by simp [marks,R2.CanonDeep.marks];omega
  simp only [len,decide_false,mem,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false,loc,
    show (marks n 21).zip (marks n 21).tail=_ from consecutive n 21]
  rw [vl_mapM n _ (fun j=>seg (spine 1 j) j 21) _ fn]
  rfl

theorem feedbackAt (q:Nat) {n:Nat} (count:(archive (hist q)).length=n) (hn:0<n) :
    sealedRise q=some (row 1 n 21) := by
  have yes:n-1<(archive (hist q)).length:=by omega
  have when:=(entryTime _ q).1 yes
  have qq:q=q-2+2:=by unfold release at when;omega
  have eq:=exactShape q
  rw [count] at eq
  unfold sealedRise;rw [eq,idStops]
  conv_lhs => arg 2; arg 1; rw [qq,baseAt]
  rw [ascendPrefixCells _ n hn (by unfold release at when;omega)];rfl

/-- 第 n 个双子父的上层确认需要第 21n+10 个底层已发父。 -/
def upperClock (n:Nat):=release (21*n+10)

theorem upperAt (i:Nat) :
    let m:=21*(i+1)+10
    let q:=upperClock (i+1)
    sealedRise q=some (row 1 m 21) ∧
    rise 0 (tape (21*m+2))=some (row 1 m 21) ∧
    publishAt (row 1 m 21) 1 (2*i+1)=some (evens 0 (i+1)) := by
  intro m q
  refine ⟨feedbackAt q (by change (archive (hist (release m))).length=m;rw [exactAt];simp [ids])
      (by dsimp [m];omega),?_,?_⟩
  · rw [baseAt];exact rise21 0 0 m 1 (by dsimp [m];omega) (by decide)
  · have eq : publishAt (row 1 m 21) 1 (2*i+1)=publishAt (row 1 m 21) 0 (2*i+1) := by
      unfold publishAt;rw [levelCoords 1]
    exact eq.trans (wallRead 1 21 i (by decide))

theorem upperAfter (i q:Nat) (time:upperClock (i+1)≤q) :
    ∃ s,sealedRise q=some s ∧ OnBooks s 1 i ∧
      s.raw[21*i]?=some (441*i) ∧ s.raw[21*i+10]?=some (441*i+210) ∧
      s.raw[21*i+21]?=some (441*i+441) ∧
      ∀ path ps,result 1 s=some (path,ps) → evens 0 (i+1) <+: path := by
  let n:=(archive (hist q)).length
  have sub:=archiveAtLeast (21*(i+1)+10) q time
  have fit:21*(i+1)+10≤n:=by simpa [ids,n] using sub.length_le
  let s:=row 1 n 21
  have raw (j:Nat) (hj:j≤n):s.raw[j]?=some (21*j) := by
    change (R2.CanonDeep.marks n 21)[j]?=_
    rw [List.getElem?_eq_getElem (by simp [R2.CanonDeep.marks];omega)]
    simp [R2.CanonDeep.marks,Nat.mul_comm]
  refine ⟨s,feedbackAt q rfl (by omega),realAt 1 21 1 i n (by decide) fit,?_,?_,?_,?_⟩
  · rw [raw _ (by omega)];congr 1;omega
  · rw [raw _ (by omega)];congr 1;omega
  · rw [raw _ (by omega)];congr 1;omega
  · intro path ps actual
    exact onSuccessfulFuture (s:=row 1 (21*(i+1)+10) 21) (s':=s) (itemsPre 1 21 fit) (upperAt i).2.2 actual

/-- 读的恰是此刻最新的一道墙；原段坐标不与上层子序号混用。 -/
theorem upperLatest (i:Nat) :
    ∃ s, sealedRise (upperClock (i+1))=some s ∧
      let ms:=R2.Whole.marks rule 1 s.items
      publishAt s 1 (ms.length-3)=some (evens 0 (i+1)) ∧
      ∀ j,j≤i+1 → s.raw[ms[2*j]!]?=some (441*j) := by
  let s:=row 1 (21*(i+1)+10) 21
  refine ⟨s,(upperAt i).1,?_⟩
  have ms : R2.Whole.marks rule 1 s.items = vlist (2*(i+1)+2) cut :=
    (levelCoords 1 s).trans (midpoint 1 21 (i+1) (by decide))
  dsimp only;rw [ms]
  constructor
  · rw [vl_len,show 2*(i+1)+2-3=2*i+1 by omega]
    exact (upperAt i).2.2
  · intro j hj
    have fit:2*j<(vlist (2*(i+1)+2) cut).length:=by simp;omega
    rw [getElem!_pos (vlist (2*(i+1)+2) cut) (2*j) fit,vl_get,evenCut]
    change (R2.CanonDeep.marks (21*(i+1)+10) 21)[21*j]?=_
    rw [List.getElem?_eq_getElem (by simp [R2.CanonDeep.marks];omega)]
    simp [R2.CanonDeep.marks];omega

end R2.LivePair
