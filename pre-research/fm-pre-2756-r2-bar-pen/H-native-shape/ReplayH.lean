import WaveH
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.Head.Checked
namespace HBridge
open Phase
set_option linter.unusedSimpArgs false
abbrev sat (u:List B) := penPivots.saturatePivots .preferLater (edge u) (data u)
theorem preEnds :
    Evidence.prefixSteps.head?=some [fp 1,fp 6,fp 15] ∧
    Evidence.prefixSteps.getLast?=some [fp 5,fp 10,fp 15] := by decide +kernel
theorem replaySat {u} {xs:List X} {n rows}
    (yes:Corridor.nativeSteps .preferLater (RailPeer.books u) xs n=some rows) :
    rows.head?=some xs ∧ ∃ys,rows.getLast?=some ys ∧ ∀fuel,sat u (fuel+n) xs=sat u fuel ys := by
  induction n generalizing xs rows with
  | zero=>
    change some [xs]=some rows at yes;cases yes
    exact ⟨rfl,xs,rfl,fun _=>rfl⟩
  | succ n ih=>
    rw [Corridor.nativeSteps] at yes
    obtain ⟨v,r,z⟩:=Option.bind_eq_some_iff.mp yes
    obtain ⟨rs,go,rfl⟩:=Option.map_eq_some_iff.mp z
    obtain ⟨_,ys,l,fin⟩:=ih go
    refine ⟨rfl,ys,by simp [List.getLast?_cons,l],?_⟩
    intro fuel
    change repair u none xs=some v at r
    rw [show fuel+(n+1)=(fuel+n)+1 by omega]
    unfold sat;rw [penPivots.saturatePivots]
    change penPivots.penRepair .preferLater (edge u) (data u) none xs=some v at r
    rw [r];exact fin fuel
/-- 从真实四步脚本两端消去同一个未知尾，得到完整后续波形。 -/
theorem afterFour {u} (q:Q u) (fuel:Nat) :
    sat u (fuel+4) (R2.Wipe.anchor (stack oldPenRule (RailPeer.books u)))=
       sat u fuel (wave u (N u/5) (N u/5)) := by
  let k:=N u/5
  have dep:35≤N u:=(Rail.complete _ q).1
  have k7:7≤k:=by dsimp [k];omega
  obtain ⟨x,t,yes⟩:=Evidence.four _ q
  obtain ⟨first,ys,last,fin⟩:=replaySat (u:=u) yes
  rw [List.head?_map,preEnds.1] at first
  rw [List.getLast?_map,preEnds.2] at last
  have eqFirst:=Option.some.inj first
  have eqLast:=Option.some.inj last
  dsimp only at eqFirst eqLast
  rw [←initialPoint u (i:=1) (by decide),←initialPoint u (i:=6) (by decide),
    ←initialPoint u (i:=15) (by decide),anchor q] at eqFirst
  rw [←initialPoint u (i:=5) (by decide),←initialPoint u (i:=10) (by decide),
    ←initialPoint u (i:=15) (by decide)] at eqLast
  let rest:=span (fslot u) 4 (k-3)
  have a:anch u k=point u 1::point u 6::point u 15::rest:=by
    unfold anch;rw [show k-2=(k-3)+1 by omega,spCons];rfl
  have w:wave u k k=point u 5::point u 10::point u 15::rest:=by
    unfold wave
    rw [Nat.sub_self,show k=((k-3)+1+1+1) by omega] -- 只展开前三项
    simp only [spCons];simp [rest,span,show k-3+1+1+1-3=k-3 by omega]
  change _=anch u k at eqFirst
  rw [a] at eqFirst
  have tail:x::t=rest:=by simpa only [List.cons_append,List.nil_append,List.cons.injEq,true_and] using eqFirst
  rw [fin fuel,←eqLast,tail]
  change _=sat u fuel (wave u k k)
  rw [w];rfl
#print axioms afterFour
end HBridge
