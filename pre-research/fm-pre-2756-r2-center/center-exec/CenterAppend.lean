import CenterWindow
namespace Chan.Exec
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Proofs.CenterBasics
universe u
variable {P:Type u} [LinearOrder P]
theorem sliceSame {A:Type u} (xs ys:List A) (i j:Nat) (endOK:j≤xs.length):
 (xs++ys).extract i j=xs.extract i j:=by
 unfold List.extract
 rw [←List.drop_take,←List.drop_take,List.take_append_of_le_length endOK]
theorem windowFields {xs:List (Seg P)} {i j:Nat} {z:Center P} (hit:Center.window? xs i j=some z):
 z.start=i ∧ z.stop=j ∧ j≤xs.length ∧ xs.extract i j=z.cover:=by
 have w:=Chan.Proofs.CanonicalTower.win_fields hit
 have h:=(window?_cover hit).1
 have eq:=congrArg List.length w.1
 simp only [List.extract,List.length_take,List.length_drop] at eq
 exact ⟨h,by unfold Center.stop;rw [h];omega,w.2.2,w.1⟩
theorem ofWindow_thirdAt_append (xs ys : List (Seg P)) (i j : Nat) (z : Center P) (acc : CenterAcc P)
    (hz : Center.window? xs i j = some z) (hacc : CenterAcc.ofWindow? xs i j = some acc)
    (d : Dir) (k : Nat) :
    acc.thirdAt d (xs ++ ys) k = z.thirdAt d (xs ++ ys) k := by
 rw [fullWindow,hz,Option.map_some] at hacc
 cases Option.some.inj hacc
 obtain ⟨h1,h2,h3,h4⟩:=windowFields hz
 have hp:(xs++ys).extract z.start z.stop=z.cover:=by rw [h1,h2,sliceSame _ _ _ _ h3,h4]
 simpa only [execThirdAt,execThirdAtGate,hp,decide_true,Bool.true_and,CenterAcc.thirdAt] using execThirdAt_eq z d (xs++ys) k
theorem slotStable (z:Center P) (d:Dir) (xs ys:List (Seg P)) (k:Nat) (inCover:z.stop≤xs.length) (hk:k+2≤xs.length):
 z.thirdShapeAt d (xs++ys) k=z.thirdShapeAt d xs k:=by
 simp only [thirdShapeAt,sliceSame _ _ _ _ inCover,List.getElem?_append_left (show k<xs.length by omega),List.getElem?_append_left (show k+1<xs.length by omega)]
theorem thirdAt_append_stable (z : Center P) (d : Dir) (xs ys : List (Seg P)) (k : Nat)
    (hk : k + 2 ≤ xs.length) :
    z.thirdAt d (xs ++ ys) k = z.thirdAt d xs k := by
 apply Bool.eq_iff_iff.mpr
 rw [thirdAt_iff,thirdAt_iff]
 by_cases h:z.stop≤k+1
 · have hstop:z.start+3≤z.stop:=by simp only [Center.stop,Center.cover,List.length_cons];omega
   rw [slotStable _ _ _ _ _ (by omega) hk,slotStable _ _ _ _ _ (by omega) (by omega)]
 · have h1:k+1≠z.stop:=by omega
   have h2:k≠z.stop:=by omega
   simp only [h1,h2,false_and,or_false,and_false]
theorem sliceSucc {A:Type u} (xs:List A) (i j:Nat) (h:i≤j) (hj:j<xs.length):
 xs.extract i (j+1)=xs.extract i j++[xs[j]]:=by
 unfold List.extract
 rw [show j+1-i=(j-i)+1 by omega,List.take_succ_eq_append_getElem (by simp;omega),List.getElem_drop]
 simp only [show i+(j-i)=j by omega]
theorem ofWindow_succ (xs : List (Seg P)) (i j : Nat) (hj : i + 3 ≤ j) (hlen : j < xs.length) :
    CenterAcc.ofWindow? xs i (j + 1) = (CenterAcc.ofWindow? xs i j).bind (·.extend? xs[j]) := by
 have n1:¬(xs.length<j+1 ∨ j+1<i+3):=by omega
 have n2:¬(xs.length<j ∨ j<i+3):=by omega
 simp only [CenterAcc.ofWindow?,n1,n2,ite_false,sliceSucc _ _ _ hj hlen,List.foldl_append,List.foldl_cons,List.foldl_nil]
#print axioms ofWindow_thirdAt_append
#print axioms thirdAt_append_stable
#print axioms ofWindow_succ
end Chan.Exec
