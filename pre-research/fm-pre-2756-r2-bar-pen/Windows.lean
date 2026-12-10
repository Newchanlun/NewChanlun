import Original
open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path
namespace Chan.Exec
universe u
variable {P:Type u} [LinearOrder P]
def endWindow (rev:List (MergedBar P)) : List (LocalFractal P) :=
 match rev with
 | c::b::a::_=>window3 (rev.length-3) a b c
 | _=>[]
theorem scanHead (i:Nat) (a b c:MergedBar P) (t:List (MergedBar P)):
 scanFractalsFrom i (a::b::c::t)=window3 i a b c++scanFractalsFrom (i+1) (b::c::t):=by
 simp only [scanFractalsFrom,window3]
 split <;> rfl
theorem appendWindow (i:Nat) (pref:List (MergedBar P)) (a b c:MergedBar P):
 scanFractalsFrom i (pref++[a,b,c])=scanFractalsFrom i (pref++[a,b])++window3 (i+pref.length) a b c:=by
 induction pref generalizing i with
 | nil=>simp [window3,scanFractalsFrom]
 | cons p pref ih=>
   have recur:=ih (i+1)
   cases pref with
   | nil=>simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil] at *
          rw [scanHead i p a b [c],scanHead i p a b []];simp [window3,scanFractalsFrom]
   | cons z tail=>
     cases tail with
     | nil=>simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil] at *
            rw [scanHead i p z a [b,c],scanHead i p z a [b],recur,List.append_assoc]
     | cons w t=>
       simp only [List.cons_append] at *
       rw [scanHead i p z w _,scanHead i p z w _,recur,List.append_assoc]
       simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem scanSnoc (rev:List (MergedBar P)) (b:MergedBar P):
 scanLocalFractals (b::rev).reverse=scanLocalFractals rev.reverse++endWindow (b::rev) := by
 cases rev with
 | nil=>rfl
 | cons a t=>cases t with
   | nil=>rfl
   | cons z p=>
     simpa [scanLocalFractals,endWindow,List.append_assoc] using appendWindow 0 p.reverse z a b
theorem centerBound (i:Nat) (l:List (MergedBar P)) (f:LocalFractal P) (hf:f∈scanFractalsFrom i l):
 f.center<i+l.length := by
 match l with
 | []|[_]|[_,_]=>simp [scanFractalsFrom] at hf
 | a::b::c::t=>
   rw [scanHead] at hf;rcases List.mem_append.mp hf with here|later
   · simp only [window3,scanFractalsFrom] at here
     split at here <;> simp_all [LocalFractal.center]
   · have:=centerBound (i+1) (b::c::t) f later;simp at *;omega
termination_by l.length
end Chan.Exec
