import FixedSigns
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level R2.Whole
namespace R2.WholeDeep

def allEnd (i : Nat) : Nat→List Nat
| 0=>[]
| d+1=>(i+1)::allEnd (i+1) d

theorem routeEnd {E n : _} (unit : ∀ i, i<n → E i (i+1)=true)
    (i d : Nat) (e : i+d=n) : Route E n i (allEnd i d) := by
  induction d generalizing i with
  | zero=>simp at e;subst n;exact .done
  | succ d ih=>exact .step (by omega) (unit _ (by omega)) (ih _ (by omega))

theorem onlyPath {E n : _} (exc : ∀ i j, i+1<j → j≤n → E i j=false)
    {i ps} (r : Route E n i ps) : ps=allEnd i (n-i) := by
  induction r with
  | done=>simp [allEnd]
  | @step i j ps lt edge tail ih=>
    have b:=tail.le
    have jj:j=i+1:=by by_contra ne;have t:=exc i j (by omega) b;rw [t] at edge;contradiction
    subst j
    rw [show n-i=(n-(i+1))+1 by omega,allEnd,ih]

theorem solved {P : Type} [LinearOrder P] {xs : List (Seg P)} {ms} {fs : List (Finished xs)}
    (a : Aligned ms fs) :
    solve (fun i j=>(fixedF xs ms fs i j).isSome) fs.length=some (allEnd 0 fs.length) := by
  let E:=fun i j=>(fixedF xs ms fs i j).isSome
  have p:=routeEnd (E:=E) (n:=fs.length) (fun i l=>by simp [E,single a i l]) 0 fs.length (by omega)
  obtain ⟨ps,h⟩:=Option.isSome_iff_exists.mp ((solve_iff E fs.length).2 ⟨_,p⟩)
  have eq:=onlyPath (fun i j ij jb=>by simp [E,disallow a i j ij jb]) (solve_best h).route
  simpa [eq] using h

theorem recoveredBank {P : Type} [LinearOrder P] {xs : List (Seg P)} {ms} {fs : List (Finished xs)}
    (a : Aligned ms fs) (i d) (e : i+d=fs.length) :
    books (fixedF xs ms fs) i (allEnd i d)=some (fs.drop i) := by
  induction d generalizing i with
  | zero=>simp [allEnd,books,List.drop_eq_nil_of_le (by omega : fs.length≤i)]
  | succ d ih=>
    have l:i<fs.length:=by omega
    have spl:= List.drop_eq_getElem_cons (l:=fs) l
    change (do return (←fixedF xs ms fs i (i+1))::(←books (fixedF xs ms fs) (i+1) (allEnd (i+1) d)))=_
    rw [single a i l,ih _ (by omega)]
    exact congrArg some spl.symm

theorem parentDecomp {P : Type} [LinearOrder P] {xs : List (Seg P)} {ms} {fs : List (Finished xs)}
    (a : Aligned ms fs) :
    decompose (fixedF xs ms fs) fs.length=some (allEnd 0 fs.length,fs) := by
  unfold decompose
  rw [solved a]
  simp [recoveredBank a 0 fs.length (by omega)]
#print axioms parentDecomp
end R2.WholeDeep
