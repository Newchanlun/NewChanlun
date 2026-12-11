import WholeRead
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower R2.Interval
namespace R2.Whole
variable {P : Type _} [LinearOrder P]

theorem free_hit {xs : List (Seg P)} {a b : Nat} {f : Finished xs} (hit : free xs a b=some f) :
    f.first=a ∧ f.stop=b ∧ (classifyTrend f).isSome=true := by
  obtain ⟨k,_,eq⟩:= List.exists_of_findSome?_eq_some hit
  obtain ⟨l,r,t⟩:=search_sound eq
  exact ⟨l,r,Option.isSome_iff_exists.mpr ⟨_,t⟩⟩

theorem fixed_hit {xs : List (Seg P)} {a b : Nat} {cs : List (Center P)} {f : Finished xs}
    (h : prescribed xs a b cs=some f) :
    f.first=a ∧ f.stop=b ∧ f.centers=cs ∧ (classifyTrend f).isSome=true := by
  unfold prescribed at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  cases h;exact ⟨rfl,rfl,rfl,by assumption⟩

theorem oracle_hit {xs : List (Seg P)} {ms : List Nat} {zss : Option (List (List (Center P)))}
    {i j : Nat} {f : Finished xs} (h : bookOracle xs ms zss i j=some f) :
    ms[i]?=some f.first ∧ ms[j]?=some f.stop ∧ (classifyTrend f).isSome=true := by
  unfold bookOracle oracle at h
  cases hi : ms[i]? with
  | none=>simp [hi] at h
  | some a=>
    cases hj : ms[j]? with
    | none=>simp [hi,hj] at h
    | some b=>
      simp [hi,hj] at h
      cases zss with
      | none=>obtain ⟨rfl,rfl,c⟩:=free_hit h;exact ⟨rfl,rfl,c⟩
      | some z=>obtain ⟨rfl,rfl,_,c⟩:=fixed_hit h;exact ⟨rfl,rfl,c⟩

/-- 整条返回路径不仅有边：端点属于原确认行，且逐一读回了同端点同类别的真实账。 -/
inductive Witness (xs : List (Seg P)) (ms : List Nat) : Nat→List Nat→List (Finished xs)→Prop
| nil (i) : Witness xs ms i [] []
| step {i j rs f fs} : ms[i]?=some f.first → ms[j]?=some f.stop →
    (classifyTrend f).isSome=true → Witness xs ms j rs fs → Witness xs ms i (j::rs) (f::fs)

theorem witnessed {xs : List (Seg P)} {ms : List Nat} {zss : Option (List (List (Center P)))}
    {i : Nat} {rs : List Nat} {fs : List (Finished xs)}
    (h : books (bookOracle xs ms zss) i rs=some fs) : Witness xs ms i rs fs := by
  induction rs generalizing i fs with
  | nil=>cases h;exact .nil _
  | cons j tail ih=>
    cases e : bookOracle xs ms zss i j with
    | none=>simp [books,e] at h
    | some f=>
      cases g : books (bookOracle xs ms zss) j tail with
      | none=>simp [books,e,g] at h
      | some ws=>
        simp [books,e,g] at h
        obtain rfl:=h
        obtain ⟨a,b,c⟩:=oracle_hit e
        exact .step a b c (ih g)

theorem recovered {xs : List (Seg P)} {ms : List Nat} {zss : Option (List (List (Center P)))}
    {path : List Nat} {fs : List (Finished xs)} {n : Nat}
    (h : decompose (bookOracle xs ms zss) n=some (path,fs)) :
    Best (fun i j=>(bookOracle xs ms zss i j).isSome) n 0 path ∧ Witness xs ms 0 path fs := by
  let f:=bookOracle xs ms zss
  change decompose f n = _ at h
  unfold decompose at h
  cases e : solve (fun a b=>(f a b).isSome) n with
  | none=>simp [e] at h
  | some ps=>
    cases g : books f 0 ps with
    | none=>simp [e,g] at h
    | some ws=>simp [e,g] at h;obtain ⟨rfl,rfl⟩:=h;exact ⟨solve_best e,witnessed g⟩

theorem true_bounds (sub : BlockRule) (k : Nat) (xs : List (Seg P)) :
    (marks sub k xs).IsChain (· < ·) ∧ ∀ j∈marks sub k xs,j≤xs.length :=
  confirmedWalk_geometry sub k xs [] 0 (Nat.zero_le _)
end R2.Whole
