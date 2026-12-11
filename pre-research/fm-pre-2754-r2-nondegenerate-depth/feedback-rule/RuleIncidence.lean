import FeedbackShape
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level ChanLab.Tower ChanLab.Signal
open R2.Directional R2.Feedback
namespace R2.RuleView
variable {P : Type _} [LinearOrder P]
def row (p : CenterPolicy) (k : Nat) (xs : List (Seg P)) := 0 :: ends (rowRead p xs k)
def SeededEdge (xs : List (Seg P)) (i j : Nat) : Prop :=
    i+3≤j ∧ j≤xs.length ∧ (List.range (j-i-2)).any (fun n=>CanSeedCenter xs (i+n))=true

theorem real_seed {xs : List (Seg P)} (f : Finished xs) (typed : (classifyTrend f).isSome = true) :
    SeededEdge xs f.first f.stop := by
  have ne : f.centers≠[] := by intro e;simp [classifyTrend,e] at typed
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨lo,hi,cover⟩ := f.inside z hz
  have tri := R2.Interval.three z
  have eq (n : Nat) (hn : n<3) : xs[z.start+n]? = z.cover[n]? := by
    rw [←cover,List.extract_eq_take_drop,List.getElem?_take_of_lt (by omega : n<z.stop-z.start),List.getElem?_drop]
  have a : xs[z.start]?=some z.a := by simpa [Center.cover] using eq 0 (by decide)
  have seed : CanSeedCenter xs z.start = true := by
    unfold CanSeedCenter
    rw [a,eq 1 (by decide),eq 2 (by decide)]
    exact decide_eq_true z.seed
  refine ⟨by omega,f.bounded.2,List.any_eq_true.mpr ⟨z.start-f.first,List.mem_range.mpr (by omega),?_⟩⟩
  rwa [show f.first+(z.start-f.first)=z.start by omega]

private theorem indexEdges {xs : List (Seg P)} {fs : List (Finished xs)} {a b : Nat} (cv : Tiled a b fs)
    (n i j : Nat) (u : (a::fs.map Finished.stop)[n]?=some i)
    (v : (a::fs.map Finished.stop)[n+1]?=some j) : SeededEdge xs i j := by
  induction fs generalizing a n with
  | nil => simp at v
  | cons f fs ih =>
    obtain ⟨ha,cl,t⟩:=cv
    cases n with
    | zero => obtain rfl : a=i := Option.some.inj u; obtain rfl : f.stop=j := Option.some.inj v; exact ha ▸ real_seed f cl
    | succ n => exact ih t n u v

theorem rowIndex (p : CenterPolicy) (k : Nat) (xs : List (Seg P)) (n i j : Nat)
    (u : (row p k xs)[n]?=some i) (v : (row p k xs)[n+1]?=some j) : SeededEdge xs i j := by
  obtain ⟨fs,he,cv⟩ := confirmedTiling p xs k
  have eq : row p k xs=0::fs.map Finished.stop := congrArg (List.cons 0) (ends_agree p xs _ _ he)
  rw [eq] at u v;exact indexEdges cv n i j u v

def nextOf (cs : List Nat) (past : List Nat) (i : Nat) :=
    if cs[past.length]?=some i then cs[past.length+1]? else none

def next (p : CenterPolicy) (k : Nat) (xs : List (Seg P)) := nextOf (row p k xs)

theorem next_seed (p : CenterPolicy) (k : Nat) (xs : List (Seg P)) {past : List Nat} {i j : Nat}
    (e : next p k xs past i=some j) : SeededEdge xs i j := by
  unfold next nextOf at e
  split at e
  · exact rowIndex p k xs _ _ _ (by assumption) e
  · contradiction

theorem next_stable (p : CenterPolicy) (k : Nat) {xs ys : List (Seg P)} (pre : xs <+: ys)
    {past : List Nat} {i j : Nat} (e : next p k xs past i=some j) : next p k ys past i=some j := by
  have hp : row p k xs <+: row p k ys := List.cons_prefix_cons.mpr ⟨rfl,
    local_mono p k (s:=⟨xs,[]⟩) (t:=⟨ys,[]⟩) pre⟩
  unfold next nextOf at e ⊢;split at e
  · rename_i cond
    have first := getElem?_of_prefix hp (List.getElem?_eq_some_iff.mp cond).choose
    have sec := getElem?_of_prefix hp (List.getElem?_eq_some_iff.mp e).choose
    rw [ite_eq_left (first.symm.trans cond),←sec,e]
  · contradiction
#print axioms next_seed
end R2.RuleView
