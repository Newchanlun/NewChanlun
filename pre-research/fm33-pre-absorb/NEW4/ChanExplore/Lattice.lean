import ChanExplore.Scans
namespace FM33
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

def barOp (d : Dir) (a b : Bar P) := (mergePair d (.singleton a 0) (.singleton b 0)).range
theorem merge_range (d : Dir) (a b : MergedBar P) :
    (mergePair d a b).range = barOp d a.range b.range := by cases d <;> rfl
#print axioms merge_range

theorem join_coords (a b : Bar P) :
    ((barOp .up a b).lo,(barOp .up a b).hi) = (max a.lo b.lo,max a.hi b.hi) := rfl
#print axioms join_coords
theorem meet_coords (a b : Bar P) :
    ((barOp .down a b).lo,(barOp .down a b).hi) = (min a.lo b.lo,min a.hi b.hi) := rfl
#print axioms meet_coords
theorem barOp_assoc (d : Dir) (a b c : Bar P) :
    barOp d (barOp d a b) c = barOp d a (barOp d b c) := by
  cases d <;> simp [barOp, mergePair, MergedBar.singleton, max_assoc,min_assoc]
#print axioms barOp_assoc
theorem barOp_comm (d : Dir) (a b : Bar P) : barOp d a b = barOp d b a := by
  cases d <;> simp [barOp, mergePair, MergedBar.singleton, max_comm,min_comm]
#print axioms barOp_comm
theorem barOp_idem (d : Dir) (a : Bar P) : barOp d a a = a := by
  cases d <;> simp [barOp, mergePair, MergedBar.singleton]
#print axioms barOp_idem
theorem source_tie_not_comm :
    let r : Bar Nat := ⟨0,0,le_rfl⟩
    mergePair .up (.singleton r 0) (.singleton r 1) ≠ mergePair .up (.singleton r 1) (.singleton r 0) := by decide
#print axioms source_tie_not_comm

theorem inclusion_iff (a b : Bar P) :
    hasInclusion a b ↔ ¬a.strictUp b ∧ ¬a.strictDown b := by
  unfold hasInclusion Bar.strictDown Bar.strictUp Bar.contains
  grind
#print axioms inclusion_iff
def along (d : Dir) (a b : Bar P) : Prop := if d = .up then a.strictUp b else a.strictDown b
theorem along_merge (d : Dir) (a b c : Bar P) (h : along d a b) : along d a (barOp d b c) := by
  cases d <;> simp_all [along, barOp, mergePair, MergedBar.singleton, Bar.strictUp, Bar.strictDown]
#print axioms along_merge
private theorem along_free (d : Dir) (a b : Bar P) (h : along d a b) : ¬hasInclusion a b := by
  cases d <;> simp_all [inclusion_iff,along]
#print axioms along_free
private theorem new_along (a b : Bar P) (h : ¬hasInclusion a b) :
    along (if a.hi < b.hi then .up else .down) a b := by
  rw [inclusion_iff] at h
  simp only [Bar.strictDown,Bar.strictUp] at h
  split <;> simp [along,Bar.strictDown,Bar.strictUp] <;> grind
#print axioms new_along

private def consistent (dir : Dir) (doneRev : List (MergedBar P)) (a : MergedBar P) : Prop :=
  doneRev.IsChain (fun x y => ¬hasInclusion y.range x.range) ∧
  ∀ b ∈ doneRev.head?, along dir b.range a.range

private theorem norm_loop (i : Nat) (d : Dir) (acc : List (MergedBar P)) (a : MergedBar P)
    (xs : List (Bar P)) (h : consistent d acc a) :
    IsInclusionFree (klineNormalize.loop i d acc a xs) := by
  induction xs generalizing i d acc a with
  | nil =>
    change List.IsChain _ (a::acc).reverse
    rw [List.isChain_reverse]
    cases acc with
    | nil => simp
    | cons b bs => exact List.isChain_cons_cons.mpr ⟨along_free _ _ _ (h.2 b (by simp)), h.1⟩
  | cons b bs ih =>
    simp only [klineNormalize.loop]
    split
    · apply ih
      exact ⟨h.1,fun p hp => by rw [merge_range]; exact along_merge _ _ _ _ (h.2 p hp)⟩
    · rename_i no
      apply ih
      constructor
      · cases acc with
        | nil => simp
        | cons p ps => exact List.isChain_cons_cons.mpr ⟨along_free _ _ _ (h.2 p (by simp)), h.1⟩
      · simpa [MergedBar.singleton] using new_along a.range b no
#print axioms norm_loop

theorem normalize_free (cfg : InitIncludePolicy) (xs : List (Bar P)) :
    IsInclusionFree (klineNormalize cfg xs) := by
  cases xs with
  | nil => exact .nil
  | cons x xs => exact norm_loop 1 cfg.initial [] (.singleton x 0) xs (by simp [consistent])
#print axioms normalize_free

def lastEdit (z : MergedBar P) (old new : List (MergedBar P)) : Prop :=
  new = old ++ [z] ∨ ∃ pre a d, old = pre ++ [a] ∧ new = pre ++ [mergePair d a z]

private theorem loop_snoc (i : Nat) (d : Dir) (acc : List (MergedBar P)) (a : MergedBar P)
    (xs : List (Bar P)) (b : Bar P) :
    lastEdit (.singleton b (i+xs.length)) (klineNormalize.loop i d acc a xs)
      (klineNormalize.loop i d acc a (xs++[b])) := by
  induction xs generalizing i d acc a with
  | nil =>
    simp only [List.length_nil,Nat.add_zero,List.nil_append,klineNormalize.loop]
    split
    · exact Or.inr ⟨acc.reverse,a,d,by simp,by simp⟩
    · exact Or.inl (by simp)
  | cons p ps ih =>
    simp only [List.cons_append,klineNormalize.loop,List.length_cons]
    rw [show i+(ps.length+1) = i+1+ps.length by omega]
    split <;> apply ih
#print axioms loop_snoc

theorem normalize_snoc (cfg : InitIncludePolicy) (xs : List (Bar P)) (b : Bar P) :
    lastEdit (.singleton b xs.length) (klineNormalize cfg xs) (klineNormalize cfg (xs++[b])) := by
  cases xs with
  | nil => exact Or.inl rfl
  | cons a as => simpa [Nat.add_comm,klineNormalize] using loop_snoc 1 cfg.initial [] (.singleton a 0) as b
#print axioms normalize_snoc

def FeatFree (xs : List (FeatureElem P)) := xs.IsChain (fun a b => ¬hasInclusion a.range b.range)
private def stackFree (xs : List (FeatureElem P)) := xs.IsChain (fun a b => ¬hasInclusion b.range a.range)
private theorem push_free (d : Dir) (e : FeatureElem P) (xs : List (FeatureElem P))
    (h : stackFree xs) : stackFree (pushFeature d e xs) := by
  induction xs generalizing e with
  | nil => exact List.isChain_singleton _
  | cons a xs ih =>
    rw [pushFeature]
    split
    · apply ih
      exact h.tail
    · exact List.isChain_cons_cons.mpr ⟨by assumption,h⟩
#print axioms push_free

private theorem fold_free (d : Dir) (xs acc : List (FeatureElem P)) (h : stackFree acc) :
    stackFree (xs.foldl (fun s e => pushFeature d e s) acc) := by
  induction xs generalizing acc with
  | nil => exact h
  | cons a xs ih => exact ih _ (push_free d a acc h)
#print axioms fold_free
theorem std_free (d : Dir) (xs : List (FeatureElem P)) : FeatFree (stdFeatureSeq d xs none) := by
  apply List.isChain_reverse.mpr
  exact fold_free d xs [] .nil
#print axioms std_free

theorem std_split_free (d : Dir) (xs : List (FeatureElem P)) (i : Nat) :
    ∃ l r, stdFeatureSeq d xs (some i) = l ++ r ∧ FeatFree l ∧ FeatFree r :=
  ⟨_,_,rfl,std_free d (xs.takeWhile (·.penSpan.first < i)),std_free d (xs.dropWhile (·.penSpan.first < i))⟩
#print axioms std_split_free

def fi (l h : Nat) (ord : l ≤ h) (i : Nat) : FeatureElem Nat := ⟨⟨l,h,ord⟩,⟨i,i,le_rfl⟩⟩
theorem std_backtracks :
    let a := fi 2 3 (by decide) 0; let b := fi 0 1 (by decide) 1; let c := fi 0 4 (by decide) 2
    ¬(stdFeatureSeq .up [a,b]).dropLast <+: stdFeatureSeq .up [a,b,c] := by decide
#print axioms std_backtracks
theorem split_not_free :
    ¬FeatFree (stdFeatureSeq .up [fi 0 1 (by decide) 0, fi 0 1 (by decide) 1] (some 1)) := by unfold FeatFree; decide
#print axioms split_not_free
end FM33

namespace FM33
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]
theorem normalize_prefix (cfg : InitIncludePolicy) (xs : List (Bar P)) (b : Bar P) :
    (klineNormalize cfg xs).dropLast <+: klineNormalize cfg (xs ++ [b]) := by
  rcases normalize_snoc cfg xs b with h | ⟨pre,a,d,ho,hn⟩
  · rw [h]; exact (List.dropLast_prefix ..).trans (List.prefix_append ..)
  · rw [ho,hn,List.dropLast_concat]; apply List.prefix_append
#print axioms normalize_prefix

theorem backtrack_minimal (d : Dir) (xs : List (FeatureElem P)) (c : FeatureElem P) (h : xs.length ≤ 1) :
    (stdFeatureSeq d xs).dropLast <+: stdFeatureSeq d (xs ++ [c]) := by
  cases xs with
  | nil => exact List.nil_prefix
  | cons a as =>
    cases as with
    | nil => exact List.nil_prefix
    | cons b bs => simp at h
#print axioms backtrack_minimal
end FM33
