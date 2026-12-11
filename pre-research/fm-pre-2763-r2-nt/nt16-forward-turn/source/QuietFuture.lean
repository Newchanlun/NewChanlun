import ForwardModal
import Chan.Proofs.RealEndpoints
namespace Forward
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Limits
open Chan.Proofs.RealEndpoints ChanLab.Signal ChanLab.Tower Reversal RawCover
set_option maxRecDepth 200000

private theorem doneVal (p c : Cell ℚ) (f dir : Option Dir) (rev : List (Cell ℚ)) :
    finished (priceRuns.walk p c f dir rev []) = (f.map (fun d => al d rev.reverse)).getD [] := by
  cases f <;> simp [finished,priceRuns.walk,alDrop]
private theorem flatWalk (ys : List (Cell ℚ)) (p c : Cell ℚ) (f dir : Option Dir) (rev : List (Cell ℚ))
    (h : ∀ y ∈ ys, y.1 = p.1) :
    finished (priceRuns.walk p c f dir rev ys) = (f.map (fun d => al d rev.reverse)).getD [] := by
  induction ys generalizing p c with
  | nil => exact doneVal _ _ _ _ _
  | cons y ys ih =>
    have hy := h y List.mem_cons_self
    have quiet : rangeStep p.1 y.1 = none := by simp [rangeStep,hy,Bar.strictUp,Bar.strictDown]
    simp only [priceRuns.walk,quiet]
    exact ih _ _ (fun q hq => (h q (List.mem_cons_of_mem _ hq)).trans hy.symm)
private theorem afterLast (xs : List (Cell ℚ)) (last : Cell ℚ) (ys : List (Cell ℚ))
    (h : ∀ y ∈ ys, y.1 = last.1) (p c : Cell ℚ) (f dir : Option Dir) (rev : List (Cell ℚ)) :
    finished (priceRuns.walk p c f dir rev (xs ++ last :: ys)) =
      finished (priceRuns.walk p c f dir rev (xs ++ [last])) := by
  induction xs generalizing p c f dir rev with
  | nil =>
    simp only [List.nil_append]
    conv_lhs => rw [priceRuns.walk]
    conv_rhs => rw [priceRuns.walk]
    split <;> (try split) <;> rw [doneVal] <;> exact flatWalk _ _ _ _ _ _ h
  | cons q qs ih =>
    simp only [List.cons_append,priceRuns.walk]
    split <;> (try split) <;> apply ih
private theorem consRuns (a : Cell ℚ) (s : List (Cell ℚ)) :
    (priceRuns (a :: s)).items.dropLast = finished (priceRuns.walk a a none none [] s) := by
  simp only [priceRuns]; cases h : priceRuns.walk a a none none [] s with
  | mk f rest => cases f <;> rfl
theorem quietRuns (xs : List (Cell ℚ)) (last : Cell ℚ) (ys : List (Cell ℚ))
    (h : ∀ y ∈ ys, y.1 = last.1) :
    (priceRuns (xs ++ last :: ys)).items.dropLast = (priceRuns (xs ++ [last])).items.dropLast := by
  cases xs with
  | nil => simpa only [List.nil_append,consRuns,doneVal] using flatWalk ys last last none none [] h
  | cons q qs => simpa only [List.cons_append,consRuns] using afterLast qs last ys h q q none none []

def cells (ps : List ℚ) (start : Nat) := (ps.zipIdx start).map fun (v,i) => cell (⟨i,v⟩ : Tick ℚ)
theorem cellsAppend (ps qs : List ℚ) (start : Nat) :
    cells (ps ++ qs) start = cells ps start ++ cells qs (start + ps.length) := by
  simp [cells,List.zipIdx_append]
theorem freeze (ps : List ℚ) (last : ℚ) (k : Nat) :
    extract ((ps ++ [last]) ++ List.replicate k last) = extract (ps ++ [last]) := by
  have ext {a b : AltSeq ℚ} (h : a.items = b.items) : a = b := by cases a; cases b; cases h; rfl
  apply ext
  change (priceRuns (((stamps _).map cell))).items.dropLast = (priceRuns (((stamps _).map cell))).items.dropLast
  have cv (v : List ℚ) : (stamps v).map cell = cells v 0 := by simp [stamps,cells,Function.comp_def]
  simp only [cv,List.append_assoc,cellsAppend,List.singleton_append,Nat.zero_add]
  change (priceRuns (cells ps 0 ++ cell ⟨ps.length,last⟩ :: cells (List.replicate k last) (ps.length+1))).items.dropLast =
    (priceRuns (cells ps 0 ++ [cell ⟨ps.length,last⟩])).items.dropLast
  apply quietRuns
  intro y hy
  obtain ⟨⟨v,i⟩,hm,rfl⟩ := List.mem_map.mp hy
  have hv : v ∈ List.replicate k last := by
    simpa using (List.mem_map_of_mem (f:=Prod.fst) hm)
  have eq : v = last := (List.mem_replicate.mp hv).2
  simp [eq,cell]

def stopped (ps : List ℚ) (v : ℚ) := extendWith (ps ++ [v]) (fun _ => v)
theorem stoppedBase (ps : List ℚ) (v : ℚ) (n : Nat) (hn : ps.length+1 ≤ n) :
    extract (prefixOf (stopped ps v) n) = extract (ps ++ [v]) := by
  have eq : prefixOf (stopped ps v) n = (ps ++ [v]) ++ List.replicate (n-(ps.length+1)) v := by
    apply List.ext_getElem
    · simp [prefixOf]; omega
    · intro i hi hj
      by_cases h : i < (ps ++ [v]).length
      · rw [List.getElem_append_left h]; simp [prefixOf,stopped,extendWith,List.getElem?_eq_getElem h]
      · rw [List.getElem_append_right (by omega)]; simp [prefixOf,stopped,extendWith,List.getElem?_eq_none (by omega : (ps ++ [v]).length ≤ i)]
  rw [eq,freeze]

/-- 不管读数检查多少层，在全后市上“将来某次能读到”若含当拍，等价于现在就能读到。
    条件：谓词只读已封基底，路径允许保持末笔价格。 -/
theorem allEventuallyIffNow (ps : List ℚ) (v : ℚ) (Q : AltSeq ℚ → Prop) :
    (∀ x, Compatible x (ps ++ [v]) → ∃ n ≥ ps.length+1, Q (extract (prefixOf x n))) ↔ Q (extract (ps ++ [v])) := by
  constructor
  · intro all
    obtain ⟨n,hn,ok⟩ := all (stopped ps v) (fullCylinder _ _)
    rwa [stoppedBase ps v n hn] at ok
  · intro now x hx
    refine ⟨(ps ++ [v]).length,by simp,?_⟩
    rwa [show prefixOf x (ps ++ [v]).length = ps ++ [v] from hx]

theorem rawBound {b' : AltSeq ℚ} {w : LevelTower R dir b'} {m k e : Nat} (h : rawAt w m k = some e) : e ≤ b'.items.length := by
  unfold rawAt at h
  cases ht : w.stages? with
  | none => simp [ht] at h
  | some pair =>
    obtain ⟨ls,top⟩ := pair
    simp only [ht,Option.bind_some] at h
    split at h
    · simp only [Option.bind_some] at h
      exact (tower_allStages_base_endpoints w ht top (by simp)).choose_spec.2.1 e (List.mem_of_getElem? h)
    · cases hi : ls[m]? with
      | none => simp [hi] at h
      | some q =>
        simp only [hi,Option.bind_some] at h
        exact (tower_allStages_base_endpoints w ht q.1 (List.mem_append_left _ (List.mem_map_of_mem (f:=Prod.fst) (List.mem_of_getElem? hi)))).choose_spec.2.1 e (List.mem_of_getElem? h)

theorem interior {b' : AltSeq ℚ} {m p : Nat} (h : TurnAt b' m p) : p < b'.items.length := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,e,he,_,hlt⟩ := h
  exact lt_of_lt_of_le hlt (rawBound he)

def before := history.take 72
theorem earlyPrefix : before ++ [16] = history.take 73 ∧ before.length = 72 ∧ (extract (before ++ [16])).items.length = 71 := by decide +kernel

theorem twoFutures :
    Compatible (stopped before 16) (before ++ [16]) ∧
    (∀ n ≥ 73, ∀ m, ¬ TurnAt (extract (prefixOf (stopped before 16) n)) m 71) ∧
    (∃ y, Compatible y (before ++ [16]) ∧ TurnAt (extract (prefixOf y 143)) 1 71) := by
  refine ⟨fullCylinder _ _,?_,?_⟩
  · intro n hn m ht
    rw [stoppedBase before 16 n (by simpa [earlyPrefix.2.1] using hn)] at ht
    have h := interior ht; rw [earlyPrefix.2.2] at h; omega
  · let y := extendWith history (fun _ => 32)
    have hy : Compatible y history := fullCylinder _ _
    refine ⟨y,?_,(uniform hy 143 le_rfl).1⟩
    rw [earlyPrefix.1]
    apply List.ext_getElem
    · simp [prefixOf]
    · intro i hi hi'
      have iLt : i < history.length := by simp at hi'; omega
      simp [prefixOf,y,extendWith,iLt]

#print axioms allEventuallyIffNow
#print axioms twoFutures
end Forward
