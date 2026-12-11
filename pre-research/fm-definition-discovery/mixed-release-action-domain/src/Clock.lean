import Review

open Chan.Defs.Order Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Base Chan.Defs.Limits
open Chan.Proofs.CanonicalTower R2.CanonDeep R2.StreamDepth R2.Nested R2.ND
open R2.Delayed R2.Whole R2.WholeDeep R2.LivePair R2.AllDepth R2.Bounded

namespace Mix.Clock
abbrev Path := Nat → ℚ
def left : Path := Case92.two.tape
def right (hedge : Bool) (t : Nat) : ℚ := if hedge then 600-2*left t else 2*left t
def basket (hedge : Bool) (t : Nat) : ℚ := (2*left t + right hedge t)/4

theorem generated : basket false = left ∧ basket true = fun _ => 150 := by
  constructor <;> funext t <;> simp [basket,right] <;> ring

theorem positive (t : Nat) (h : Bool) : 0 < left t ∧ 0 < right h t := by
  obtain ⟨j,eq⟩ := Case92.deck101 t
  change left t = _ at eq
  have b : (j.val:ℚ) < 101 := by exact_mod_cast j.isLt
  cases h <;> simp only [right,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith [Nat.cast_nonneg (α:=ℚ) j.val]

def Snapshot (x : Path) (q : Nat) := ∃ s, current x q 1=some s ∧ OnBooks s 1 0
def Released (x : Path) (q : Nat) := 0 < (readHistory (prefixOf x q) 1).length

theorem issued (q : Nat) : Released (basket false) q ↔ 663≤q := by
  rw [Released,generated.1];exact (Case92.firstTwo q 0).2

theorem everSnap (q : Nat) : (∃ r≤q, Snapshot (basket false) r) ↔ 453≤q := by
  rw [generated.1];exact GPTBound.firstSnapshot Case92.two 1 0 q (by decide)

theorem snap453 : Snapshot (basket false) 453 := by
  obtain ⟨r,le,seen⟩ := (everSnap 453).mpr (by decide)
  have lb := (everSnap r).mp ⟨r,le_rfl,seen⟩
  exact (show r=453 by omega) ▸ seen

theorem actualPrices : left 0 = 100 ∧ left 452 = 182 ∧ left 662 = 149 ∧ left 663 = 152 := by
  decide +kernel

private theorem constFold (s : R2.StreamDepth.State) (p : ℚ) (n i : Nat)
    (hp : s.prev.1 = (point p i).1) (hn : s.first = none) :
    ((obsFrom i (List.replicate n p)).foldl advance s).first = none := by
  induction n generalizing s i with
  | zero => simpa [obsFrom] using hn
  | succ n ih =>
    simp only [List.replicate_succ,obsFrom,List.foldl_cons]
    have no : rangeStep s.prev.1 (point p i).1 = none := by
      rw [hp];simp [rangeStep,Bar.strictUp,Bar.strictDown,point]
    apply ih
    · simp only [advance,no];rfl
    · simp [advance,no,hn]

private theorem constClosed (p : ℚ) (q : Nat) :
    closedTicks (prefixOf (fun _ => p) q) = ⟨[],.nil⟩ := by
  have eq : prefixOf (fun _ => p) q = List.replicate q p := by
    apply List.ext_getElem <;> simp [prefixOf]
  rw [eq]
  cases q with
  | zero => rfl
  | succ n =>
    change closedObs (obsFrom 0 (List.replicate (n+1) p)) = _
    rw [List.replicate_succ,obsFrom,closedObs]
    rw [constFold _ _ _ _ rfl rfl]

private theorem flatBase (q : Nat) :
    run 0 (quoted (fun _ : Nat => (150:ℚ)) q) = empty := by
  let f : Frame := some (Stage.bottom (⟨[],.nil⟩ : AltSeq ℚ))
  have stay : push 0 empty f = empty := by
    apply idle
    have E : offer 0 (Stage.bottom (⟨[],.nil⟩ : AltSeq ℚ)) = [] := by decide +kernel
    rw [E];exact List.nil_prefix
  induction q with
  | zero => change push 0 empty (some (Stage.bottom (closedTicks (prefixOf _ 0)))) = empty
            rw [constClosed];exact stay
  | succ q ih =>
    have sn : quoted (fun _ : Nat => (150:ℚ)) (q+1) = quoted (fun _ => (150:ℚ)) q ++ [f] := by
      simp only [quoted,List.range_succ (n:=q+1),List.map_append,List.map_cons,List.map_nil,constClosed];rfl
    rw [sn,runSnoc,ih];exact stay

theorem hedgeNoEvent (q : Nat) : ¬ Released (basket true) q := by
  rw [Released,generated.2,finiteBook]
  change ¬ 0 < (run 1 (run 0 (quoted _ q)).next).saved.length
  rw [flatBase]; decide +kernel

theorem hedgeNoSnap (q : Nat) : ¬ Snapshot (basket true) q := by
  rw [Snapshot,generated.2]
  change ¬ ∃ s, (run 0 (quoted _ q)).next.getLast?.join = some s ∧ _
  rw [flatBase];simp [empty]

/-- 这里跟的是第一块的首次入档事件；不是将此后每一拍都当作再发一次。 -/
def FirstIssue (x : Path) (q : Nat) := Released x q ∧ ¬ Released x (q-1)
theorem actualIssue (q : Nat) : FirstIssue (basket false) q ↔ q=663 := by
  rw [FirstIssue,issued,issued];omega

theorem commonPrefix {x y : Path} (q : Nat) (same : ∀ j, j<q → x j=y j) :
    (Snapshot x q ↔ Snapshot y q) ∧ (Released x q ↔ Released y q) := by
  have e := R2.AllDepth.causal q same 1
  simp only [Snapshot,Released,current,finiteBook,R2.AllDepth.book,e,and_self,iff_self]

#print axioms commonPrefix
#print axioms actualIssue
#print axioms issued
#print axioms snap453
#print axioms hedgeNoEvent
#print axioms actualPrices
end Mix.Clock
