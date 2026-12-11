import Cross
import Residual
namespace Witness
open Cross Causal
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level
open ChanLab.Tower

/-- 在线端只保存压缩的低层状态和上层余态。n 是这次原拍的时钟。 -/
def tick (n : Nat) (s : Causal.State Q) (st : Residual.State Q) (q : Q) :
    Option (Causal.State Q × Residual.State Q × Option (Residual.Event Q)) := do
  let (row,s') := Causal.step s ⟨q,n⟩
  match row with
  | none => return (s',st,none)
  | some r =>
    let v ← toSeg? (piece r)
    let (st',ev) ← Residual.push st v
    return (s',st',ev)

theorem tick_stream (n : Nat) (c : Corners Q) (st : Residual.State Q) (q : Q) :
    tick n (pack c) st q = (do
      let (row,c') := rawStep c ⟨q,n⟩
      match row with
      | none => return (pack c',st,none)
      | some r =>
        let v ← toSeg? (piece r)
        let (st',ev) ← Residual.push st v
        return (pack c',st',ev)) := by
  unfold tick
  rw [one_step]

def h (v : Q) := feed initial [8,4,8,4,8,4,6,1,8,v,8,2,6,2,6]

def res (t : Tape) : Option (Residual.State Q) := do
  let xs ← alt? t
  return (← Residual.run (Residual.fresh 0) xs.items).1

def coreAndRun (t : Tape) := do
  let xs ← alt? t
  let (s,lo,hi) ← seedRead t
  return (s,lo,hi,extRun xs.items s)

def combined (t : Tape) := (summary t,seedRead t)
def nextBlock : Block := ⟨9,18,true,9,18,1,8,4,6⟩
def live : Residual.State Q :=
  ⟨9,17,some ⟨.up,⟨1,8,by decide⟩,⟨9,17,by decide⟩,4,2⟩,.live 9 ⟨4,6,by decide⟩⟩

set_option maxRecDepth 120000
set_option maxHeartbeats 8000000

theorem same_core :
    combined (h 7) = combined (h 5) ∧ seedRead (h 7) = some (9,4,6) ∧
    book (h 7) = some [first] ∧ (h 7).clock = 19 ∧ (h 5).clock = 19 ∧
    coreAndRun (h 7) = some (9,4,6,3) ∧ coreAndRun (h 5) = some (9,4,6,8) ∧
    res (h 7) = none ∧ res (h 5) = some live := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold combined summary
    apply Prod.ext
    · simp only [Prod.mk.injEq]
      decide +kernel
    · decide +kernel
  all_goals decide +kernel

theorem lower_future (qs : List Q) :
    rawObs (h 7).clock (h 7).corners qs = rawObs (h 5).clock (h 5).corners qs := by
  rw [← packed_obs,← packed_obs]
  have he : (h 7).clock = (h 5).clock ∧ pack (h 7).corners = pack (h 5).corners := by decide +kernel
  rw [he.1,he.2]

theorem split :
    delta (h 7) (push (h 7) 2) = some [] ∧
    delta (h 5) (push (h 5) 2) = some [nextBlock] := by decide +kernel

theorem no_core_factor : ¬ ∃ f : _ → Option (List Block),
    f (combined (h 7)) = delta (h 7) (push (h 7) 2) ∧
    f (combined (h 5)) = delta (h 5) (push (h 5) 2) := by
  rintro ⟨f,ha,hb⟩
  have eq := ha.symm.trans ((congrArg f same_core.1).trans hb)
  rw [split.1,split.2] at eq
  contradiction

def ev : Residual.Event Q := ⟨9,18,⟨.up,⟨1,8,by decide⟩,⟨9,18,by decide⟩,4,6⟩⟩
def emit (n : Nat) (s : Causal.State Q) (st : Residual.State Q) (q : Q) :=
  (tick n s st q).map fun t => t.2.2

/-- 只改块内一处老报价，内部曾发不同的子片，但现在确能共用一个余态。 -/
theorem merge_pair :
    (h 4).closed ≠ (h 5).closed ∧ res (h 4) = some live ∧ res (h 5) = some live ∧
    pack (h 4).corners = pack (h 5).corners ∧ (h 4).clock = (h 5).clock ∧
    delta (h 4) (push (h 4) 2) = some [nextBlock] ∧
    emit 19 (pack (h 4).corners) live 2 = some (some ev) ∧
    emit 19 (pack (h 4).corners) live 6 = some none := by decide +kernel

/-- 真实转点的源价域；四条共端交替的片里不可能连续两次未成核。 -/
def band (a b : Q) : Bar Q := ⟨min a b,max a b,(min_le_left _ _).trans (le_max_left _ _)⟩

private theorem band_seed {a b c : Bar Q} (p : Q)
    (ha : a.lo ≤ p ∧ p ≤ a.hi) (hb : b.lo ≤ p ∧ p ≤ b.hi) (hc : c.lo ≤ p ∧ p ≤ c.hi) :
    (Residual.core3 a b c).isSome = true := by
  have bound : max (max a.lo b.lo) c.lo ≤ min (min a.hi b.hi) c.hi :=
    (max_le (max_le ha.1 hb.1) hc.1).trans (le_min (le_min ha.2 hb.2) hc.2)
  simp [Residual.core3,bound]

theorem seed_by_four {a b c d e : Q}
    (zig : (a < b ∧ c < b ∧ c < d ∧ e < d) ∨ (b < a ∧ b < c ∧ d < c ∧ d < e)) :
    (Residual.core3 (band a b) (band b c) (band c d)).isSome = true ∨
    (Residual.core3 (band b c) (band c d) (band d e)).isSome = true := by
  rcases zig with ⟨ab,cb,cd,ed⟩ | ⟨ba,bc,dc,de⟩
  · by_cases ad : a ≤ d
    · left; apply band_seed (max a c) <;> dsimp [band] <;> grind
    · right; apply band_seed d <;> dsimp [band] <;> grind
  · by_cases da : d ≤ a
    · left; apply band_seed (min a c) <;> dsimp [band] <;> grind
    · right; apply band_seed d <;> dsimp [band] <;> grind

#eval (coreAndRun (h 7),coreAndRun (h 5),combined (h 7) == combined (h 5))
#eval (delta (h 7) (push (h 7) 2),delta (h 5) (push (h 5) 2))
#print axioms Residual.ascend_exact
#print axioms tick_stream
#print axioms lower_future
#print axioms no_core_factor
#print axioms merge_pair
#print axioms seed_by_four
end Witness
