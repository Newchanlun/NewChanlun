import LPConsumer

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Limits Chan.Proofs.CanonicalTower
open R2.CanonDeep R2.StreamDepth R2.Nested R2.ND R2.Delayed R2.Whole R2.WholeDeep R2.LivePair
namespace R2.AllDepth

abbrev S := Stage ℚ
abbrev Frame := Option S

/-- 本层候选表存的是本层段坐标；在原始段轴上粗化时才作第二次映射。 -/
def offer (k : Nat) (s : S) : Table :=
  let ms := R2.Whole.marks rule k s.items
  (((publishAt s k (ms.length-3)).map (List.map (fun j=>ms[j]!))).map
    (fun p=>Scratch.WF1M9RevLive.pairs (0::p))).getD []

def liftPrefix (s : S) (a : Table) : Frame := do
  let raw ← (0::a.map Prod.snd).mapM (fun j=>s.raw[j]?)
  return (← s.ascend .firstSegment raw).2

structure State where
  saved : Table
  next : List Frame

def empty : State := ⟨[], []⟩

/-- 一个输入事件。若一次新增多块，逐份前缀升层；失败升层产生 none，不补用快照。 -/
def push (k : Nat) (z : State) : Frame → State
  | none => z
  | some s =>
    let a := advanceTable z.saved (offer k s)
    let delta := (List.range (a.length-z.saved.length)).map
      (fun i => liftPrefix s (a.take (z.saved.length+i+1)))
    ⟨a,z.next++delta⟩

def run (k : Nat) (xs : List Frame) : State := xs.foldl (push k) empty

theorem runSnoc (k : Nat) (xs : List Frame) (f : Frame) :
    run k (xs++[f])=push k (run k xs) f := by simp [run]

theorem pushExt (k : Nat) (z : State) (f : Frame) :
    z.saved <+: (push k z f).saved ∧ z.next <+: (push k z f).next := by
  cases f with
  | none => exact ⟨List.prefix_refl _, List.prefix_refl _⟩
  | some s => exact ⟨advanceMono _ _, List.prefix_append _ _⟩

theorem runExt (k : Nat) {xs ys : List Frame} (pre : xs <+: ys) :
    (run k xs).saved <+: (run k ys).saved ∧ (run k xs).next <+: (run k ys).next := by
  obtain ⟨t,rfl⟩ := pre
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t a ih =>
    rw [←List.append_assoc,runSnoc]
    exact ⟨ih.1.trans (pushExt ..).1,ih.2.trans (pushExt ..).2⟩

theorem idle (k : Nat) (z : State) (s : S) (sub : offer k s <+: z.saved) :
    push k z (some s) = z := by
  have eq : advanceTable z.saved (offer k s) = z.saved := by
    unfold advanceTable
    split
    · rename_i p; exact sub.eq_of_length_le p.length_le
    · rfl
  simp [push,eq]

def quoted (x : Nat→ℚ) (q : Nat) : List Frame :=
  (List.range (q+1)).map (fun j=>some (Stage.bottom (closedTicks (prefixOf x j))))

def inputs (x : Nat→ℚ) (q : Nat) : Nat → List Frame
  | 0 => quoted x q
  | k+1 => (run k (inputs x q k)).next

def book (x : Nat→ℚ) (q k : Nat) := (run k (inputs x q k)).saved

/-- 允许的实行情启动：只读到 q 为止。 -/
theorem causal {x y : Nat→ℚ} (q : Nat) (same : ∀ j, j<q → x j=y j) :
    ∀ k, inputs x q k=inputs y q k := by
  intro k; induction k with
  | zero =>
    unfold inputs quoted
    apply List.map_congr_left
    intro j hj
    have fit := List.mem_range.mp hj
    have eq : prefixOf x j=prefixOf y j := by
      apply List.ext_getElem (by simp [prefixOf])
      intro i hi _
      simp [prefixOf] at hi ⊢
      exact same _ (by omega)
    rw [eq]
  | succ k ih => simp only [inputs,ih]

theorem growing (x : Nat→ℚ) {p q : Nat} (le : p≤q) :
    ∀ k, inputs x p k <+: inputs x q k := by
  intro k; induction k with
  | zero =>
    change quoted x p <+: quoted x q
    induction q,le using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ n hn ih =>
      have eq : quoted x (n+1)=quoted x n++[some (Stage.bottom (closedTicks (prefixOf x (n+1))))] := by
        simp [quoted,List.range_succ]
      rw [eq]; exact ih.trans (List.prefix_append _ _)
  | succ k ih => exact (runExt _ ih).2

theorem baseAgrees (x : Nat→ℚ) (q : Nat) : book x q 0 = archive (prefixOf x q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have step : quoted x (q+1)=quoted x q++[some (Stage.bottom (closedTicks (prefixOf x (q+1))))] := by
      simp [quoted,List.range_succ]
    change (run 0 (quoted x (q+1))).saved=_
    rw [step,runSnoc]
    change advanceTable (book x q 0) (offered (prefixOf x (q+1)))=_
    rw [ih,show prefixOf x (q+1)=prefixOf x q++[x q] from vl_end q x,archiveSnoc]

end R2.AllDepth
