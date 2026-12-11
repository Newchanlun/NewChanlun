module

public import Chan.Defs.Base.Pen

/-! 二叉报价查询：按原顺序重建问题与停止位置，再按目标带核对每一项真值。 -/

@[expose] public section

namespace ChanLab.Base.QueryCertificate
inductive Prog (Q A : Type) where
  | out (x : A)
  | ask (q : Q) (next : Bool → Prog Q A)

namespace Prog
variable {Q A B : Type}
def bind (p : Prog Q A) (k : A → Prog Q B) : Prog Q B :=
  match p with
  | .out x => k x
  | .ask q f => .ask q (fun b => (f b).bind k)

instance : Monad (Prog Q) where
  pure := .out
  bind := bind

def run (o : Q → Bool) : Prog Q A → A
  | .out x => x
  | .ask q f => run o (f (o q))

@[simp] theorem run_pure (o : Q → Bool) (a : A) : run o (pure a) = a := rfl
@[simp] theorem run_bind (o : Q → Bool) (p : Prog Q A) (f : A → Prog Q B) :
    run o (p >>= f) = run o (f (run o p)) := by
  induction p with
  | out => rfl
  | ask q next ih => exact ih (o q)

def read (q : Q) : Prog Q Bool := .ask q .out
@[simp] theorem run_read (o : Q → Bool) (q : Q) : run o (read q) = o q := rfl

abbrev Log (Q : Type) := List (Q × Bool)
def record (o : Q → Bool) : Prog Q A → Log Q
  | .out _ => []
  | .ask q f => (q, o q) :: record o (f (o q))

/-- 消费不可信回执：每次核对重建的问题，终点不接受剩余条目。 -/
def replay [DecidableEq Q] : Prog Q A → Log Q → Option A
  | .out x, [] => some x
  | .ask q f, (q',b)::t => if q = q' then replay (f b) t else none
  | _, _ => none

/-- 独立地把所有声称的答案对到目标价格。 -/
def holds (o : Q → Bool) (l : Log Q) : Bool := l.all fun (q,b) => o q == b

/-- 完整回执的可执行消费者。 -/
def verify [DecidableEq Q] (o : Q → Bool) (p : Prog Q A) (l : Log Q) : Option A :=
  if holds o l then replay p l else none

theorem canonical [DecidableEq Q] (o : Q → Bool) (p : Prog Q A) :
    holds o (record o p) = true ∧ replay p (record o p) = some (run o p) := by
  induction p with
  | out => exact ⟨rfl,rfl⟩
  | ask q next ih =>
    obtain ⟨ht,hr⟩ := ih (o q)
    exact ⟨by simpa [record,holds] using ht, by simpa [record,replay,run] using hr⟩

theorem verify_iff [DecidableEq Q] (o : Q → Bool) (p : Prog Q A) (l : Log Q) (a : A) :
    verify o p l = some a ↔ l = record o p ∧ a = run o p := by
  have exact_replay [DecidableEq Q] (o : Q → Bool) (p : Prog Q A)
      (l : Log Q) (a : A) (hl : holds o l = true) (hr : replay p l = some a) :
      l = record o p ∧ a = run o p := by
    induction p generalizing l with
    | out x =>
      cases l <;> simp_all [record, replay, run]
    | ask q f ih =>
      rcases l with _ | ⟨⟨q',b⟩,t⟩
      · simp [replay] at hr
      by_cases he : q = q'
      · subst q'
        simp only [holds, List.all_cons, Bool.and_eq_true, beq_iff_eq] at hl
        obtain ⟨rfl, ht⟩ := hl
        obtain ⟨rfl,ha⟩ := ih (o q) t ht (by simpa [replay] using hr)
        exact ⟨rfl,ha⟩
      · simp [replay, he] at hr
  constructor
  · intro h; unfold verify at h
    split at h
    · exact exact_replay _ _ _ _ (by assumption) h
    · contradiction
  · rintro ⟨rfl,rfl⟩
    obtain ⟨ht,hr⟩ := canonical o p
    simp [verify,ht,hr]

/-- 只核对原带实际提过的问题是走同一条查询路径的充要条件。 -/
theorem same_path_iff [DecidableEq Q] (o o' : Q → Bool) (p : Prog Q A) :
    holds o' (record o p) = true ↔ record o p = record o' p := by
  constructor
  · intro h
    exact ((verify_iff o' p (record o p) (run o p)).mp (by simpa [verify,h] using (canonical o p).2)).1
  · intro e; rw [e]; exact (canonical o' p).1

theorem transfer [DecidableEq Q] (o o' : Q → Bool) (p : Prog Q A)
    (h : holds o' (record o p) = true) : run o p = run o' p :=
  ((verify_iff o' p (record o p) (run o p)).mp (by simpa [verify,h] using (canonical o p).2)).2
end Prog

end ChanLab.Base.QueryCertificate
