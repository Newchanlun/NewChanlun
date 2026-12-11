import X46.Prices
namespace X46
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Signal Chan.Defs.Level Chan.Exec R2.TopCase
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
abbrev M := execMachine (P := Int) (cfg rS)
def current (s : M.State) : Reading × Reading :=
  let snap := M.read s
  render (tryTower (cfg rS).rule (cfg rS).dir snap.base snap.cuts)

theorem at_prefix (h : H) : current (M.run h) = (readAt 0 h,readAt 1 h) :=
  by
    rw [← same_views]
    unfold current views execLevelTower?
    rfl

def appendQ (s : M.State) (bar : Bar Int) := M.step s bar
theorem append_actual (h : H) (bar : Bar Int) :
    current (appendQ (M.run h) bar) = (readAt 0 (h++[bar]),readAt 1 (h++[bar])) := by
  apply Eq.trans _ (at_prefix (h++[bar]))
  rw [show M.run (h++[bar]) = appendQ (M.run h) bar by simp [Machine.run,appendQ]]

/-- 观察 (a) 的函数若有，必须来自截至当拍的前缀。只看两种退出条件的首次并集。 -/
def earliest {A : Type} (read : A → Bool) (frames : List A) : Option A := frames.find? read
theorem first_exit_union {A : Type} (a b : A → Bool) (pre rest : List A) (hit : A)
    (notB : ∀ t ∈ pre, b t = false) (nowB : b hit = true) :
    earliest (fun t => a t || b t) (pre ++ hit::rest) =
      match earliest a pre with | some t => some t | none => some hit := by
  induction pre with
  | nil => simp [earliest,nowB]
  | cons x xs ih =>
    have now := notB x (by simp)
    have more : ∀ t ∈ xs, b t = false := fun t h => notB t (by simp [h])
    unfold earliest
    cases ha : a x <;> simp [ha,now,earliest] at ih ⊢
    exact ih more

/-- 若 (a) 须等本层所读回试段之后的下一段在账上可见，则在它尚不存在的任何前缀上，
    不论确认力度的额外细节，(a) 均不能抢先。到同一拍才有该段时，两种理由同价退出。 -/
theorem new_first_for_following (a : Reading → Bool) (pre rest : List Reading) (hit : Reading)
    (need : ∀ r, a r = true → r.following.isSome = true)
    (noLeg : ∀ r ∈ pre, r.following = none)
    (noNew : ∀ r ∈ pre, r.newCenter.isSome = false)
    (hitNew : hit.newCenter.isSome = true) :
    earliest (fun r => a r || r.newCenter.isSome) (pre++hit::rest) = some hit := by
  rw [first_exit_union a (fun r : Reading => r.newCenter.isSome) pre rest hit noNew hitNew]
  have no : earliest a pre = none := by
    unfold earliest
    apply List.find?_eq_none.mpr
    intro r mem yes
    have h := need r yes
    simp [noLeg r mem] at h
  rw [no]

end X46
