import FeedbackShape
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower ChanLab.Signal
open R2.Directional
namespace R2.Feedback
variable {P : Type _} [LinearOrder P]

/-- 阶段的原始坐标表必须也保前缀。任意给两个同价格阶段而换掉 raw 不足以保住身份。 -/
theorem feed_mono (p : CenterPolicy) (k : Nat) {s t u : Stage P} {n m : Nat}
    (gs : Good n s) (gt : Good m t) (hi : s.items <+: t.items) (hr : s.raw <+: t.raw)
    (produced : feed p k s = some u) :
    ∃ v, feed p k t = some v ∧ Good n u ∧ Good m v ∧ u.items <+: v.items ∧ u.raw <+: v.raw := by
  have hc := local_mono p k hi
  have sx := shape p k s;have sy := shape p k t
  cases e : localEnds p k s with
  | nil => simp [feed,e,project,Stage.ascend] at produced
  | cons j js =>
    rw [e] at hc sx
    obtain ⟨tail,hl⟩ := hc
    rw [←hl] at sy
    obtain ⟨b,c,as',at',gu,gv,bi,br⟩ :=
      ascend_prefix .firstSegment gs gt hi hr (List.prefix_append js tail)
        sx.1 sx.2.1 sy.1 sy.2.1
    simp only [feed,e,project,as',Option.map_some,Option.some.injEq] at produced
    subst u
    exact ⟨_,by simp only [feed,←hl,List.cons_append,project,at',Option.map_some],gu,gv,bi,br⟩

theorem travel_mono (p : CenterPolicy) (d k : Nat) {s t u : Stage P} {n m : Nat}
    (gs : Good n s) (gt : Good m t) (hi : s.items <+: t.items) (hr : s.raw <+: t.raw)
    (ran : travel p k s d = some u) :
    ∃ v, travel p k t d = some v ∧ Good n u ∧ Good m v ∧ u.items <+: v.items ∧ u.raw <+: v.raw := by
  induction d generalizing k s t with
  | zero =>
    simp only [travel,Option.some.injEq] at ran;subst u
    exact ⟨t,rfl,gs,gt,hi,hr⟩
  | succ d ih =>
    cases f : feed p k s with
    | none => simp [travel,f] at ran
    | some s' =>
      obtain ⟨t',g,gx,gy,si,sr⟩ := feed_mono p k gs gt hi hr f
      simp only [travel,f,Option.bind_some] at ran
      obtain ⟨v,ev,vu,vv,vi,vr⟩ := ih (k+1) gx gy si sr ran
      exact ⟨v,by simp [travel,g,ev],vu,vv,vi,vr⟩

/-- 从真实基底到任意已产出的有限层；旧输入的活跃尾无需在新输入仍是活跃尾。 -/
theorem base_mono (p : CenterPolicy) (d : Nat) {a b : AltSeq P} {u : Stage P} (pre : a.items <+: b.items)
    (ran : travel p 0 (Stage.bottom a) d = some u) :
    ∃ v, travel p 0 (Stage.bottom b) d = some v ∧
      Good a.items.length u ∧ Good b.items.length v ∧ u.items <+: v.items ∧ u.raw <+: v.raw :=
  travel_mono p d 0 (good_bottom a) (good_bottom b) pre (bottom_raw_prefix pre) ran

#print axioms feed_mono
#print axioms base_mono
end R2.Feedback
