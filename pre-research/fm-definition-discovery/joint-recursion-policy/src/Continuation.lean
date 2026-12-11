import Cut
namespace Joint
open FundFills
abbrev Later := History → Held → ℚ → Pair Command
def advance (old : Held) (p : ℚ) (k : Pair Command) : Held :=
  ⟨old.stock,matchBook p (cap 1 1) ⟨command old.state.fast k.fast,command old.state.slow k.slow⟩⟩
def nextOrder (σ : Later) (h : History) (b : Held) : Option Held := do
  let p ← (h (.single b.stock)).getLast?
  return advance b p (σ h b p)
def play (π : Rule) (σ : Later) (z : Bool) (c : ℚ) :=
  (openedAt π z c).bind (nextOrder σ (history z 1105))
def bothReverse : Later := fun _ _ p => ⟨.reverse p,.reverse p⟩
theorem reverseIsFollow (h : History) (b : Held) : nextOrder bothReverse h b=follow h b := by
  unfold nextOrder follow;cases (h (.single b.stock)).getLast? <;> rfl
def carried (m : Move) (c : ℚ) : Held := ⟨.a,entry m (seed c 100) 142⟩

theorem playActual (π : Rule) (σ : Later) (z : Bool) (c : ℚ) :
    play π σ z c=some (advance (carried (chosen π c) c) (forkPrice z)
      (σ (history z 1105) (carried (chosen π c) c) (forkPrice z))) := by
  simp [play,firstActual,nextOrder,carried,lastQuote z _ 1104,quote2,forkPrice]

-- 任意末端请求。首拍选一项，后拍可选两项，是因为原股已显示两个不同价格。
theorem twoStage (c : ℚ) (G : Bool → Held → Prop) :
    (∃ (π : Rule) (σ : Later), ∀ z, ∃ b, play π σ z c=some b ∧ G z b) ↔
    ∃ m : Move, ∀ z, ∃ k : Pair Command, G z (advance (carried m c) (forkPrice z) k) := by
  constructor
  · rintro ⟨π,σ,all⟩
    refine ⟨chosen π c,fun z=>?_⟩
    obtain ⟨b,eq,g⟩ := all z
    rw [playActual] at eq
    exact ⟨_,(Option.some.inj eq).symm ▸ g⟩
  · rintro ⟨m,all⟩
    obtain ⟨u,hu⟩:=all true;obtain ⟨d,hd⟩:=all false
    let σ : Later := fun _ _ p=>if p=145 then u else d
    refine ⟨fixed m,σ,fun z=>?_⟩
    rw [playActual]
    refine ⟨_,rfl,?_⟩
    change G z (advance (carried m c) (forkPrice z) (if forkPrice z=145 then u else d))
    cases z
    · simpa [forkPrice] using hd
    · simpa [forkPrice] using hu

-- 表示多个未公开的情形时，后续也需在同一观测纤维内共享一项命令。
theorem observableChoice {Ω V A : Type} (obs : Ω → V) (ok : Ω → A → Prop) :
    (∃ σ : V → A, ∀ w, ok w (σ (obs w))) ↔
    ∀ v, ∃ a, ∀ w, obs w=v → ok w a := by
  constructor
  · rintro ⟨σ,h⟩ v;exact ⟨σ v,fun w eq=>eq ▸ h w⟩
  · intro h;choose f hf using h;exact ⟨f,fun w=>hf _ _ rfl⟩

def Sound (b : Held) := Valid b.state.fast.book ∧ Valid b.state.slow.book
theorem advanceSound (b : Held) (p : ℚ) (k : Pair Command) (h : Sound b) :
    Sound (advance b p k) :=
  matchValid _ _ _ (by simpa using h.1) (by simpa using h.2)
theorem continuationInvariant (start : Held) (xs : List (ℚ × Pair Command)) (h : Sound start) :
    let b := xs.foldl (fun a x=>advance a x.1 x.2) start
    b.stock=start.stock ∧ Sound b := by
  induction xs generalizing start with
  | nil=>exact ⟨rfl,h⟩
  | cons x xs ih=>exact ih _ (advanceSound _ _ _ h)
#print axioms twoStage
#print axioms observableChoice
#print axioms continuationInvariant
end Joint
