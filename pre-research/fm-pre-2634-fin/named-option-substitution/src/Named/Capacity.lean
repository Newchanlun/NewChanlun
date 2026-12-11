import Named.Execution

namespace Named
set_option maxRecDepth 10000
open ChanLab.Fin.FiniteCallMarket

variable {n : Nat}

/-- Fin n 是互异的账户键；三列分别相加，不允许内部跨账转让或拿净权利金抵冲成交量。 -/
def load (f : Fin n → Flow) : Flow := ⟨∑ i, (f i).sold, ∑ i, (f i).low, ∑ i, (f i).high⟩

noncomputable section
attribute [local irreducible] lowPx highPx spot

/-- 将外部可成交量分给各账，可留量不用；同一价位各腿按其授权轨迹成交。 -/
def Joint (r : Rule) (t : Pre) (A : Fin n → Account) (d : Flow) : Prop :=
  ∃ quota : Fin n → Flow, Within (load quota) d ∧
    ∀ i, ∃ f, Within f (quota i) ∧ Fill r t (A i) f ∧ Replaces t (A i) f

def cashTest (r : Rule) (t : Pre) (a : Account) : Prop :=
  0 ≤ a.cash ∧ (r = .prepay → 100*(a.shares/100:Nat)*highPx t ≤ a.cash)

private theorem startCash {r t a f} (h : Fill r t a f) : 0 ≤ a.cash := by
  induction h <;> assumption

theorem local_iff (r : Rule) (t : Pre) (a : Account) (d : Flow) :
    (∃ f, Within f d ∧ Fill r t a f ∧ Replaces t a f) ↔
    100 ∣ a.shares ∧ cashTest r t a ∧ Within (order a.shares) d := by
  constructor
  · rintro ⟨f,hd,hf,ht⟩
    obtain ⟨hs,hq,hl⟩ := (exactFlow t a f).mp ht
    have hk : a.shares/100 = f.high := by omega
    have eq : order a.shares = f := by cases f; simp_all [order]
    have hb : 0 ≤ a.cash := startCash hf
    refine ⟨⟨f.high,hq⟩,⟨hb,?_⟩,eq ▸ hd⟩
    rintro rfl
    have bound := prepaid hf
    have e := congrArg ((100*(f.high:ℝ))*·) ((prices t).2.2.2.2)
    rw [hs,hq,hl] at bound
    push_cast at bound
    rw [hk]
    linarith
  · rintro ⟨⟨k,hq⟩,⟨hb,hp⟩,hd⟩
    have hk : a.shares/100 = k := by omega
    refine ⟨order a.shares,hd,?_,(exactFlow ..).mpr ?_⟩
    · simpa only [order,hk] using makeFills r t a k hq hb (by simpa [hk] using hp)
    · exact ⟨rfl,by simp [order,hq],by simp [order]⟩

theorem load_mono {f g : Fin n → Flow} (h : ∀ i, Within (f i) (g i)) :
    Within (load f) (load g) :=
  ⟨Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1),
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2.1),Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2.2)⟩

/-- 逐重对全部可达支等财富，三种盘口必须各自够。反向直接返回目标实量作配额。 -/
theorem joint_iff (r : Rule) (t : Pre) (A : Fin n → Account) (d : Flow) :
    Joint r t A d ↔
    (∀ i, 100 ∣ (A i).shares ∧ cashTest r t (A i)) ∧ Within (load (fun i => order (A i).shares)) d := by
  constructor
  · rintro ⟨cap,hcap,h⟩
    have loc := fun i => (local_iff r t (A i) (cap i)).mp (h i)
    have w := load_mono (fun i => (loc i).2.2)
    exact ⟨fun i => ⟨(loc i).1,(loc i).2.1⟩,
      w.1.trans hcap.1,w.2.1.trans hcap.2.1,w.2.2.trans hcap.2.2⟩
  · rintro ⟨h,hd⟩
    exact ⟨_,hd,fun i => (local_iff ..).mpr ⟨(h i).1,(h i).2,le_refl _,le_refl _,le_refl _⟩⟩

end

instance (f d : Flow) : Decidable (Within f d) := by unfold Within; infer_instance

/-- 对已知有效现金的错峰制度，整个联合判别不需要浮点报价；成功读回逐重的三笔毛量。 -/
def allocation? (shares : Fin n → Nat) (d : Flow) : Option (Fin n → Flow) :=
  if (∀ i, 100 ∣ shares i) ∧ Within (load (fun i => order (shares i))) d then
    some (fun i => order (shares i)) else none

theorem allocation_iff (t : Pre) (A : Fin n → Account) (d : Flow) (h : ∀ i, 0 ≤ (A i).cash) :
    (allocation? (fun i => (A i).shares) d).isSome = true ↔ Joint .covered t A d := by
  rw [joint_iff]
  simp only [allocation?]
  split <;> simp_all [cashTest]
end Named
