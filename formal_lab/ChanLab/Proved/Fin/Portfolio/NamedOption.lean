module

public import ChanLab.Proved.Fin.Portfolio.NamedOption.Execution

/-!
# 200 股的合账能换成期权，分到两本账还能换吗？

在这棵有限树上，全卖 200 股须买四张 450 看涨、卖开两张 900 看涨（每张 100 股）。
若原股分作 50/150 股，就没有逐账的整数解；分作 100/100 股，则两账各须买二卖一。
`joint_iff` 按每重自有资金和外部三侧可成交量判断。`Joint.receipt` 从联合成交见证读回
一重的实量、零剩股、原额现金及到期财富；只知道建仓时两账报价相等，用不上这个入口。

制度假定批内价量固定、配额可自由分配、同到期现金净额交收、不借款或跨账挪用。
H 是该节点 900 看涨的每股报价。若要先买齐再卖开，持 100k 股的账户须另有 100kH
现金；若可同账担保错峰，非负现金即可。这是指定菜单和成交制度下的结论。
-/

namespace ChanLab.Fin.NamedOption

@[expose] public section

set_option maxRecDepth 10000
open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.CallReplication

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

theorem local_iff (r : Rule) (t : Pre) (a : Account) (d : Flow) :
    (∃ f, Within f d ∧ Fill r t a f ∧ Replaces t a f) ↔
    100 ∣ a.shares ∧ cashTest r t a ∧ Within (order a.shares) d := by
  constructor
  · rintro ⟨f,hd,hf,ht⟩
    have hb : 0 ≤ a.cash := by
      clear hd ht
      induction hf <;> assumption
    obtain ⟨hs,hq,hl⟩ := (exactFlow t a f).mp ht
    have hk : a.shares/100 = f.high := by omega
    have eq : order a.shares = f := by cases f; simp_all [order]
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

/-- 逐重对全部可达支等财富，三种盘口必须各自够。反向直接返回目标实量作配额。 -/
theorem joint_iff (r : Rule) (t : Pre) (A : Fin n → Account) (d : Flow) :
    Joint r t A d ↔
    (∀ i, 100 ∣ (A i).shares ∧ cashTest r t (A i)) ∧ Within (load (fun i => order (A i).shares)) d := by
  constructor
  · rintro ⟨cap,hcap,h⟩
    have loc := fun i => (local_iff r t (A i) (cap i)).mp (h i)
    have w : Within (load (fun i => order (A i).shares)) (load cap) :=
      ⟨Finset.sum_le_sum (s := Finset.univ) (fun i _ => (loc i).2.2.1),
       Finset.sum_le_sum (s := Finset.univ) (fun i _ => (loc i).2.2.2.1),
       Finset.sum_le_sum (s := Finset.univ) (fun i _ => (loc i).2.2.2.2)⟩
    exact ⟨fun i => ⟨(loc i).1,(loc i).2.1⟩,
      w.1.trans hcap.1,w.2.1.trans hcap.2.1,w.2.2.trans hcap.2.2⟩
  · rintro ⟨h,hd⟩
    exact ⟨_,hd,fun i => (local_iff ..).mpr ⟨(h i).1,(h i).2,le_refl _,le_refl _,le_refl _⟩⟩

/-- 从全组成交见证中取第 i 重的实际毛量与末账：股已交清，现金回原额，
    每条相容叶上的终值仍是本账的现金加原股市值。 -/
theorem Joint.receipt {r : Rule} {t : Pre} {A : Fin n → Account} {d : Flow}
    (j : Joint r t A d) (i : Fin n) :
    let a := A i
    ∃ f, Fill r t a f ∧ f = order a.shares ∧
      (endBook t a f).shares = 0 ∧ (endBook t a f).cash = a.cash ∧
      ∀ v, seen t.castSucc v = none →
        marked (endBook t a f) 81 v = a.cash + a.shares * terminalStock v := by
  obtain ⟨_, _, per⟩ := j
  obtain ⟨f, _, hf, hr⟩ := per i
  obtain ⟨hs, hq, hl⟩ := (exactFlow ..).mp hr
  have hk : (A i).shares / 100 = f.high := by omega
  have ho : f = order (A i).shares := by cases f; simp_all [order]
  have hc : (endBook t (A i) f).cash = (A i).cash := by
    change balance t (A i) f = (A i).cash
    have e := congrArg ((100*(f.high:ℝ))*·) ((prices t).2.2.2.2)
    simp only [balance, hs, hq, hl, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [e]
  refine ⟨f, hf, ho, by simp [endBook, hs], hc, ?_⟩
  intro v hv
  rw [hr.2 81 v (Fin.le_last _) hv]
  simp [marked, shareBook, ChanLab.Fin.CallReplication.quote, lastStock]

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
end
end ChanLab.Fin.NamedOption
