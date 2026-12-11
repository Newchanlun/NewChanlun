import ChanLab.Proved.Fin.Pricing.CallReplication

/-! 在原树任一未吸收节点，三条当期可达的退出支已经识别整份静态账。 -/
namespace Named
set_option maxRecDepth 10000
open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.CallReplication ChanLab.Fin.GreeksTwoRows ChanLab.Tower
noncomputable section

/-- 两条腿都以带符号的张数计；每张对应 100 股。 -/
def optionBook (cash low high : ℝ) : Book :=
  ⟨cash,0,[⟨450,by norm_num,low,100,by norm_num⟩,⟨900,by norm_num,high,100,by norm_num⟩]⟩

/-- 从本节点起，逐时逐条相容历史比较账面财富。 -/
def Tracks (t : Pre) (new old : Book) : Prop :=
  ∀ u v, t.castSucc ≤ u → seen t.castSucc v = none → marked new u v = marked old u v

private theorem exitEq {t : Pre} {new old : Book} (h : Tracks t new old) (z : Side) :
    finalAt new (underlying z) = finalAt old (underlying z) := by
  have hw := h t.succ (some (t,z)) (Fin.le_of_lt Fin.castSucc_lt_succ) (by simp [seen])
  have hs : seen t.succ (some (t,z)) = some (t,z) := by simp [seen]
  rwa [frozenBook new hs,frozenBook old hs] at hw

private theorem identifyExits (c x y b q : ℝ)
    (e : ∀ z : Side, finalAt (optionBook c x y) (underlying z) =
                     finalAt (shareBook b q) (underlying z)) :
    c = b ∧ 100*x = 2*q ∧ 100*y = -q := by
  have h0 := e 0
  have h9 := e 1
  have h6 := e 2
  norm_num [finalAt,optionBook,shareBook,payout,legPay,qty,callIntrinsic,underlying] at h0 h9 h6
  exact ⟨h0,by linarith,by linarith⟩

/-- 非配方试错：菜单内任意实数净仓（两腿可任意取符号）都被三支唯一识别。 -/
theorem identify (t : Pre) (c x y b q : ℝ) :
    Tracks t (optionBook c x y) (shareBook b q) ↔
      c = b ∧ 100*x = 2*q ∧ 100*y = -q := by
  constructor
  · intro h
    exact identifyExits _ _ _ _ _ (exitEq h)
  · rintro ⟨rfl,hx,hy⟩ u v _ _
    simp only [marked,optionBook,shareBook,ChanLab.Fin.CallReplication.quote,qty,zero_mul,add_zero]
    rw [mul_comm x 100,mul_comm y 100,hx,hy,← syntheticStock u v]
    ring

/-- 即使只验到期、容许首跳后按父市场自融资改仓，能从该首仓补救当且仅当
    原样持有就能跟踪。即时吸收支没有此后改仓生利的机会。 -/
theorem noLaterRescue (t : Pre) (c x y b q : ℝ) :
    (∃ W, CanTrade W ∧ Funds W t none (optionBook c x y) ∧
        ∀ v, seen t.castSucc v = none → W 81 v = marked (shareBook b q) 81 v) ↔
      Tracks t (optionBook c x y) (shareBook b q) := by
  constructor
  · rintro ⟨W,sf,hf,ht⟩
    apply (identify ..).mpr
    apply identifyExits
    intro z
    exact (immediateExit sf t hf z).symm.trans ((ht (some (t,z)) (by simp [seen])).trans
      (frozenBook _ (lastSeen (some (t,z)))))
  · intro h
    exact ⟨_,staticTrade _,staticFunds _ _ _,fun v hv => h 81 v (Fin.le_last _) hv⟩

theorem escrowCovers (s : ℝ) :
    callIntrinsic (900:ℝ) s ≤ callIntrinsic 450 s :=
  max_le_max (by linarith) le_rfl

def spot (t : Pre) := stock t.castSucc none
def lowPx (t : Pre) := price 450 t.castSucc none
def highPx (t : Pre) := price 900 t.castSucc none

private theorem priceBounds {s l h : ℝ} (pos : 0 < h) (bound : h ≤ s) (e : 2*l-h=s) :
    0 < h ∧ h ≤ s ∧ 0 ≤ l ∧ l ≤ s ∧ 2*l-h=s := by
  exact ⟨pos,bound,by linarith,by linarith,e⟩

theorem prices (t : Pre) : 0 < highPx t ∧ highPx t ≤ spot t ∧
    0 ≤ lowPx t ∧ lowPx t ≤ spot t ∧ 2*lowPx t-highPx t=spot t := by
  have e : highPx t = actual t.castSucc := sameContract _ _
  apply priceBounds (s := spot t) (h := highPx t) (l := lowPx t) (e := syntheticStock t.castSucc none)
  · rw [e]
    have hs := (pathCap t.castSucc).1
    exact lt_of_lt_of_le (show 0 < stockR t.castSucc-900 by linarith only [hs])
      (le_trans (le_max_left _ _) (marketBounds t.castSucc).1)
  · rw [e]
    exact (marketBounds t.castSucc).2
end
end Named
