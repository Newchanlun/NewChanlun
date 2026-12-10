module

public import ChanLab.Proved.Fin.Pricing.FiniteCallMarket.Tree
import Mathlib.Tactic.FinCases

/-! # 自然价格历史下的条件定价与自融资交易

同一概率在每个节点同时为股票和标准欧式看涨支付定价。`rawHistory` 证明
信息原子与截至当时观测的股票价一一对应；`dynamicNA` 允许基于这些历史选择任意实数
现金、股数和期权张数，并按现价自融资调仓。来源：已审 CallTree.Market、Trading
及其非作者消费件 Independent.rawHistory / dynamicNA。
-/

open ChanLab.Fin.GreeksTwoRows
namespace ChanLab.Fin.FiniteCallMarket

@[expose] public section
noncomputable section

set_option maxRecDepth 10000

def value (live:Time→ℝ) (side:Side→ℝ) (t:Time) (w:Leaf):ℝ:=
 match seen t w with | none=>live t | some j=>side j.2

def stock := value stockR underlying

def call := value actual sideCall

def terminalStock : Leaf→ℝ | none=>stockR 81 | some j=>underlying j.2

def terminalCall (w:Leaf):ℝ:=payoff (terminalStock w)

theorem lastSeen (w:Leaf):seen 81 w=w:=by
 rcases w with _|⟨j,z⟩
 · rfl
 · exact ite_eq_left (show j.val<81 by omega)

theorem lastStock (w:Leaf):stock 81 w=terminalStock w:=by
 unfold stock value;rw [lastSeen];cases w <;> rfl

theorem pathExpiration : actual 81=payoff (stockR 81):=by
 rw [expiry.2.1,expiry.2.2];norm_num [payoff]

theorem lastCall (w:Leaf):call 81 w=payoff (stock 81 w):=by
 rw [lastStock];unfold call value;rw [lastSeen];cases w
 · exact pathExpiration
 · rfl

theorem allStock (t:Time)(w:Leaf):cond t w terminalStock=stock t w:=by
 exact atAllNodes (F:=terminalStock) (live:=stockR) ⟨rfl,stockStep⟩ t w

theorem allCall (t:Time)(w:Leaf):cond t w terminalCall=call t w:=by
 exact atAllNodes (F:=terminalCall) (live:=actual) ⟨pathExpiration,callStep⟩ t w

private theorem flatSum {t:Time}{F:Leaf→ℝ} (h:∀v,seen t v=none→F v=F none):
 spineSum t F=stay^t.val*F none:=by
 have he:atomSum t none F=atomSum t none (fun _=>1)*F none:=by
  simp only [atomSum,show seen t none=none from rfl,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro u _
  by_cases e:seen t u=none
  · simp [e,h u e]
  · simp [e]
 rw [liveAtom (w:=none) rfl,liveAtom (w:=none) rfl,spineEval oneBack] at he
 simpa using he

theorem onePeriod {live:Time→ℝ} {side:Side→ℝ} (t:Pre)
 (m:live t.castSucc=stay*live t.succ+∑z:Side,residual t z*side z) (w:Leaf):
 cond t.castSucc w (value live side t.succ)=value live side t.castSucc w:=by
 unfold cond
 cases e:seen t.castSucc w with
 | none=>
  have flat:∀v,seen t.succ v=none→value live side t.succ v=value live side t.succ none := by
   intro v ev;unfold value;rw [ev];rfl
  rw [liveAtom e,liveAtom e,spineSplit,flatSum flat,spineEval oneBack]
  have atExit (z:Side): value live side t.succ (some (t,z))=side z:=by simp [value,seen]
  simp_rw [atExit]
  change (stay^(t.val+1)*live t.succ+∑z:Side,(stay^t.val*residual t z)*side z)/
     (stay^t.val*1)=value live side t.castSucc w
  have ev:value live side t.castSucc w=live t.castSucc:=by simp [value,e]
  rw [ev,m];simp only [pow_succ,mul_assoc,←Finset.mul_sum,←mul_add,mul_one]
  field_simp [show (0:ℝ)<stay by norm_num [stay]]
 | some p=>
  obtain ⟨j,z⟩:=p
  have earlier:j.val<t.val ∧ w=some (j,z):=by
   rcases w with _|⟨a,b⟩
   · simp [seen] at e
   · simp only [seen] at e;split at e
     · obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Option.some.inj e);exact ⟨by assumption,rfl⟩
     · contradiction
  rw [sideAtom e,sideAtom e]
  have hp:=massPos (some (j,z))
  have es:seen t.succ (some (j,z))=some (j,z):=by exact ite_eq_left (show j.val<t.val+1 by omega)
  simp only [value,es,e,mul_one];field_simp

theorem allMartingales (t:Pre)(w:Leaf):
 cond t.castSucc w (stock t.succ)=stock t.castSucc w ∧
 cond t.castSucc w (call t.succ)=call t.castSucc w := ⟨onePeriod t (stockStep t) w,onePeriod t (callStep t) w⟩

private def update (t : Pre) (prev : Leaf) (s : ℝ) : Leaf :=
  match prev with
  | some p => some p
  | none => if s=0 then some (t,0) else if s=900 then some (t,1) else
            if s=6000 then some (t,2) else none

private theorem updateLive (t : Pre) :
    update t none (stockR t.succ) = none := by
  obtain ⟨a,b,_⟩ := allInputs.1 t.succ
  have lo : (1000:ℝ) ≤ stockR t.succ := by unfold stockR; exact_mod_cast a
  have hi : stockR t.succ ≤ (1706:ℝ) := by unfold stockR; exact_mod_cast b
  simp [update,show stockR t.succ ≠ 0 by linarith, show stockR t.succ ≠ 900 by linarith,
    show stockR t.succ ≠ 6000 by linarith]

private theorem updateSeen (t : Pre) (w : Leaf) :
    seen t.succ w = update t (seen t.castSucc w) (stock t.succ w) := by
  rcases w with _ | ⟨j,z⟩
  · exact (updateLive t).symm
  · by_cases old : j.val < t.val
    · have cur : j ≤ t := Nat.le_of_lt old
      simp [seen,old,cur,update]
    · by_cases now : j=t
      · subst j
        fin_cases z <;> norm_num [stock,value,seen,update,underlying]
      · have ne : j.val ≠ t.val := fun h => now (Fin.ext h)
        have future : ¬ (j ≤ t) := by change ¬ (j.val ≤ t.val); omega
        simpa [stock,value,seen,old,future] using (updateLive t).symm

private theorem truncateSeen {i t : Time} (hit : i≤t) (w : Leaf) :
    seen i (seen t w) = seen i w := by
  rcases w with _ | ⟨j,z⟩
  · rfl
  · by_cases h : j.val<t.val
    · simp [seen,h]
    · have hi : ¬ (j.val < i.val) := fun h' => h (lt_of_lt_of_le h' hit)
      simp [seen,h,hi]

theorem rawHistory (t : Time) (u v : Leaf) :
    seen t u = seen t v ↔ ∀ i : Time, i≤t → stock i u = stock i v := by
  constructor
  · intro h i hi
    have a : seen i u=seen i v := by rw [←truncateSeen hi u,←truncateSeen hi v,h]
    simp only [stock,value,a]
  · induction t using Fin.induction with
    | zero =>
      intro _
      have zero (w:Leaf) : seen 0 w = none := by cases w with
        | none => rfl
        | some p => simp [seen]
      rw [zero,zero]
    | succ t ih =>
      intro h
      have hp:=ih (fun i hi => h i (le_trans hi (Fin.le_of_lt Fin.castSucc_lt_succ)))
      rw [updateSeen t u,updateSeen t v,hp,h t.succ (le_refl _)]

/-- 加上合约本身的已观察报价，不会比股票历史透露更多未来分支信息。 -/
theorem priceHistory (t : Time) (u v : Leaf) :
    seen t u = seen t v ↔ ∀ i : Time, i ≤ t → stock i u = stock i v ∧ call i u = call i v := by
  constructor
  · intro h i hi
    have e : seen i u = seen i v := by rw [←truncateSeen hi u, ←truncateSeen hi v, h]
    exact ⟨(rawHistory t u v).mp h i hi, by simp only [call, value, e]⟩
  · intro h
    exact (rawHistory t u v).mpr (fun i hi => (h i hi).1)

/-- 现金为单位基准、不付息；两风险资产不派息。持仓可为任意实数。 -/
def mark (cash shares calls s c:ℝ):ℝ:=cash+shares*s+calls*c

/-- 当下所选的一份组合须同时覆盖同一信息节点的每个后继，而非随下一笔换持仓。 -/
def SelfFinancing (W:Time→Leaf→ℝ):Prop :=
 ∀ (t:Pre)(w:Leaf),∃ cash shares calls:ℝ,
 W t.castSucc w=mark cash shares calls (stock t.castSucc w) (call t.castSucc w) ∧
 ∀v,seen t.castSucc v=seen t.castSucc w →
 W t.succ v=mark cash shares calls (stock t.succ v) (call t.succ v)

theorem markStep (t:Pre)(k a d:ℝ):
 mark k a d (stockR t.castSucc) (actual t.castSucc)=stay*mark k a d (stockR t.succ) (actual t.succ)+
 ∑z:Side,residual t z*mark k a d (underlying z) (sideCall z):=by
 have terms (z:Side):residual t z*mark k a d (underlying z) (sideCall z)=
   k*residual t z+a*(residual t z*underlying z)+d*(residual t z*sideCall z):=by unfold mark;ring
 rw [stockStep t,callStep t];simp_rw [terms]
 rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum]
 unfold mark
 have weightsum:∑z:Side,residual t z=1-stay:=by linarith [probs t]
 rw [weightsum];ring

theorem constantAfter {W:Time→Leaf→ℝ} (sf:SelfFinancing W) (t:Time)(j:Pre)(z:Side)(ht:j.val<t.val):
 W t (some (j,z))=W 81 (some (j,z)) := by
 have go:∀ t:Time,j.val<t.val → W t (some (j,z))=W 81 (some (j,z)):=by
  apply Fin.reverseInduction
  · intro _;rfl
  · intro i ih h
    change j.val < i.val at h
    let w:Leaf:=some (j,z)
    obtain ⟨k,a,d,h0,hnext⟩:=sf i w
    have h1:=hnext w rfl
    have e0:seen i.castSucc w=some (j,z):=ite_eq_left h
    have e1:seen i.succ w=some (j,z):=ite_eq_left (show j.val < i.val+1 by omega)
    rw [show stock i.castSucc w=underlying z by simp [stock,value,e0],
        show call i.castSucc w=sideCall z by simp [call,value,e0]] at h0
    rw [show stock i.succ w=underlying z by simp [stock,value,e1],
        show call i.succ w=sideCall z by simp [call,value,e1]] at h1
    exact h0.trans (h1.symm.trans (ih (by change j.val < i.val+1;omega)))
 exact go t ht

theorem fairWealth {W:Time→Leaf→ℝ} (sf:SelfFinancing W) : expectation (W 81)=W 0 none:=by
 apply uncondEval (live:=fun i=>W i none)
 refine ⟨rfl,?_⟩
 intro i
 obtain ⟨k,a,d,h0,hn⟩:=sf i none
 have h1:=hn none rfl
 have hz (z:Side):W 81 (some (i,z))=mark k a d (underlying z) (sideCall z):=by
   have n:=hn (some (i,z)) (by simp [seen])
   rw [←constantAfter sf i.succ i z (by simp)]
   simpa [stock,call,value,seen] using n
 change W i.castSucc none=stay*W i.succ none+∑z:Side,residual i z*W 81 (some (i,z))
 rw [h0,h1];simp_rw [hz];exact markStep i k a d

theorem noArbitrage {W:Time→Leaf→ℝ} (sf:SelfFinancing W) (h0:W 0 none=0)
 (nonneg:∀w,W 81 w≥0): ¬∃w,W 81 w>0 := by
 rintro ⟨w,hw⟩
 have hp:0<expectation (W 81):= Finset.sum_pos'
    (fun v _=>mul_nonneg (massPos v).le (nonneg v)) ⟨w,Finset.mem_univ w,mul_pos (massPos w) hw⟩
 rw [fairWealth sf,h0] at hp;exact lt_irrefl _ hp

structure Basket where
  cash : ℝ
  shares : ℝ
  calls : ℝ

def Val (b : Basket) (t:Time) (w:Leaf) := mark b.cash b.shares b.calls (stock t w) (call t w)

theorem dynamicNA (W : Time→Leaf→ℝ) (hold : Pre→Leaf→Basket)
    (known : ∀ t u v, (∀i:Time,i≤t.castSucc → stock i u=stock i v) → hold t u=hold t v)
    (paid : ∀ t w,W t.castSucc w = Val (hold t w) t.castSucc w)
    (held : ∀ t w,W t.succ w = Val (hold t w) t.succ w)
    (zero : W 0 none=0) (nn : ∀w,0≤W 81 w) : ¬∃w,0<W 81 w := by
  apply noArbitrage (h0:=zero) (nonneg:=nn)
  intro t w
  refine ⟨(hold t w).cash,(hold t w).shares,(hold t w).calls,paid t w,?_⟩
  intro v h
  have hv:=known t v w ((rawHistory _ _ _).mp h)
  simpa only [hv,Val] using held t v

/-- 全部股票价等于指定行情这个事件，恰由全程未退出的单叶实现。 -/
theorem followsSpine_iff (w : Leaf) : (∀ t : Time, stock t w = stockR t) ↔ w = none := by
  constructor
  · intro h
    have e := (rawHistory 81 w none).mpr (fun t _ => h t)
    simpa only [lastSeen] using e
  · rintro rfl t
    rfl

/-- 用同一 PMF 在观测到的股票历史内加权；输入可以是任何叶上的终值。 -/
def historyMean (t : Time) (w : Leaf) (F : Leaf → ℝ) : ℝ :=
  (∑ v : Leaf, if (∀ i : Time, i ≤ t → stock i v = stock i w)
    then (treeLaw v).toReal * F v else 0) /
    ∑ v : Leaf, if (∀ i : Time, i ≤ t → stock i v = stock i w)
      then (treeLaw v).toReal else 0

theorem historyMean_eq_cond (t : Time) (w : Leaf) (F : Leaf → ℝ) :
    historyMean t w F = cond t w F := by
  simp only [historyMean, cond, atomSum, rawHistory, treeLawAt, mul_one]

/-- 全树同时为股票终值与到期支付定价；两者使用同一 PMF、同一已观察历史。 -/
theorem pricesFromLaw (t : Time) (w : Leaf) :
    historyMean t w (stock 81) = stock t w ∧
    historyMean t w (fun v => payoff (stock 81 v)) = call t w := by
  simp only [historyMean_eq_cond]
  rw [show stock 81 = terminalStock from funext lastStock]
  exact ⟨allStock t w, allCall t w⟩

end
end
end ChanLab.Fin.FiniteCallMarket
