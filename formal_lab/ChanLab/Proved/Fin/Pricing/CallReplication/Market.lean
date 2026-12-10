module

public import ChanLab.Proved.Fin.Pricing.FiniteCallMarket.Market
public import ChanLab.Proved.Tower.OptionCallReplacement
import Mathlib.Tactic.FinCases

/-! # 按同一价格历史给有限期权组合估值

所有执行价沿用有限市场的同一份全支撑概率，支付为正式的 `callIntrinsic`。
`Funds` 约束现在购入、并持过下一次变价的一份组合；`fundsOfPredictable` 可直接接收
按已见行情选仓的策略。来源：#2761 / #2634 已审 CallReplication.Pricing、Static、Dynamic、Fair、Signed。
-/

namespace ChanLab.Fin.CallReplication

open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.GreeksTwoRows ChanLab.Tower

@[expose] public section
noncomputable section

set_option maxRecDepth 10000

def terminal (k:ℝ) (w:Leaf):ℝ:=callIntrinsic k (terminalStock w)

def price (k:ℝ) (t:Time) (w:Leaf):ℝ:=historyMean t w (terminal k)

/-- 行权价 900 的报价逐节点就是原市场的看涨。 -/
theorem sameContract (t : Time) (w : Leaf) : price 900 t w = call t w := by
  rw [price, historyMean_eq_cond]; exact allCall t w

theorem stockNonneg (w:Leaf) : 0≤terminalStock w:=by
 rcases w with _|⟨_,z⟩
 · change 0≤stockR 81;rw [expiry.2.1];norm_num
 · fin_cases z <;> norm_num [terminalStock,underlying]

theorem condSide {t:Time}{w:Leaf}{j:Pre}{z:Side} (h:seen t w=some (j,z)) (F:Leaf→ℝ):
 cond t w F=F (some (j,z)):=by
 unfold FiniteCallMarket.cond;rw [sideAtom h,sideAtom h];have hp:=massPos (some (j,z));field_simp

theorem spineQuote (F:Leaf→ℝ)(t:Time):spineSum t F=stay^t.val*cond t none F:=by
 unfold FiniteCallMarket.cond;rw [liveAtom (w:=none) rfl,spineMass]
 have h:0<stay^t.val:=pow_pos (by norm_num [stay]) _;field_simp

theorem allBackward (F:Leaf→ℝ):Backward F (fun t=>cond t none F):=by
 constructor
 · have q:=spineQuote F (81:Time);rw [spineLast] at q
   change stay^81*F none=stay^81*cond 81 none F at q
   exact (mul_left_cancel₀ (pow_pos (by norm_num [stay]) 81).ne' q).symm
 · intro t
   have q:=spineSplit t F;rw [spineQuote,spineQuote] at q
   change stay^t.val*cond t.castSucc none F=stay^(t.val+1)*cond t.succ none F+
      ∑ z:Side,(stay^t.val*residual t z)*F (some (t,z)) at q
   simp only [pow_succ,mul_assoc,←Finset.mul_sum,←mul_add] at q
   exact mul_left_cancel₀ (pow_pos (by norm_num [stay]) t.val).ne' q

theorem priceValue (k:ℝ) :
 price k=value (fun t=>cond t none (terminal k)) (fun z=>callIntrinsic k (underlying z)) := by
 funext t w;rw [price,historyMean_eq_cond,atAllNodes (allBackward _)];rfl

theorem priceMartingale (k:ℝ) (t:Pre)(w:Leaf):
 cond t.castSucc w (price k t.succ)=price k t.castSucc w:=by
 rw [priceValue]
 exact onePeriod t ((allBackward (terminal k)).2 t) w

theorem priceExpires (k:ℝ)(w:Leaf):price k 81 w=terminal k w:=by
 rw [price,historyMean_eq_cond,atAllNodes (allBackward _),lastSeen];cases w
 · exact (allBackward _).1
 · rfl

theorem atomPositive (t:Time)(w:Leaf):0<atomSum t w (fun _=>1):=by
 cases h:seen t w with
 | none=>rw [liveAtom h,spineEval oneBack,mul_one];exact pow_pos (by norm_num [stay]) _
 | some p=>obtain ⟨j,z⟩:=p;rw [sideAtom h,mul_one];exact massPos _

theorem condMono (t:Time)(w:Leaf){F G:Leaf→ℝ} (h:∀v,F v≤G v):cond t w F≤cond t w G:=by
 apply div_le_div_of_nonneg_right _ (atomPositive _ _).le
 apply Finset.sum_le_sum;intro v _;split
 · exact mul_le_mul_of_nonneg_left (h v) (massPos v).le
 · rfl

theorem atomLinear (t:Time)(w:Leaf)(F G:Leaf→ℝ)(a b:ℝ):
 atomSum t w (fun v=>a*F v+b*G v)=a*atomSum t w F+b*atomSum t w G:=by
 unfold atomSum
 rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl;intro v _;split <;> ring

theorem condLinear (t:Time)(w:Leaf)(F G:Leaf→ℝ)(a b:ℝ):
 cond t w (fun v=>a*F v+b*G v)=a*cond t w F+b*cond t w G:=by
 unfold FiniteCallMarket.cond;rw [atomLinear];ring

theorem condOne (t:Time)(w:Leaf):cond t w (fun _=>1)=1:=by
 unfold FiniteCallMarket.cond;exact div_self (atomPositive t w).ne'

/-- 张数可带符号（用于对照）；每张正乘数，所有行权价严格为正。 -/
structure Leg where
 strike : ℝ
 strikePos : 0 < strike
 lots : ℝ
 multiplier : ℝ
 multiplierPos : 0 < multiplier

def qty (g:Leg):ℝ:=g.lots*g.multiplier

def legPay (g:Leg)(s:ℝ):ℝ:=qty g*callIntrinsic g.strike s

def payout : List Leg → ℝ → ℝ
 | [],_=>0
 | g::gs,s=>legPay g s+payout gs s

def Pure (gs:List Leg):Prop:=∀g∈gs,0≤g.lots

structure Book where
 cash : ℝ
 shares : ℝ
 calls : List Leg

def quote : List Leg → Time → Leaf → ℝ
 | [],_,_=>0
 | g::gs,t,w=>qty g*price g.strike t w+quote gs t w

def marked (b:Book)(t:Time)(w:Leaf):ℝ:=b.cash+b.shares*stock t w+quote b.calls t w

def finalAt (b:Book)(s:ℝ):ℝ:=b.cash+b.shares*s+payout b.calls s

/-- 当前选定的同一份持仓必须按现价购入，并在全部相容后继按新价计值。 -/
def Funds (W:Time→Leaf→ℝ)(t:Pre)(w:Leaf)(b:Book):Prop:=
 W t.castSucc w=marked b t.castSucc w ∧
 ∀ v,seen t.castSucc v=seen t.castSucc w → W t.succ v=marked b t.succ v

def CanTrade (W:Time→Leaf→ℝ):Prop:=∀ t w,∃ b,Funds W t w b

theorem frozenQuote (gs:List Leg){t:Time}{w:Leaf}{j:Pre}{z:Side}(h:seen t w=some (j,z)):
 quote gs t w=payout gs (underlying z):=by
 induction gs with
 | nil=>rfl
 | cons g gs ih=>
   change qty g*historyMean t w (terminal g.strike)+_=_
   rw [historyMean_eq_cond]
   rw [condSide h,ih];rfl

theorem frozenBook (b:Book){t:Time}{w:Leaf}{j:Pre}{z:Side}(h:seen t w=some (j,z)):
 marked b t w=finalAt b (underlying z):=by
 unfold marked finalAt;rw [frozenQuote _ h];simp [stock,value,h]

theorem absorbedWealth {W:Time→Leaf→ℝ}(sf:CanTrade W)(t:Time)(j:Pre)(z:Side)(ht:j.val<t.val):
 W t (some (j,z))=W 81 (some (j,z)):=by
 have go:∀ t:Time,j.val<t.val → W t (some (j,z))=W 81 (some (j,z)):=by
  apply Fin.reverseInduction
  · intro _;rfl
  · intro i ih h
    change j.val < i.val at h
    let w:Leaf:=some (j,z)
    obtain ⟨b,h0,hn⟩:=sf i w
    have h1:=hn w rfl
    have e0:seen i.castSucc w=some (j,z):=ite_eq_left h
    have e1:seen i.succ w=some (j,z):=ite_eq_left (show j.val < i.val+1 by omega)
    rw [frozenBook b e0] at h0;rw [frozenBook b e1] at h1
    exact h0.trans (h1.symm.trans (ih (by change j.val < i.val+1;omega)))
 exact go t ht

theorem immediateExit {W:Time→Leaf→ℝ}(sf:CanTrade W)(t:Pre){b:Book}(hb:Funds W t none b)(z:Side):
 W 81 (some (t,z))=finalAt b (underlying z):=by
 have h:=hb.2 (some (t,z)) (by simp [seen])
 rw [←absorbedWealth sf t.succ t z (by simp),h,frozenBook b (show seen t.succ (some (t,z))=some (t,z) by simp [seen])]

/-- 一份依已见价格历史选择、自融资且持过下一拍的持仓，覆盖当下全部相容后继。 -/
theorem fundsOfPredictable {W : Time → Leaf → ℝ} (hold : Pre → Leaf → Book)
    (known : ∀ t u v, (∀ i : Time, i ≤ t.castSucc → stock i u = stock i v) →
      hold t u = hold t v)
    (paid : ∀ t w, W t.castSucc w = marked (hold t w) t.castSucc w)
    (held : ∀ t w, W t.succ w = marked (hold t w) t.succ w)
    (t : Pre) (w : Leaf) : Funds W t w (hold t w) := by
  refine ⟨paid t w, fun v h => ?_⟩
  simpa only [known t v w ((rawHistory _ _ _).mp h)] using held t v

/-- 父市场按原交易接口自融资的财富，可原样作为只交易 900 合约的特例。 -/
theorem ofSelfFinancing {W : Time → Leaf → ℝ} (sf : SelfFinancing W) : CanTrade W := by
  intro t w
  obtain ⟨c,s,q,h0,hn⟩ := sf t w
  refine ⟨⟨c,s,[⟨900,by norm_num,q,1,by norm_num⟩]⟩, ?_, fun v h => ?_⟩
  · simpa only [marked, mark, quote, qty, mul_one, add_zero, sameContract] using h0
  · simpa only [marked, mark, quote, qty, mul_one, add_zero, sameContract] using hn v h

theorem staticFunds (b:Book)(t:Pre)(w:Leaf):Funds (marked b) t w b:=⟨rfl,fun _ _=>rfl⟩

theorem staticTrade (b:Book):CanTrade (marked b):=fun t w=>⟨b,staticFunds b t w⟩

private theorem quoteFromPay (gs:List Leg)(t:Time)(w:Leaf):
 FiniteCallMarket.cond t w (fun v=>payout gs (terminalStock v))=quote gs t w:=by
 induction gs with
 | nil=>
   change FiniteCallMarket.cond t w (fun _=>0)=0
   simpa using condLinear t w (fun _=>1) (fun _=>1) 0 0
 | cons g gs ih=>
   have h:=condLinear t w (terminal g.strike) (fun v=>payout gs (terminalStock v)) (qty g) 1
   simpa [quote,payout,legPay,terminal,price,historyMean_eq_cond,ih] using h

theorem bookFromPay (b:Book)(t:Time)(w:Leaf):
 FiniteCallMarket.cond t w (fun v=>finalAt b (terminalStock v))=marked b t w:=by
 have a:=condLinear t w (fun _=>1) terminalStock b.cash b.shares
 have b':=condLinear t w (fun v=>b.cash+b.shares*terminalStock v)
                          (fun v=>payout b.calls (terminalStock v)) 1 1
 simp only [mul_one,condOne,allStock] at a
 simpa only [one_mul,a,quoteFromPay,finalAt,marked] using b'

theorem fairDynamic {W:Time→Leaf→ℝ}(sw:CanTrade W):expectation (W 81)=W 0 none:=by
 apply uncondEval (live:=fun i=>W i none)
 refine ⟨rfl,?_⟩
 intro t
 obtain ⟨b,h⟩:=sw t none
 have ee:= (allBackward (fun v=>finalAt b (terminalStock v))).2 t
 dsimp only at ee
 rw [bookFromPay,bookFromPay,←h.1,←h.2 none rfl] at ee
 have E (z:Side):finalAt b (terminalStock (some (t,z)))=W 81 (some (t,z)):=(immediateExit sw t h z).symm
 simpa only [E] using ee

theorem extendedNoArbitrage {W:Time→Leaf→ℝ}(sw:CanTrade W)(h0:W 0 none=0)(hn:∀v,0≤W 81 v):
 ¬∃v,0<W 81 v:=by
 rintro ⟨v,hv⟩
 have h:0<expectation (W 81):=Finset.sum_pos' (fun w _=>mul_nonneg (massPos w).le (hn w))
   ⟨v,Finset.mem_univ _,mul_pos (massPos _) hv⟩
 rw [fairDynamic sw,h0] at h;exact lt_irrefl _ h

end
end
end ChanLab.Fin.CallReplication
