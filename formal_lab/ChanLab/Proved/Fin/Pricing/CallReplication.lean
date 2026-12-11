module

public import ChanLab.Proved.Fin.Pricing.CallReplication.LongOnly
import Mathlib.Tactic.FinCases

/-! # 允许一条空头腿的精确复制，与纯多头的同资本逼近

`twoTranches` 用六多三空精确复制两重已持的 100、200 股，逐节点按同一概率估值。
`presetStrike` 的 QK 界比较的是不再调仓的两本账；`sameCapitalApprox` 允许选取
趋近于零的正执行价。与 `fundedSeparation` 的固定菜单不同。
来源：#2761 / #2634 已审 CallReplication.Signed、Approx 及独审 Consumer.presetStrike。
-/

namespace ChanLab.Fin.CallReplication

open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.GreeksTwoRows ChanLab.Tower

@[expose] public section
noncomputable section

set_option maxRecDepth 10000

/-- 支持的四种终端股价；当前活节点的市价不是在此处套用到期公式。 -/
theorem terminalCombo (w:Leaf):2*terminal 450 w-terminal 900 w=terminalStock w:=by
 cases w with
 | none => change 2*callIntrinsic 450 (stockR 81)-callIntrinsic 900 (stockR 81)=stockR 81
           rw [expiry.2.1];norm_num [callIntrinsic]
 | some p=>obtain ⟨_,z⟩:=p;fin_cases z <;> norm_num [terminal,terminalStock,underlying,callIntrinsic]

theorem syntheticStock (t:Time)(w:Leaf):
 2*price 450 t w-price 900 t w=stock t w:=by
 have E:(fun v=>2*terminal 450 v+(-1)*terminal 900 v)=terminalStock:=by
   funext v;linarith [terminalCombo v]
 have h:=condLinear t w (terminal 450) (terminal 900) 2 (-1)
 rw [E,allStock] at h
 simp only [price, historyMean_eq_cond]; linarith

def shareBook (B Q:ℝ):Book:=⟨B,Q,[]⟩

def callBook (B Q:ℝ):Book:=⟨B,0,[
 ⟨450,by norm_num,2*Q,1,by norm_num⟩,⟨900,by norm_num,-Q,1,by norm_num⟩]⟩

/-- 常数持仓：两份 450 看涨多头减一份 900 看涨（乘数为一），复制一股，不额外注资。 -/
theorem signedReplica (B Q:ℝ):marked (callBook B Q)=marked (shareBook B Q):=by
 funext t w;simp only [callBook,shareBook,marked,quote,zero_mul,add_zero,qty,mul_one]
 rw [←syntheticStock t w];ring

/-- 两重各实际持 100、200 股；标准每张 100 股，六张多、三张空。 -/
def twoBook (B:ℝ):Book:=⟨B,0,[⟨450,by norm_num,6,100,by norm_num⟩,
                         ⟨900,by norm_num,-3,100,by norm_num⟩]⟩

theorem twoTranches (B:ℝ):marked (twoBook B)=marked (shareBook B (100+200)) ∧
 CanTrade (marked (twoBook B)) ∧ ¬Pure (twoBook B).calls:=by
 refine ⟨?_,staticTrade _,?_⟩
 · funext t w;simp only [twoBook,shareBook,marked,quote,zero_mul,add_zero,qty]
   rw [←syntheticStock t w];ring
 · intro h
   let leg:Leg:=⟨900,by norm_num,-3,100,by norm_num⟩
   have hm:leg∈(twoBook B).calls:=by simp [twoBook,leg]
   have hl:=h leg hm
   change (0:ℝ)≤ -3 at hl;linarith

theorem shareGap (k:ℝ)(hk:0≤k)(t:Time)(w:Leaf):
 0≤stock t w-price k t w ∧ stock t w-price k t w≤k:=by
 let gap:=fun v=>terminalStock v-terminal k v
 have point (v:Leaf):0≤gap v ∧ gap v≤k:=by
   change 0≤terminalStock v-max (terminalStock v-k) 0 ∧ terminalStock v-max (terminalStock v-k) 0≤k
   constructor
   · apply sub_nonneg.mpr;exact max_le (by linarith) (stockNonneg v)
   · linarith [le_max_left (terminalStock v-k) (0:ℝ)]
 have hc (a:ℝ):FiniteCallMarket.cond t w (fun _=>a)=a:=by
   simpa [condOne] using condLinear t w (fun _=>1) (fun _=>1) a 0
 have e:FiniteCallMarket.cond t w gap=stock t w-price k t w:=by
   simpa [gap,sub_eq_add_neg,allStock,price,historyMean_eq_cond] using condLinear t w terminalStock (terminal k) 1 (-1)
 have lo:=condMono t w (F:=fun _=>0) (G:=gap) (fun v=>(point v).1)
 have hi:=condMono t w (F:=gap) (G:=fun _=>k) (fun v=>(point v).2)
 rw [hc,e] at lo;rw [hc,e] at hi;exact ⟨lo,hi⟩

def lowBook (B Q k:ℝ)(hk:0<k)(t:Time)(w:Leaf):Book:=
 ⟨B+Q*(stock t w-price k t w),0,[⟨k,hk,Q,1,by norm_num⟩]⟩

/-- 预给 K：用与静态股仓相同的资金起步，此后随处比较两本静态账，误差不超过 QK。 -/
theorem presetStrike (B Q k:ℝ) (hp:0≤Q) (hk:0<k) (t u:Time) (w v:Leaf) :
    marked (lowBook B Q k hk t w) t w=marked (shareBook B Q) t w ∧
    |marked (lowBook B Q k hk t w) u v-marked (shareBook B Q) u v| ≤ Q*k := by
  constructor
  · simp [marked,lowBook,shareBook,quote,qty];ring
  · obtain ⟨a,b⟩ := shareGap k hk.le t w
    obtain ⟨c,d⟩ := shareGap k hk.le u v
    simp only [marked,lowBook,shareBook,quote,qty,mul_one,zero_mul,add_zero]
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left b hp,mul_nonneg hp a,
      mul_le_mul_of_nonneg_left d hp,mul_nonneg hp c]

/-- 同起始资金、纯多头且静态自融资；误差上界是 QK，不是一个正的统一下界。 -/
theorem sameCapitalApprox (B Q ε:ℝ)(hq:0<Q)(he:0<ε)(t:Time)(w:Leaf):
 ∃b:Book,b.shares=0 ∧ Pure b.calls ∧ CanTrade (marked b) ∧
 marked b t w=marked (shareBook B Q) t w ∧
 ∀ u v, |marked b u v-marked (shareBook B Q) u v|<ε:=by
 let k:=ε/(2*Q)
 have hk:0<k:=div_pos he (by positivity)
 have bound:Q*k=ε/2:=by dsimp [k];field_simp
 refine ⟨lowBook B Q k hk t w,rfl,?_,staticTrade _,?_,?_⟩
 · intro g hg
   change g ∈ [_] at hg
   rw [List.mem_singleton] at hg;subst g;exact hq.le
 · exact (presetStrike B Q k hq.le hk t t w w).1
 · intro u v
   exact lt_of_le_of_lt (presetStrike B Q k hq.le hk t u w v).2 (by linarith)

/-- 树外负控：若增加到期价 600，同一份多空组合每股只付 300。 -/
theorem outsideSupport : 2 * callIntrinsic (450 : ℝ) 600 - callIntrinsic 900 600 = 300 := by
  norm_num [callIntrinsic]

end
end
end ChanLab.Fin.CallReplication
