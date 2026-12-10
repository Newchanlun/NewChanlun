import CallReplication.Signed
open R2.CallTree
namespace R2.CallReplication
noncomputable section
set_option maxRecDepth 10000
theorem shareGap (k:ℝ)(hk:0≤k)(t:Time)(w:Leaf):
 0≤stock t w-price k t w ∧ stock t w-price k t w≤k:=by
 let gap:=fun v=>terminalStock v-terminal k v
 have point (v:Leaf):0≤gap v ∧ gap v≤k:=by
   change 0≤terminalStock v-max (terminalStock v-k) 0 ∧ terminalStock v-max (terminalStock v-k) 0≤k
   constructor
   · apply sub_nonneg.mpr;exact max_le (by linarith) (stockNonneg v)
   · linarith [le_max_left (terminalStock v-k) (0:ℝ)]
 have hc (a:ℝ):CallTree.cond t w (fun _=>a)=a:=by
   simpa [condOne] using condLinear t w (fun _=>1) (fun _=>1) a 0
 have e:CallTree.cond t w gap=stock t w-price k t w:=by
   simpa [gap,sub_eq_add_neg,allStock,price] using condLinear t w terminalStock (terminal k) 1 (-1)
 have lo:=condMono t w (F:=fun _=>0) (G:=gap) (fun v=>(point v).1)
 have hi:=condMono t w (F:=gap) (G:=fun _=>k) (fun v=>(point v).2)
 rw [hc,e] at lo;rw [hc,e] at hi;exact ⟨lo,hi⟩
def lowBook (B Q k:ℝ)(hk:0<k)(t:Time)(w:Leaf):Book:=
 ⟨B+Q*(stock t w-price k t w),0,[⟨k,hk,Q,1,by norm_num⟩]⟩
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
 · simp [marked,lowBook,shareBook,quote,qty];ring
 · intro u v
   have d:=shareGap k hk.le t w;have f:=shareGap k hk.le u v
   have A:=mul_le_mul_of_nonneg_left d.2 hq.le
   have B':=mul_nonneg hq.le d.1
   have C:=mul_le_mul_of_nonneg_left f.2 hq.le
   have D:=mul_nonneg hq.le f.1
   simp only [marked,lowBook,shareBook,quote,qty,mul_one,zero_mul,add_zero]
   rw [abs_lt];constructor <;> nlinarith
#print axioms sameCapitalApprox
end
end R2.CallReplication
