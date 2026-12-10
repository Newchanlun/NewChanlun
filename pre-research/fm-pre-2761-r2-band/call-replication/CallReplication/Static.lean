import CallReplication.Pricing
open R2.CallTree
namespace R2.CallReplication
noncomputable section
/-- 张数可带符号（用于对照）；每张正乘数，所有行权价严格为正。 -/
structure Leg where
 strike : ℝ
 strikePos : 0 < strike
 lots : ℝ
 multiplier : ℝ
 multiplierPos : 0 < multiplier
def qty (g:Leg):ℝ:=g.lots*g.multiplier
def legPay (g:Leg)(s:ℝ):ℝ:=qty g*intrinsic g.strike s
def payout : List Leg → ℝ → ℝ
 | [],_=>0
 | g::gs,s=>legPay g s+payout gs s
def Pure (gs:List Leg):Prop:=∀g∈gs,0≤g.lots
def bend (f:ℝ→ℝ):ℝ:=900*f 6000-6000*f 900
theorem bendAdd (f g:ℝ→ℝ):bend (fun s=>f s+g s)=bend f+bend g:=by unfold bend;ring
/-- 三个到期点的离散凸性；对 900 有非零支付的正执行价多头必有严格弯折。 -/
theorem oneBend (g:Leg)(h:0≤g.lots):
 0≤bend (legPay g) ∧ (bend (legPay g)=0 → legPay g 900=0):=by
 have hp:=g.strikePos
 have hq:0≤qty g:=mul_nonneg h g.multiplierPos.le
 by_cases hl:g.strike<900
 · have E:bend (legPay g)=5100*(qty g*g.strike):=by
    unfold bend legPay intrinsic
    rw [max_eq_left (show 0≤6000-g.strike by linarith),max_eq_left (by linarith)];ring
   rw [E]
   refine ⟨by positivity,?_⟩
   intro he
   have hz:qty g*g.strike=0:=by linarith
   have hzero:qty g=0:=(mul_eq_zero.mp hz).resolve_right hp.ne'
   simp [legPay,hzero]
 · have e:legPay g 900=0:=by simp [legPay,intrinsic,max_eq_right (by linarith:900-g.strike≤0)]
   have hn:0≤legPay g 6000:=mul_nonneg hq (le_max_right _ _)
   unfold bend;rw [e];constructor <;> intros <;> linarith
theorem listBend (gs:List Leg)(h:Pure gs):
 0≤bend (payout gs) ∧ (bend (payout gs)=0 → payout gs 900=0):=by
 induction gs with
 | nil=>simp [payout,bend]
 | cons g gs ih=>
   have a:=oneBend g (h g (.head _))
   have b:=ih (fun l hl=>h l (.tail _ hl))
   change 0≤bend (fun s=>legPay g s+payout gs s) ∧
       (bend (fun s=>legPay g s+payout gs s)=0 → legPay g 900+payout gs 900=0)
   rw [bendAdd]
   refine ⟨add_nonneg a.1 b.1,?_⟩
   intro he
   rw [a.2 (by linarith [a.1,b.1]),b.2 (by linarith [a.1,b.1]),add_zero]
theorem atZero (gs:List Leg):payout gs 0=0:=by
 induction gs with
 | nil=>rfl
 | cons g gs ih=>simp [payout,legPay,intrinsic,ih,g.strikePos.le]
/-- 即使两本账可用不同的任意实数现金，三条吸收支已排除精确复制。 -/
theorem noLongThree (gs:List Leg)(h:Pure gs)(cash B Q:ℝ)(hq:0<Q):
 ¬∀ z:Side,cash+payout gs (underlying z)=B+Q*underlying z:=by
 intro hf
 have a:=hf 0;have b:=hf 1;have c:=hf 2
 change cash+payout gs 0=B+Q*0 at a
 change cash+payout gs 900=B+Q*900 at b
 change cash+payout gs 6000=B+Q*6000 at c
 rw [atZero] at a
 have hb:bend (payout gs)=0:=by unfold bend;linarith
 have hz:=(listBend gs h).2 hb
 linarith
#print axioms noLongThree
end
end R2.CallReplication
