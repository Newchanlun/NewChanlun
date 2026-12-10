import GreeksTower.Surface
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path
open ChanLab.Signal.OptionGreeks R2.Vertices R2.Vertices.Finance
namespace R2.SurfaceTowers
abbrev I := Fin 82
def stockQ (t:I) : ℚ := 1000+220*(t.val%2:Nat)+6*t.val
def tauQ (t:I) : ℚ := 81-t.val
def codeQ (t:I) : ℚ := stockQ t-900+5*tauQ t
def stockR (t:I) : ℝ := stockQ t
noncomputable def state (t:I) : BarState:=⟨tauQ t,1⟩
noncomputable def actual (t:I) : ℝ:=surface.price (stockR t) (state t).τ (state t).σ
theorem codeToPrice (t:I) : actual t=qEmb.apply (codeQ t) := by
 change lift ((stockQ t:ℝ)-900+5*(tauQ t:ℝ))=lift ((stockQ t-900+5*tauQ t:ℚ):ℝ)
 norm_cast
theorem allInputs :
 (∀t:I, 1000≤stockQ t ∧ stockQ t≤1706 ∧ 0≤tauQ t ∧ tauQ t≤81 ∧ codeQ t≤806) ∧
 (∀i j:I, stockQ i=stockQ j → i=j) ∧
 (∀i j:I, near 20 i j → stockQ i<stockQ j →
  (9:ℚ)/10≤ (1/2:ℚ)*(stockQ j-stockQ i)-(51/20:ℚ)*|tauQ j-tauQ i|) := by
 unfold near;decide +kernel
theorem sharpMargin : (1/2:ℚ)*(stockQ 2-stockQ 0)-(51/20:ℚ)*|tauQ 2-tauQ 0|=9/10 := by decide +kernel
theorem margin : Margin surface state stockR 20 := by
 intro i j h hh
 have he:stockQ i<stockQ j:=Rat.cast_lt.mp hh
 have hbound:=allInputs.2.2 i j h he
 have hlt:(51/20:ℚ)*|tauQ j-tauQ i|<(1/2:ℚ)*(stockQ j-stockQ i):=by linarith
 change (51/20:ℝ)*|((tauQ j:ℝ)-(tauQ i:ℝ))|+0*|1-1|<(1/2:ℝ)*((stockQ j:ℝ)-(stockQ i:ℝ))
 have hr: (((51/20:ℚ)*|tauQ j-tauQ i|:ℚ):ℝ)<(((1/2:ℚ)*(stockQ j-stockQ i):ℚ):ℝ):=Rat.cast_lt.mpr hlt
 push_cast at hr
 simpa only [zero_mul,add_zero] using hr
theorem ties : Tie surface state stockR 20 := by
 intro i j _ hij he
 exact (hij (allInputs.2.1 i j (by unfold stockR at he;exact_mod_cast he))).elim
theorem band20 : VAgree 20 stockR actual := greekBand surface state stockR margin ties
theorem marketBounds (t:I) : max (stockR t-900) 0≤actual t ∧ actual t≤stockR t := by
 obtain ⟨hs,_,hτ,_,hc⟩:=allInputs.1 t
 have hs' : 1000≤stockR t:=by unfold stockR;exact_mod_cast hs
 have hτ' : 0≤(tauQ t:ℝ):=by exact_mod_cast hτ
 have hc' : (codeQ t:ℝ)≤806:=by exact_mod_cast hc
 have hL:=liftStrict.monotone hc'
 have hM:=remainderMono hc'
 have hcode:(codeQ t:ℝ)=stockR t-900+5*(tauQ t:ℝ):=by unfold stockR codeQ;push_cast;rfl
 rw [codeToPrice];change _≤lift (codeQ t:ℝ) ∧ lift (codeQ t:ℝ)≤_
 rw [max_eq_left (by linarith)]
 change (codeQ t:ℝ)-phi (codeQ t)≤806-phi 806 at hM
 unfold lift at hL ⊢
 constructor <;> linarith
theorem expiry : (state 81).τ=0 ∧ stockR 81=1706 ∧ actual 81=806 := by
 have ht:tauQ 81=0:=by decide +kernel
 have hs:stockQ 81=1706:=by decide +kernel
 have hc:codeQ 81=806:=by decide +kernel
 refine ⟨by change ((tauQ 81:ℝ)=0);exact_mod_cast ht,by change ((stockQ 81:ℝ)=1706);exact_mod_cast hs,?_⟩
 rw [codeToPrice,hc];change (806:ℝ)-phi 806+phi ((806:ℚ):ℝ)=806;norm_num
theorem decreasingTau {i j:I} (h:i<j) : (state j).τ < (state i).τ := by
 change (tauQ j:ℝ)<(tauQ i:ℝ);apply Rat.cast_lt.mpr;unfold tauQ
 have hi:i.val<j.val:=h;exact sub_lt_sub_left (by exact_mod_cast hi) _
/-- 原振幅的弱序证书和本曲面的充分裕度是两件事。 -/
theorem oldMiss :
 let s:I→ℚ:=fun t=>1000+121*(t.val%2:Nat)+6*t.val
 s 20<s 1 ∧ near 20 (20:I) (1:I) ∧
 (1/2:ℚ)*(s 1-s 20)=7/2 ∧ (51/20:ℚ)*|tauQ 1-tauQ 20|=969/20 := by decide +kernel
#print axioms marketBounds
#print axioms band20
end R2.SurfaceTowers
