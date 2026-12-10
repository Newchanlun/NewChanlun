import FinVertex
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path
open ChanLab.Signal.OptionGreeks
namespace R2.SurfaceTowers
noncomputable section
/-- 平滑、全域严格凸的坐标重标度。 -/
def phi (x:ℝ) := x/2 + Real.log (1+Real.exp x)/100
def dphi (x:ℝ) := 1/2 + (Real.exp x / (1+Real.exp x))/100
theorem phiDeriv (x:ℝ) : HasDerivAt phi (dphi x) x := by
 have hp : 0<1+Real.exp x := by positivity
 have harg:= (Real.hasDerivAt_exp x).const_add 1
 have hlog:= (Real.hasDerivAt_log hp.ne').comp x harg
 have h:=((hasDerivAt_id x).div_const 2).add (hlog.div_const 100)
 convert h using 1
 · rfl
 · unfold dphi; field_simp
theorem dBounds (x:ℝ) : (1:ℝ)/2 ≤ dphi x ∧ dphi x ≤ (51:ℝ)/100 := by
 have hx:=Real.exp_pos x
 have h0:0≤ Real.exp x/(1+Real.exp x):=by positivity
 have h1:Real.exp x/(1+Real.exp x) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
 unfold dphi;constructor <;> linarith
theorem dStrict : StrictMono dphi := by
 intro a b h
 have he:=Real.exp_lt_exp.mpr h
 have hq:Real.exp a/(1+Real.exp a)<Real.exp b/(1+Real.exp b):=by
   apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr;linarith
 unfold dphi;linarith
theorem phiStrict : StrictMono phi := strictMono_of_deriv_pos (fun x=>by rw [(phiDeriv x).deriv];linarith [(dBounds x).1])
theorem remainderMono : Monotone (fun x=>x-phi x) := by
 apply (strictMono_of_deriv_pos _).monotone
 intro x
 have hd:HasDerivAt (fun u=>u-phi u) (1-dphi x) x:=(hasDerivAt_id x).sub (phiDeriv x)
 rw [hd.deriv];linarith [(dBounds x).2]
def lift (x:ℝ) := (806:ℝ)-phi 806 + phi x
theorem liftStrict : StrictMono lift := by intro a b h;unfold lift; linarith [phiStrict h]
def realEmb : OrderEmb ℝ ℝ := ⟨lift,fun _ _=>liftStrict.le_iff_le⟩
def qEmb : OrderEmb ℚ ℝ := ⟨fun x=>lift (x:ℝ),fun _ _=>liftStrict.le_iff_le.trans Rat.cast_le⟩
def castEmb : OrderEmb ℚ ℝ := ⟨Rat.cast,fun _ _=>Rat.cast_le⟩
def arg (s τ:ℝ) := s-900+5*τ
def quote (s τ _σ:ℝ) := lift (arg s τ)
def surface : CallGreeksSurface where
 price:=quote
 delta:=fun s τ _=>dphi (arg s τ)
 theta:=fun s τ _=>5*dphi (arg s τ)
 vega:=fun _ _ _=>0
 δLo:=1/2
 δHi:=51/100
 θHi:=51/20
 vHi:=0
 hδLo_pos:=by norm_num
 hδHi_lt_one:=by norm_num
 hθHi_nonneg:=by norm_num
 hvHi_nonneg:=by norm_num
 hasDerivS:=by
  intro s τ σ
  have hl:HasDerivAt lift (dphi (arg s τ)) (arg s τ):=(phiDeriv _).const_add _
  have ha:HasDerivAt (fun z=>arg z τ) 1 s:=((hasDerivAt_id s).sub_const 900).add_const _
  simpa [quote,Function.comp_def] using hl.comp s ha
 hasDerivTau:=by
  intro s τ σ
  have hl:HasDerivAt lift (dphi (arg s τ)) (arg s τ):=(phiDeriv _).const_add _
  have hu:HasDerivAt (fun t=> 5*t) 5 τ:=by simpa using (hasDerivAt_id τ).const_mul 5
  have ha:HasDerivAt (fun t=>arg s t) 5 τ:=hu.const_add _
  simpa [quote,Function.comp_def,mul_comm] using hl.comp τ ha
 hasDerivSigma:=by intro s τ σ;exact hasDerivAt_const σ _
 delta_bounds:=fun s τ _=>dBounds _
 gamma_pos:=by intro τ σ a b h; apply dStrict;unfold arg;linarith
 theta_bound:=by intro s τ σ;rw [abs_of_nonneg (by linarith [(dBounds (arg s τ)).1])];linarith [(dBounds (arg s τ)).2]
 vega_bound:=by simp
/-- 实际接口要求所有时间下对 S 严格增；不可额外强加所有正标的的到期内在价值。 -/
theorem noGlobalExpiryLaw (M:CallGreeksSurface) (K vol:ℝ) (hk:0<K) :
 ¬ ∀ s:ℝ, 0<s → M.price s 0 vol = max (s-K) 0 := by
 intro h
 have v : M.price (K/3) 0 vol < M.price (2*K/3) 0 vol :=
   greeks_call_strictMono_fixed M 0 vol (by linarith)
 rw [h _ (by linarith),h _ (by linarith),max_eq_right (show K/3-K≤0 by linarith),
   max_eq_right (show 2*K/3-K≤0 by linarith)] at v
 exact (lt_irrefl _ v)
#print axioms noGlobalExpiryLaw
#print axioms surface
end
end R2.SurfaceTowers
