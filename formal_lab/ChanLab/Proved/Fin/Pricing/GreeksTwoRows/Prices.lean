module

public import ChanLab.Proved.Signal.OptionGreeksModel
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp

/-! # TO1-F2：一张严格凸的看涨曲面与 82 笔实际报价

`surface` 使用项目的三个偏导与四个界，不另设 Greeks 接口。对这条路径，
`band20` 给出带内弱序，`leastMargin` 给出最小裕量及取等点。
`marketBounds` 与 `expiry` 只约束样本报价；`failsOffPath` 在未采样的股价 1707 给出反例。
模型与证明取自 #2761 TO1-F2 的 GreeksTower.Surface / Path 和 FinVertex.greekBand。
-/

open Chan.Defs.Path ChanLab.Signal.OptionGreeks
namespace ChanLab.Fin.GreeksTwoRows

@[expose] public section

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

theorem remainderStrict : StrictMono (fun x=>x-phi x) := by
 apply strictMono_of_deriv_pos
 intro x
 have hd:HasDerivAt (fun u=>u-phi u) (1-dphi x) x:=(hasDerivAt_id x).sub (phiDeriv x)
 rw [hd.deriv];linarith [(dBounds x).2]

def lift (x:ℝ) := (806:ℝ)-phi 806 + phi x

theorem liftStrict : StrictMono lift := by intro a b h;unfold lift; linarith [phiStrict h]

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
 delta_bounds:=fun _ _ _=>dBounds _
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

theorem actualConvex (τ σ : ℝ) :
    StrictConvexOn ℝ Set.univ (fun s => surface.price s τ σ) := by
  apply StrictMono.strictConvexOn_univ_of_deriv
  · exact continuous_iff_continuousAt.mpr (fun s => (surface.hasDerivS s τ σ).continuousAt)
  · intro a b hab
    rw [(surface.hasDerivS a τ σ).deriv, (surface.hasDerivS b τ σ).deriv]
    exact surface.gamma_pos τ σ hab

/-- 到期股价 1707 不在样本内；此处曲面价格严格低于内在价值 807。 -/
theorem failsOffPath : surface.price 1707 0 1 < max ((1707 : ℝ)-900) 0 := by
  have h := remainderStrict (show (806 : ℝ) < 807 by norm_num)
  change 806-phi 806 + phi (1707-900+5*0) < max ((1707 : ℝ)-900) 0
  norm_num at h ⊢
  linarith

end

abbrev near {n : Nat} (w : Nat) (i j : Fin (n+1)) : Prop :=
  (i.val ≤ j.val + w) ∧ (j.val ≤ i.val + w)

def VAgree {P Q : Type} [LinearOrder P] [LinearOrder Q] {n : Nat} (w : Nat) (e:Fin (n+1)→P) (f:Fin (n+1)→Q) :=
 ∀ i j, near w i j → (e i≤e j ↔ f i≤f j)

noncomputable def priced {n : Nat} (M:CallGreeksSurface) (st:Fin (n+1)→BarState) (e:Fin (n+1)→ℝ) :=
 fun i=>M.price (e i) (st i).τ (st i).σ

def Margin {n : Nat} (M:CallGreeksSurface) (st:Fin (n+1)→BarState) (e:Fin (n+1)→ℝ) (w:Nat) :=
 ∀ i j, near w i j → e i<e j →
 M.θHi*|(st j).τ-(st i).τ|+M.vHi*|(st j).σ-(st i).σ|<M.δLo*(e j-e i)

def Tie {n : Nat} (M:CallGreeksSurface) (st:Fin (n+1)→BarState) (e:Fin (n+1)→ℝ) (w:Nat) :=
 ∀ i j, near w i j → i≠j → e i=e j → priced M st e i=priced M st e j

theorem greekBand {n w : Nat} (M:CallGreeksSurface) (st:Fin (n+1)→BarState) (e:Fin (n+1)→ℝ)
 (mg:Margin M st e w) (tie:Tie M st e w):VAgree w e (priced M st e):=by
 intro i j a
 have strict (u v) (h:near w u v) (hl:e u<e v): priced M st e u<priced M st e v :=
  greeks_mvt_pair_strict M hl (mg _ _ h hl)
 rcases lt_trichotomy (e i) (e j) with lt|eq|gt
 · exact iff_of_true lt.le (strict _ _ a lt).le
 · by_cases h:i=j
   · subst j;simp
   · exact iff_of_true eq.le (tie _ _ a h eq).le
 · exact iff_of_false (not_le_of_gt gt) (not_le_of_gt (strict _ _ ⟨a.2,a.1⟩ gt))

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

/-- 两列实际价格各自无并列；期权端由 q 的无并列与严格保序换价推出。 -/
theorem noTies : Function.Injective stockR ∧ Function.Injective actual := by
  constructor
  · intro i j h
    exact allInputs.2.1 i j (Rat.cast_inj.mp h)
  · intro i j h
    rw [codeToPrice, codeToPrice] at h
    have eq := le_antisymm ((qEmb.le_iff _ _).mp h.le) ((qEmb.le_iff _ _).mp h.ge)
    have hinj : ∀ u v : I, codeQ u = codeQ v → u = v := by decide +kernel
    exact hinj i j eq

theorem ties : Tie surface state stockR 20 := by
 intro i j _ hij he
 exact (hij (noTies.1 he)).elim

theorem band20 : VAgree 20 stockR actual := greekBand surface state stockR margin ties

theorem marketBounds (t:I) : max (stockR t-900) 0≤actual t ∧ actual t≤stockR t := by
 obtain ⟨hs,_,hτ,_,hc⟩:=allInputs.1 t
 have hs' : 1000≤stockR t:=by unfold stockR;exact_mod_cast hs
 have hτ' : 0≤(tauQ t:ℝ):=by exact_mod_cast hτ
 have hc' : (codeQ t:ℝ)≤806:=by exact_mod_cast hc
 have hL:=liftStrict.monotone hc'
 have hM:=remainderStrict.monotone hc'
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

/-- 两点的 Greeks 充分裕量，用这张曲面的界和两笔实际状态求值。 -/
noncomputable def slack (i j : I) : ℝ :=
  surface.δLo * (stockR j - stockR i) -
    (surface.θHi * |(state j).τ - (state i).τ| + surface.vHi * |(state j).σ - (state i).σ|)

/-- 按股价从低到高定向（不按时间定向），宽度含端点。顶点 0、2 取到下界。 -/
theorem leastMargin :
    (∀ i j : I, near 20 i j → stockR i < stockR j → (9 : ℝ)/10 ≤ slack i j) ∧
    near 20 (0 : I) 2 ∧ stockR 0 < stockR 2 ∧ slack 0 2 = (9 : ℝ)/10 := by
  have transfer (i j : I) : slack i j =
      (((1/2 : ℚ)*(stockQ j-stockQ i)-(51/20 : ℚ)*|tauQ j-tauQ i| : ℚ) : ℝ) := by
    change (1/2 : ℝ)*((stockQ j : ℝ)-stockQ i) -
      ((51/20 : ℝ)*|(tauQ j : ℝ)-tauQ i|+0*|1-1|) = _
    push_cast
    ring
  refine ⟨fun i j hij hlt => ?_, by decide, Rat.cast_lt.mpr (by decide +kernel), ?_⟩
  · rw [transfer, ← show ((9/10 : ℚ) : ℝ) = 9/10 by norm_num]
    exact Rat.cast_le.mpr (allInputs.2.2 i j hij (Rat.cast_lt.mp hlt))
  · rw [transfer, sharpMargin]
    norm_num

end
end ChanLab.Fin.GreeksTwoRows
