module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Proofs.RealEndpoints
public import Chan.Defs.Dynamics.StructImpulse
import Mathlib.Tactic.FinCases

/-!
# FM-83 单枢盘背与事后确认

测试段表沿用 #2322 W13a。该价格前缀先作在线比较，再以不同价格后缀
检验越沿与刷新极值。分析器仅给本例的已观察帧，不主张规范塔可达性。
-/

@[expose] public section

namespace Chan.Audit.Separation.Fm83Consol

open Chan.Defs Chan.Proofs.RealEndpoints Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level
open Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def price (xs : List ℚ) (t : Nat) := xs.getD t 0
def span (a b : Nat) (h : a ≤ b) : Span := ⟨a,b,h⟩
def leg (a b : Nat) (ab : a < b) (p q : ℚ) : ImpulseLeg :=
  let s := Seg.ofBounds (if p ≤ q then .up else .down) ⟨min p q,max p q, min_le_max⟩ (span a b ab.le) p q
    ⟨min_le_left ..,le_max_left ..⟩ ⟨min_le_right ..,le_max_right ..⟩
  ⟨s, segDirectedEndpoints s, ab⟩
def specA (a c : Span) (order : a.last ≤ c.first) (conv : EndpointConv) : ForceSpec :=
  ⟨⟨a,c,none,order⟩,⟨fun _ x => x⟩,.endpointDiff,conv⟩
def std (a b c d : Nat) (ab : a ≤ b) (cd : c ≤ d) (bc : b ≤ c) := specA (span a b ab) (span c d cd) bc .interiorOnly
def priceTable (legs : List ImpulseLeg) (i : Fin (legs.map (·.seg)).length) :
    DirectedEndpoints (legs.map (·.seg))[i.val] := by
  have hi : i.val < legs.length := by simpa only [List.length_map] using i.isLt
  rw [List.getElem_map]
  exact legs[i.val].prices


def witnessRule : BlockRule.{0} := ⟨fun _ _ _ _ _ => some 1, fun _ _ _ _ _ => true⟩


def oneFrame (h₀ : List ℚ) (f : DivFrame witnessRule 0 h₀) :
    DivAnalysis witnessRule :=
  fun k h => if hk : k = 0 then if hh : h = h₀ then some (hk.symm ▸ (hh.symm ▸ f)) else none else none

def w13aH : List ℚ := [0,10,6,9,7,11]


def w13aLegs : List ImpulseLeg :=
  [leg 0 1 (by decide +kernel) (price w13aH 0) (price w13aH 1),
   leg 1 2 (by decide +kernel) (price w13aH 1) (price w13aH 2),
   leg 2 3 (by decide +kernel) (price w13aH 2) (price w13aH 3),
   leg 3 4 (by decide +kernel) (price w13aH 3) (price w13aH 4),
   leg 4 5 (by decide +kernel) (price w13aH 4) (price w13aH 5)]


def z13a : Center ℚ :=
  ⟨1, (w13aLegs[1]).seg, (w13aLegs[2]).seg, (w13aLegs[3]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def w13aASteps : List (Seg ℚ) :=
  ((w13aLegs).take 4).map (·.seg)


def w13aAStage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := w13aASteps
  closingDir? := fun i => w13aASteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    price := priceTable (w13aLegs.take 4)
    legal := by intro p h; simp at h
    completed := []
    aligned := rfl
    centers := [z13a]
    chronological := by decide +kernel
    actual := by
      intro z h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    respectsCuts := by
      intro z h j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hj
      rcases h with rfl
      (rcases hj with rfl)
      decide +kernel
    accounts := by
      intro b hb
      simp at hb
    origin := 0
    originBounded := by decide +kernel
  }


def w13aAFrame : DivFrame witnessRule 0 w13aH where
  stage := w13aAStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 4 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 4
  boundary := by
    intro j h
    have eq := Option.some.inj h; subst j; exact ⟨by decide +kernel, Or.inl (by decide +kernel)⟩

def analysis : DivAnalysis witnessRule := oneFrame w13aH w13aAFrame

def spec : ForceSpec :=
  std 0 1 4 5 (by decide) (by decide) (by decide)

/-- B-15，#2322 W13a 的同帧对照。在这个单枢前缀和同一个力度窗上，盘背为真、
趋势背驰为假；此例不比较入枢与再离两种盘背。 -/
theorem b15_singleCenterConsolNotTrend :
    (DivGeometry.sameScope w13aAFrame.stage 0 w13aH.length).length = 1 ∧
    ConsolDiv witnessRule analysis 0 0 w13aH .up spec .strict = true ∧
    TrendDiv witnessRule analysis 0 0 w13aH .up spec .strict = false := by
  decide +kernel

/-- 将本例的一种后缀交给主干事后确认。 -/
def postHoc (tail : List ℚ) : Bool :=
  DivConfirmed witnessRule analysis 0 0 w13aH tail .up spec .strict

/-- B-16。同一前缀在线为真；落回核内且未刷新高点的后缀获确认，
刷新高点后即使落回核内也不获确认，未刷新但尚未越沿也不获确认。
这三条后缀不证明后续趋势分类。 -/
theorem b16_samePrefixDifferentConfirmation :
    DivOnline witnessRule analysis 0 0 w13aH .up spec .strict = true ∧
    DivGeometry.touches z13a 8 = true ∧
    postHoc [8] = true ∧ postHoc [12, 8] = false ∧ postHoc [10] = false := by
  decide +kernel

/-- 附录第 1 条。在同一前缀上，若把已含回返结果的事后确认当成当下信号，
前缀读数必须同时等于两个不同的确认结果。这里比较的是同一前缀上的两种后缀，不断言市场因果关系。 -/
theorem b16_postHocCannotBePrefixSignal (signal : List ℚ → Bool) :
    ¬ (signal w13aH = postHoc [8] ∧ signal w13aH = postHoc [12, 8]) := by
  have readings : postHoc [8] = true ∧ postHoc [12, 8] = false := by decide +kernel
  intro h
  exact Bool.noConfusion (readings.1.symm.trans (h.1.symm.trans (h.2.trans readings.2)))

/-- 附录第 1 条。在 W13a 上，对任意确认后缀，事后确认的真值已经包含
沿向上离开侧返回核沿的检验。用此前件再推出同一越沿读数，只是抽取已使用的结果。 -/
theorem b16_confirmationUsesOwnReturnGuard (tail : List ℚ)
    (h : postHoc tail = true) :
    tail.any (fun p => !ahead .up p (edge .up z13a.core)) = true := by
  have hon : DivOnline witnessRule analysis 0 0 w13aH .up spec .strict = true := by
    decide +kernel
  have hframe : analysis 0 w13aH = some w13aAFrame := rfl
  have hbounds : bounds? w13aH spec.window.later = some (7,11) := by decide +kernel
  have hcenter : (sameScope w13aAFrame.stage 0 w13aH.length).getLast? = some z13a := by
    decide +kernel
  simp only [postHoc, DivConfirmed, DivCrossedCore, confirmedBy, hon, hframe, hbounds,
    hcenter, Bool.true_and, Option.any_some, Bool.and_eq_true] at h
  exact h.1

/-- B-17。同一个单枢前缀上，追加价格 5 从核上侧跳到核下侧；
越沿确认成立，离散样本落核不成立。这两个读数不分类后继走势。 -/
theorem b17_crossingNeedNotTouch :
    postHoc [5] = true ∧
    DivTouchedCore witnessRule analysis 0 0 w13aH [5] .up spec .strict = false := by
  decide +kernel

end Chan.Audit.Separation.Fm83Consol
