module

public import Chan.Defs.Dynamics.StructImpulse

@[expose] public section

namespace Chan.Proofs.StructImpulseBasics

open Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Dynamics

/-! ## 辅助定义 -/

/-- 窗的末段；只有一段时就是首段。 -/
def wLast (w : ImpulseWindow) : ImpulseLeg := w.rest.getLastD w.first

/-- 窗内各段投到比较方向后的速度，依段序排列。 -/
def speeds (side : Dir) (w : ImpulseWindow) : List ℚ :=
  (w.first :: w.rest).map (·.speedAlong side)

/-- `w` 是 `w₁` 后面紧接 `w₂` 拼成的窗。 -/
def IsConcat (w w₁ w₂ : ImpulseWindow) : Prop :=
  w.first = w₁.first ∧ w.rest = w₁.rest ++ w₂.first :: w₂.rest

/-! ## 一、采样读数 `readSamples` 的代数 -/

theorem readSamples_nil (kind : ReadingKind) (first : ℚ) : readSamples kind first [] = 0 := by
  sorry

theorem readSamples_endpointDiff_eq (first : ℚ) (rest : List ℚ) :
    readSamples .endpointDiff first rest = rest.getLastD first - first := by sorry

theorem readSamples_posVar_cons (first x : ℚ) (rest : List ℚ) :
    readSamples .posVar first (x :: rest) = max (x - first) 0 + readSamples .posVar x rest := by
  sorry

theorem readSamples_endpointDiff_cons (first x : ℚ) (rest : List ℚ) :
    readSamples .endpointDiff first (x :: rest) =
      (x - first) + readSamples .endpointDiff x rest := by sorry

theorem readSamples_posVar_nonneg (first : ℚ) (rest : List ℚ) :
    0 ≤ readSamples .posVar first rest := by sorry

theorem readSamples_endpointDiff_le_posVar (first : ℚ) (rest : List ℚ) :
    readSamples .endpointDiff first rest ≤ readSamples .posVar first rest := by sorry

theorem readSamples_split (kind : ReadingKind) (first y : ℚ) (xs ys : List ℚ) :
    readSamples kind first (xs ++ y :: ys) =
      readSamples kind first (xs ++ [y]) + readSamples kind y ys := by sorry

theorem readSamples_snoc_endpointDiff (first y : ℚ) (xs : List ℚ) :
    readSamples .endpointDiff first (xs ++ [y]) =
      readSamples .endpointDiff first xs + (y - xs.getLastD first) := by sorry

theorem readSamples_snoc_posVar (first y : ℚ) (xs : List ℚ) :
    readSamples .posVar first (xs ++ [y]) =
      readSamples .posVar first xs + max (y - xs.getLastD first) 0 := by sorry

theorem readSamples_shift (kind : ReadingKind) (first c : ℚ) (rest : List ℚ) :
    readSamples kind (first + c) (rest.map (· + c)) = readSamples kind first rest := by sorry

theorem readSamples_scale (kind : ReadingKind) (first a : ℚ) (rest : List ℚ) (ha : 0 ≤ a) :
    readSamples kind (a * first) (rest.map (a * ·)) = a * readSamples kind first rest := by sorry

theorem readSamples_endpointDiff_linear (a b f₁ f₂ : ℚ) (r₁ r₂ : List ℚ)
    (h : r₁.length = r₂.length) :
    readSamples .endpointDiff (a * f₁ + b * f₂) (List.zipWith (fun x y => a * x + b * y) r₁ r₂) =
      a * readSamples .endpointDiff f₁ r₁ + b * readSamples .endpointDiff f₂ r₂ := by sorry

theorem readSamples_posVar_subadditive (f₁ f₂ : ℚ) (r₁ r₂ : List ℚ) (h : r₁.length = r₂.length) :
    readSamples .posVar (f₁ + f₂) (List.zipWith (· + ·) r₁ r₂) ≤
      readSamples .posVar f₁ r₁ + readSamples .posVar f₂ r₂ := by sorry

theorem readSamples_posVar_ge_sample (first : ℚ) (rest : List ℚ) :
    ∀ x ∈ rest, x - first ≤ readSamples .posVar first rest := by sorry

theorem readSamples_posVar_of_monotone (first : ℚ) (rest : List ℚ)
    (h : (first :: rest).IsChain (· ≤ ·)) :
    readSamples .posVar first rest = readSamples .endpointDiff first rest := by sorry

theorem readSamples_posVar_of_antitone (first : ℚ) (rest : List ℚ)
    (h : (first :: rest).IsChain (· ≥ ·)) : readSamples .posVar first rest = 0 := by sorry

theorem readSamples_posVar_of_unimodal (first : ℚ) (up down : List ℚ)
    (hup : (first :: up).IsChain (· ≤ ·)) (hdown : (up.getLastD first :: down).IsChain (· ≥ ·)) :
    readSamples .posVar first (up ++ down) = up.getLastD first - first := by sorry

/-! ## 二、段速度 -/

theorem segSlope_mul_elapsed (s : Seg ℚ) (p : DirectedEndpoints s)
    (h : s.source.first < s.source.last) :
    segSlope s p h * ((s.source.last - s.source.first : Nat) : ℚ) = p.exit - p.entry := by sorry

theorem segSlope_pos_iff (s : Seg ℚ) (p : DirectedEndpoints s)
    (h : s.source.first < s.source.last) : 0 < segSlope s p h ↔ p.entry < p.exit := by sorry

theorem segSlope_eq_seg_prices (s : Seg ℚ) (p : DirectedEndpoints s)
    (h : s.source.first < s.source.last) :
    segSlope s p h = (s.exit - s.entry) / ((s.source.last - s.source.first : Nat) : ℚ) := by sorry

theorem speedAlong_down (leg : ImpulseLeg) : leg.speedAlong .down = - leg.speedAlong .up := by
  sorry

theorem speedAlong_flip (leg : ImpulseLeg) (side : Dir) :
    leg.speedAlong side.flip = - leg.speedAlong side := by sorry

theorem speedAlong_linear (side : Dir) (l l₁ l₂ : ImpulseLeg) (a b : ℚ)
    (hs₁ : l.seg.source = l₁.seg.source) (hs₂ : l.seg.source = l₂.seg.source)
    (hen : l.prices.entry = a * l₁.prices.entry + b * l₂.prices.entry)
    (hex : l.prices.exit = a * l₁.prices.exit + b * l₂.prices.exit) :
    l.speedAlong side = a * l₁.speedAlong side + b * l₂.speedAlong side := by sorry

/-! ## 三、三种读数的望远镜式与相互关系 -/

theorem impulseIn_eq_readSamples (kind : ReadingKind) (side : Dir) (w : ImpulseWindow) :
    impulseIn kind side w =
      readSamples kind (w.first.speedAlong side) ((speeds side w).tail) := by sorry

theorem impulseZero_eq_readSamples (kind : ReadingKind) (side : Dir) (v0 : ℚ) (w : ImpulseWindow) :
    impulseZero kind side v0 w = readSamples kind v0 (speeds side w) := by sorry

theorem impulsePre_eq_impulseZero (kind : ReadingKind) (side : Dir) (prev : ImpulseLeg)
    (w : ImpulseWindow) (adj : prev.followedBy w.first) :
    impulsePre kind side prev w adj = impulseZero kind side (prev.speedAlong side) w := by sorry

theorem impulseIn_endpointDiff (side : Dir) (w : ImpulseWindow) :
    impulseIn .endpointDiff side w = (wLast w).speedAlong side - w.first.speedAlong side := by
  sorry

theorem impulsePre_endpointDiff (side : Dir) (prev : ImpulseLeg) (w : ImpulseWindow)
    (adj : prev.followedBy w.first) :
    impulsePre .endpointDiff side prev w adj =
      (wLast w).speedAlong side - prev.speedAlong side := by sorry

theorem impulseZero_endpointDiff (side : Dir) (v0 : ℚ) (w : ImpulseWindow) :
    impulseZero .endpointDiff side v0 w = (wLast w).speedAlong side - v0 := by sorry

theorem impulseZero_endpointDiff_eq_in_add (side : Dir) (v0 : ℚ) (w : ImpulseWindow) :
    impulseZero .endpointDiff side v0 w =
      (w.first.speedAlong side - v0) + impulseIn .endpointDiff side w := by sorry

theorem impulseZero_posVar_eq_in_add (side : Dir) (v0 : ℚ) (w : ImpulseWindow) :
    impulseZero .posVar side v0 w =
      max (w.first.speedAlong side - v0) 0 + impulseIn .posVar side w := by sorry

theorem impulseIn_single (kind : ReadingKind) (side : Dir) (w : ImpulseWindow)
    (h : w.rest = []) : impulseIn kind side w = 0 := by sorry

theorem impulseZero_single_endpointDiff (side : Dir) (v0 : ℚ) (w : ImpulseWindow)
    (h : w.rest = []) :
    impulseZero .endpointDiff side v0 w = w.first.speedAlong side - v0 := by sorry

theorem impulseFromRest_terminalSpeed (side : Dir) (w : ImpulseWindow) :
    (impulseFromRest side w).terminalSpeed = (wLast w).speedAlong side := by sorry

theorem impulseFromRest_positiveVariation (side : Dir) (w : ImpulseWindow) :
    (impulseFromRest side w).positiveVariation = readSamples .posVar 0 (speeds side w) := by sorry

/-! ## 四、左闭约定下相邻窗可加 -/

theorem isConcat_adjacent {w w₁ w₂ : ImpulseWindow} (h : IsConcat w w₁ w₂) :
    (wLast w₁).followedBy w₂.first := by sorry

theorem impulseIn_concat (kind : ReadingKind) (side : Dir) {w w₁ w₂ : ImpulseWindow}
    (h : IsConcat w w₁ w₂) :
    impulseIn kind side w =
      impulseIn kind side w₁ + impulsePre kind side (wLast w₁) w₂ (isConcat_adjacent h) := by sorry

theorem impulseZero_concat (kind : ReadingKind) (side : Dir) (v0 : ℚ) {w w₁ w₂ : ImpulseWindow}
    (h : IsConcat w w₁ w₂) :
    impulseZero kind side v0 w =
      impulseZero kind side v0 w₁ + impulsePre kind side (wLast w₁) w₂ (isConcat_adjacent h) := by
  sorry

theorem impulsePre_concat (kind : ReadingKind) (side : Dir) (prev : ImpulseLeg)
    {w w₁ w₂ : ImpulseWindow} (h : IsConcat w w₁ w₂)
    (adj : prev.followedBy w.first) (adj₁ : prev.followedBy w₁.first) :
    impulsePre kind side prev w adj =
      impulsePre kind side prev w₁ adj₁ +
        impulsePre kind side (wLast w₁) w₂ (isConcat_adjacent h) := by sorry

/-! ## 五、端点三难 -/

theorem endpoint_trilemma (F : ImpulseWindow → ℚ)
    (additive : ∀ w w₁ w₂ : ImpulseWindow, IsConcat w w₁ w₂ → F w = F w₁ + F w₂)
    (single : ∀ w : ImpulseWindow, w.rest = [] → F w = 0) : ∀ w, F w = 0 := by sorry

theorem additive_determined_by_singles (F G : ImpulseWindow → ℚ)
    (hF : ∀ w w₁ w₂ : ImpulseWindow, IsConcat w w₁ w₂ → F w = F w₁ + F w₂)
    (hG : ∀ w w₁ w₂ : ImpulseWindow, IsConcat w w₁ w₂ → G w = G w₁ + G w₂)
    (single : ∀ w : ImpulseWindow, w.rest = [] → F w = G w) : ∀ w, F w = G w := by sorry

theorem speed_sum_additive (side : Dir) (w w₁ w₂ : ImpulseWindow) (h : IsConcat w w₁ w₂) :
    (speeds side w).sum = (speeds side w₁).sum + (speeds side w₂).sum := by sorry

/-! ## 六、从静止起算：正变差不小于峰值速度 -/

theorem fromRest_positiveVariation_nonneg (side : Dir) (w : ImpulseWindow) :
    0 ≤ (impulseFromRest side w).positiveVariation := by sorry

theorem fromRest_terminal_le_positiveVariation (side : Dir) (w : ImpulseWindow) :
    (impulseFromRest side w).terminalSpeed ≤ (impulseFromRest side w).positiveVariation := by sorry

theorem fromRest_peak_le_positiveVariation (side : Dir) (w : ImpulseWindow) :
    ∀ l ∈ w.first :: w.rest, l.speedAlong side ≤ (impulseFromRest side w).positiveVariation := by
  sorry

theorem fromRest_positiveVariation_of_unimodal (side : Dir) (w : ImpulseWindow)
    (up down : List ℚ) (hsplit : speeds side w = up ++ down)
    (hup : ((0 : ℚ) :: up).IsChain (· ≤ ·))
    (hdown : (up.getLastD 0 :: down).IsChain (· ≥ ·)) :
    (impulseFromRest side w).positiveVariation = up.getLastD 0 := by sorry

/-! ## 七、端点差读数对端价线性 -/

theorem impulseZero_endpointDiff_linear (side : Dir) (a b v v₁ v₂ : ℚ)
    (w w₁ w₂ : ImpulseWindow) (hv : v = a * v₁ + b * v₂)
    (hlast : (wLast w).speedAlong side =
      a * (wLast w₁).speedAlong side + b * (wLast w₂).speedAlong side) :
    impulseZero .endpointDiff side v w =
      a * impulseZero .endpointDiff side v₁ w₁ + b * impulseZero .endpointDiff side v₂ w₂ := by
  sorry

theorem impulseIn_endpointDiff_linear (side : Dir) (a b : ℚ) (w w₁ w₂ : ImpulseWindow)
    (hfirst : w.first.speedAlong side =
      a * w₁.first.speedAlong side + b * w₂.first.speedAlong side)
    (hlast : (wLast w).speedAlong side =
      a * (wLast w₁).speedAlong side + b * (wLast w₂).speedAlong side) :
    impulseIn .endpointDiff side w =
      a * impulseIn .endpointDiff side w₁ + b * impulseIn .endpointDiff side w₂ := by sorry

theorem impulseZero_posVar_linear_of_speeds (side : Dir) (a : ℚ) (ha : 0 ≤ a) (v0 : ℚ)
    (w w₁ : ImpulseWindow) (h : speeds side w = (speeds side w₁).map (a * ·)) :
    impulseZero .posVar side (a * v0) w = a * impulseZero .posVar side v0 w₁ := by sorry

end Chan.Proofs.StructImpulseBasics
