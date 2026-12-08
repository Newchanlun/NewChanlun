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

/-! ## 五、端点三难：单段取零的量词决定是否有三个独立条件 -/

abbrev EndpointReading := ℚ → ImpulseWindow → ℚ

def WindowLocal (F : EndpointReading) : Prop :=
  ∀ (u v : ℚ) (w : ImpulseWindow), F u w = F v w

def CutAdditive (side : Dir) (F : EndpointReading) : Prop :=
  ∀ (u : ℚ) (w w₁ w₂ : ImpulseWindow), IsConcat w w₁ w₂ →
    F u w = F u w₁ + F ((wLast w₁).speedAlong side) w₂

/-- none 检查所有来速；some s 只检查单段以 s 对该段给出的速度起算。 -/
def SingleZero (test : Option (ImpulseLeg → ℚ)) (F : EndpointReading) : Prop :=
  ∀ (u : ℚ) (w : ImpulseWindow), w.rest = [] →
    test.elim True (fun s => u = s w.first) → F u w = 0

theorem endpoint_trilemma (side : Dir) (test : Option (ImpulseLeg → ℚ))
    (F : EndpointReading) (hL : WindowLocal F) (hA : CutAdditive side F)
    (hS : SingleZero test F) : ∀ (u : ℚ) (w : ImpulseWindow), F u w = 0 := by sorry

/-- 按所有来速检查单段时，局部性是冗余前提。 -/
theorem cutAdditive_all_singles_zero (side : Dir) (F : EndpointReading)
    (hA : CutAdditive side F) (hS : SingleZero none F) :
    ∀ (u : ℚ) (w : ImpulseWindow), F u w = 0 := by sorry

theorem single_scopes_agree_on_local (F : EndpointReading) (s : ImpulseLeg → ℚ)
    (hL : WindowLocal F) : SingleZero (some s) F ↔ SingleZero none F := by sorry

theorem inside_profile (k : ReadingKind) (d : Dir) :
    let F : EndpointReading := fun _ => impulseIn k d
    WindowLocal F ∧ SingleZero none F ∧ ¬ CutAdditive d F := by sorry

/-- 每段的投影速度等于该单段由零起算的端点差；逐段相加。 -/
def sumSingles (d : Dir) : EndpointReading := fun _ w => (speeds d w).sum

theorem sumSingles_profile (d : Dir) (test : Option (ImpulseLeg → ℚ)) :
    WindowLocal (sumSingles d) ∧ CutAdditive d (sumSingles d) ∧
      ¬ SingleZero test (sumSingles d) := by sorry

theorem incoming_profile (k : ReadingKind) (d : Dir) :
    let F := impulseZero k d
    CutAdditive d F ∧ SingleZero (some (fun l => l.speedAlong d)) F ∧
      ¬ WindowLocal F ∧ ¬ SingleZero none F := by sorry

theorem fixed_rest_profile (k : ReadingKind) (d : Dir) (test : Option (ImpulseLeg → ℚ)) :
    let F : EndpointReading := fun _ => impulseZero k d 0
    WindowLocal F ∧ ¬ CutAdditive d F ∧ ¬ SingleZero test F := by sorry

/-- 任意指定起速 s：逐段扣去该段从 s 起算的端点差。 -/
def compensated (d : Dir) (s : ImpulseLeg → ℚ) : EndpointReading := fun u w =>
  impulseZero .endpointDiff d u w -
    ((w.first :: w.rest).map (fun l => l.speedAlong d - s l)).sum

theorem compensated_profile (d : Dir) (s : ImpulseLeg → ℚ) :
    CutAdditive d (compensated d s) ∧ SingleZero (some s) (compensated d s) ∧
      ¬ WindowLocal (compensated d s) := by sorry

/-- 以前驱速度求值即原 impulsePre，见 impulsePre_eq_impulseZero；
    以首速求值即窗内读数。 -/
theorem incoming_at_first (k : ReadingKind) (d : Dir) (w : ImpulseWindow) :
    impulseZero k d (w.first.speedAlong d) w = impulseIn k d w := by sorry

theorem incoming_same_value_iff (k : ReadingKind) (d : Dir) (u v : ℚ) (w : ImpulseWindow) :
    impulseZero k d u w = impulseZero k d v w ↔
      match k with
      | .endpointDiff => u = v
      | .posVar => max (w.first.speedAlong d - u) 0 = max (w.first.speedAlong d - v) 0 := by sorry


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

/-- 窗内确有非负峰值时，单峰正变差等于该段速度本身，不只是加零样本后的峰。 -/
theorem fromRest_positiveVariation_eq_peak_of_unimodal (side : Dir) (w : ImpulseWindow)
    (up down : List ℚ) (hsplit : speeds side w = up ++ down)
    (hup : ((0 : ℚ) :: up).IsChain (· ≤ ·))
    (hdown : (up.getLastD 0 :: down).IsChain (· ≥ ·))
    (peak : ImpulseLeg) (hmem : peak ∈ w.first :: w.rest)
    (hmax : ∀ l ∈ w.first :: w.rest, l.speedAlong side ≤ peak.speedAlong side)
    (hpeak : 0 ≤ peak.speedAlong side) :
    (impulseFromRest side w).positiveVariation = peak.speedAlong side := by sorry

/-! ## 七、固定组合型的端价线性与正变差分片 -/

/-- 结构方向及时间跨度固定；只有端价参与线性组合，包络不必相同。 -/
def LegPriceMix (a b : ℚ) (l l₁ l₂ : ImpulseLeg) : Prop :=
  l.seg.dir = l₁.seg.dir ∧ l.seg.dir = l₂.seg.dir ∧
  l.seg.source = l₁.seg.source ∧ l.seg.source = l₂.seg.source ∧
  l.prices.entry = a * l₁.prices.entry + b * l₂.prices.entry ∧
  l.prices.exit = a * l₁.prices.exit + b * l₂.prices.exit

/-- 同一段数，同位置的段分别满足 `LegPriceMix`。 -/
def WindowPriceMix (a b : ℚ) (w w₁ w₂ : ImpulseWindow) : Prop :=
  w.rest.length = w₁.rest.length ∧ w.rest.length = w₂.rest.length ∧
  ∀ t ∈ (w.first :: w.rest).zip ((w₁.first :: w₁.rest).zip (w₂.first :: w₂.rest)),
    LegPriceMix a b t.1 t.2.1 t.2.2

/-- 从基速出发，包含基速到首样本的增量。 -/
def speedIncrements (v : ℚ) (xs : List ℚ) : List ℚ :=
  List.zipWith (· - ·) xs (v :: xs)

theorem impulseZero_endpointDiff_linear (side : Dir) (a b v v₁ v₂ : ℚ)
    (w w₁ w₂ : ImpulseWindow) (hv : v = a * v₁ + b * v₂)
    (hmix : WindowPriceMix a b w w₁ w₂) :
    impulseZero .endpointDiff side v w =
      a * impulseZero .endpointDiff side v₁ w₁ + b * impulseZero .endpointDiff side v₂ w₂ := by sorry

theorem impulseIn_endpointDiff_linear (side : Dir) (a b : ℚ) (w w₁ w₂ : ImpulseWindow)
    (hmix : WindowPriceMix a b w w₁ w₂) :
    impulseIn .endpointDiff side w =
      a * impulseIn .endpointDiff side w₁ + b * impulseIn .endpointDiff side w₂ := by sorry

theorem impulsePre_endpointDiff_linear (side : Dir) (a b : ℚ) (w w₁ w₂ : ImpulseWindow)
    (p p₁ p₂ : ImpulseLeg) (hp : LegPriceMix a b p p₁ p₂)
    (adj : p.followedBy w.first) (adj₁ : p₁.followedBy w₁.first) (adj₂ : p₂.followedBy w₂.first)
    (hmix : WindowPriceMix a b w w₁ w₂) :
    impulsePre .endpointDiff side p w adj =
      a * impulsePre .endpointDiff side p₁ w₁ adj₁ + b * impulsePre .endpointDiff side p₂ w₂ adj₂ := by sorry

theorem impulseZero_posVar_linear_on_common_branch (side : Dir) (a b v v₁ v₂ : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w w₁ w₂ : ImpulseWindow)
    (hv : v = a * v₁ + b * v₂) (hmix : WindowPriceMix a b w w₁ w₂)
    (hbranch : ∀ t ∈ (speedIncrements v₁ (speeds side w₁)).zip
      (speedIncrements v₂ (speeds side w₂)),
      (0 ≤ t.1 ∧ 0 ≤ t.2) ∨ (t.1 ≤ 0 ∧ t.2 ≤ 0)) :
    impulseZero .posVar side v w =
      a * impulseZero .posVar side v₁ w₁ + b * impulseZero .posVar side v₂ w₂ := by sorry

end Chan.Proofs.StructImpulseBasics
