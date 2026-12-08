module

public import Chan.Defs.Dynamics.StructImpulse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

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

/-- 每段的投影速度等于该单段由零起算的端点差；逐段相加。 -/
def sumSingles (d : Dir) : EndpointReading := fun _ w => (speeds d w).sum

/-- 任意指定起速 s：逐段扣去该段从 s 起算的端点差。 -/
def compensated (d : Dir) (s : ImpulseLeg → ℚ) : EndpointReading := fun u w =>
  impulseZero .endpointDiff d u w -
    ((w.first :: w.rest).map (fun l => l.speedAlong d - s l)).sum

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

end Chan.Proofs.StructImpulseBasics

end

public section

namespace Chan.Proofs.StructImpulseBasics

open Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Dynamics

/-! ## 私有辅助引理 -/

private theorem posVar_foldl_shift (first acc : ℚ) (rest : List ℚ) :
    (rest.foldl (fun (st : ℚ × ℚ) x => (x, st.2 + max (x - st.1) 0)) (first, acc)).2 =
      acc + (rest.foldl (fun (st : ℚ × ℚ) x => (x, st.2 + max (x - st.1) 0)) (first, 0)).2 := by
  induction rest generalizing first acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih x (acc + max (x - first) 0), ih x (0 + max (x - first) 0)]
    ring

private theorem getLastD_map {α β : Type _} (f : α → β) (a : α) (xs : List α) :
    (xs.map f).getLastD (f a) = f (xs.getLastD a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.getLastD_cons]
    exact ih x

private theorem getLastD_append_cons {α : Type _} (d y : α) (xs ys : List α) :
    (xs ++ y :: ys).getLastD d = ys.getLastD y := by
  induction xs generalizing d with
  | nil => exact List.getLastD_cons
  | cons x xs ih =>
    simp only [List.cons_append, List.getLastD_cons]
    exact ih x

/-! ## 一、采样读数 `readSamples` 的代数 -/

theorem readSamples_nil (kind : ReadingKind) (first : ℚ) : readSamples kind first [] = 0 := by
  cases kind <;> simp [readSamples]

theorem readSamples_endpointDiff_eq (first : ℚ) (rest : List ℚ) :
    readSamples .endpointDiff first rest = rest.getLastD first - first := rfl

theorem readSamples_posVar_cons (first x : ℚ) (rest : List ℚ) :
    readSamples .posVar first (x :: rest) = max (x - first) 0 + readSamples .posVar x rest := by
  simp only [readSamples, List.foldl_cons, zero_add]
  exact posVar_foldl_shift x (max (x - first) 0) rest

theorem readSamples_endpointDiff_cons (first x : ℚ) (rest : List ℚ) :
    readSamples .endpointDiff first (x :: rest) =
      (x - first) + readSamples .endpointDiff x rest := by
  simp only [readSamples, List.getLastD_cons]
  ring

theorem readSamples_posVar_nonneg (first : ℚ) (rest : List ℚ) :
    0 ≤ readSamples .posVar first rest := by
  induction rest generalizing first with
  | nil => simp [readSamples_nil]
  | cons x xs ih =>
    rw [readSamples_posVar_cons]
    have h1 : (0 : ℚ) ≤ max (x - first) 0 := le_max_right _ _
    have h2 : 0 ≤ readSamples .posVar x xs := ih x
    linarith

theorem readSamples_endpointDiff_le_posVar (first : ℚ) (rest : List ℚ) :
    readSamples .endpointDiff first rest ≤ readSamples .posVar first rest := by
  induction rest generalizing first with
  | nil => simp [readSamples_nil]
  | cons x xs ih =>
    rw [readSamples_endpointDiff_cons, readSamples_posVar_cons]
    have h1 : x - first ≤ max (x - first) 0 := le_max_left _ _
    have h2 := ih x
    linarith

theorem readSamples_split (kind : ReadingKind) (first y : ℚ) (xs ys : List ℚ) :
    readSamples kind first (xs ++ y :: ys) =
      readSamples kind first (xs ++ [y]) + readSamples kind y ys := by
  cases kind with
  | endpointDiff =>
    simp only [readSamples, getLastD_append_cons, List.getLastD_nil]
    ring
  | posVar =>
    induction xs generalizing first with
    | nil =>
      simp only [List.nil_append, readSamples_posVar_cons, readSamples_nil, add_zero]
    | cons x xs ih =>
      simp only [List.cons_append, readSamples_posVar_cons]
      rw [ih x]
      ring

theorem readSamples_snoc_endpointDiff (first y : ℚ) (xs : List ℚ) :
    readSamples .endpointDiff first (xs ++ [y]) =
      readSamples .endpointDiff first xs + (y - xs.getLastD first) := by
  simp only [readSamples, getLastD_append_cons, List.getLastD_nil]
  ring

theorem readSamples_snoc_posVar (first y : ℚ) (xs : List ℚ) :
    readSamples .posVar first (xs ++ [y]) =
      readSamples .posVar first xs + max (y - xs.getLastD first) 0 := by
  induction xs generalizing first with
  | nil =>
    simp only [List.nil_append, List.getLastD_nil, readSamples_posVar_cons, readSamples_nil,
      add_zero, zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, List.getLastD_cons, readSamples_posVar_cons]
    rw [ih x]
    ring

theorem readSamples_shift (kind : ReadingKind) (first c : ℚ) (rest : List ℚ) :
    readSamples kind (first + c) (rest.map (· + c)) = readSamples kind first rest := by
  cases kind with
  | endpointDiff =>
    simp only [readSamples, getLastD_map (· + c) first rest]
    ring
  | posVar =>
    induction rest generalizing first with
    | nil => simp [readSamples_nil]
    | cons x xs ih =>
      simp only [List.map_cons, readSamples_posVar_cons, ih x]
      have hsub : x + c - (first + c) = x - first := by ring
      rw [hsub]

theorem readSamples_scale (kind : ReadingKind) (first a : ℚ) (rest : List ℚ) (ha : 0 ≤ a) :
    readSamples kind (a * first) (rest.map (a * ·)) = a * readSamples kind first rest := by
  cases kind with
  | endpointDiff =>
    simp only [readSamples, getLastD_map (a * ·) first rest]
    ring
  | posVar =>
    induction rest generalizing first with
    | nil => simp [readSamples_nil]
    | cons x xs ih =>
      simp only [List.map_cons, readSamples_posVar_cons, ih x]
      have hmax : max (a * x - a * first) 0 = a * max (x - first) 0 := by
        rcases le_or_gt (x - first) 0 with h | h
        · have h1 : a * x - a * first ≤ 0 := by nlinarith
          rw [max_eq_right h1, max_eq_right h, mul_zero]
        · have h1 : 0 ≤ a * x - a * first := by nlinarith
          rw [max_eq_left h1, max_eq_left (le_of_lt h)]
          ring
      rw [hmax]
      ring

theorem readSamples_endpointDiff_linear (a b f₁ f₂ : ℚ) (r₁ r₂ : List ℚ)
    (h : r₁.length = r₂.length) :
    readSamples .endpointDiff (a * f₁ + b * f₂) (List.zipWith (fun x y => a * x + b * y) r₁ r₂) =
      a * readSamples .endpointDiff f₁ r₁ + b * readSamples .endpointDiff f₂ r₂ := by
  induction r₁ generalizing f₁ f₂ r₂ with
  | nil =>
    cases r₂ with
    | nil => simp [readSamples_nil]
    | cons _ _ => simp at h
  | cons x₁ r₁ ih =>
    cases r₂ with
    | nil => simp at h
    | cons x₂ r₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, readSamples_endpointDiff_cons]
      rw [ih x₁ x₂ r₂ h]
      ring

theorem readSamples_posVar_subadditive (f₁ f₂ : ℚ) (r₁ r₂ : List ℚ) (h : r₁.length = r₂.length) :
    readSamples .posVar (f₁ + f₂) (List.zipWith (· + ·) r₁ r₂) ≤
      readSamples .posVar f₁ r₁ + readSamples .posVar f₂ r₂ := by
  induction r₁ generalizing f₁ f₂ r₂ with
  | nil =>
    cases r₂ with
    | nil => simp [readSamples_nil]
    | cons _ _ => simp at h
  | cons x₁ r₁ ih =>
    cases r₂ with
    | nil => simp at h
    | cons x₂ r₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.zipWith_cons_cons, readSamples_posVar_cons]
      have hstep : max (x₁ + x₂ - (f₁ + f₂)) 0 ≤ max (x₁ - f₁) 0 + max (x₂ - f₂) 0 := by
        apply max_le
        · have h1 : x₁ - f₁ ≤ max (x₁ - f₁) 0 := le_max_left _ _
          have h2 : x₂ - f₂ ≤ max (x₂ - f₂) 0 := le_max_left _ _
          linarith
        · have h1 : (0 : ℚ) ≤ max (x₁ - f₁) 0 := le_max_right _ _
          have h2 : (0 : ℚ) ≤ max (x₂ - f₂) 0 := le_max_right _ _
          linarith
      have hrest := ih x₁ x₂ r₂ h
      linarith

theorem readSamples_posVar_ge_sample (first : ℚ) (rest : List ℚ) :
    ∀ x ∈ rest, x - first ≤ readSamples .posVar first rest := by
  induction rest generalizing first with
  | nil =>
    intro x hx
    simp at hx
  | cons y ys ih =>
    intro x hx
    rw [readSamples_posVar_cons]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · have h1 : x - first ≤ max (x - first) 0 := le_max_left _ _
      have h2 := readSamples_posVar_nonneg x ys
      linarith
    · have h1 : y - first ≤ max (y - first) 0 := le_max_left _ _
      have h2 := ih y x hmem
      linarith

theorem readSamples_posVar_of_monotone (first : ℚ) (rest : List ℚ)
    (h : (first :: rest).IsChain (· ≤ ·)) :
    readSamples .posVar first rest = readSamples .endpointDiff first rest := by
  induction rest generalizing first with
  | nil => simp [readSamples_nil]
  | cons x xs ih =>
    rw [List.isChain_cons_cons] at h
    rw [readSamples_posVar_cons, readSamples_endpointDiff_cons, ih x h.2]
    have hge : 0 ≤ x - first := sub_nonneg.mpr h.1
    rw [max_eq_left hge]

theorem readSamples_posVar_of_antitone (first : ℚ) (rest : List ℚ)
    (h : (first :: rest).IsChain (· ≥ ·)) : readSamples .posVar first rest = 0 := by
  induction rest generalizing first with
  | nil => simp [readSamples_nil]
  | cons x xs ih =>
    rw [List.isChain_cons_cons] at h
    rw [readSamples_posVar_cons, ih x h.2]
    have hle : x - first ≤ 0 := sub_nonpos.mpr h.1
    rw [max_eq_right hle, add_zero]

theorem readSamples_posVar_of_unimodal (first : ℚ) (up down : List ℚ)
    (hup : (first :: up).IsChain (· ≤ ·)) (hdown : (up.getLastD first :: down).IsChain (· ≥ ·)) :
    readSamples .posVar first (up ++ down) = up.getLastD first - first := by
  cases down with
  | nil =>
    rw [List.append_nil, readSamples_posVar_of_monotone first up hup, readSamples_endpointDiff_eq]
  | cons d ds =>
    rw [List.isChain_cons_cons] at hdown
    rw [readSamples_split, readSamples_snoc_posVar,
      readSamples_posVar_of_monotone first up hup, readSamples_endpointDiff_eq,
      readSamples_posVar_of_antitone d ds hdown.2]
    have hle : d - up.getLastD first ≤ 0 := sub_nonpos.mpr hdown.1
    rw [max_eq_right hle]
    ring

/-! ## 二、段速度 -/

theorem segSlope_mul_elapsed (s : Seg ℚ) (p : DirectedEndpoints s)
    (h : s.source.first < s.source.last) :
    segSlope s p h * ((s.source.last - s.source.first : Nat) : ℚ) = p.exit - p.entry := by
  unfold segSlope
  have hpos : (0 : ℚ) < ((s.source.last - s.source.first : Nat) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt h
  exact div_mul_cancel₀ _ (ne_of_gt hpos)

theorem segSlope_pos_iff (s : Seg ℚ) (p : DirectedEndpoints s)
    (h : s.source.first < s.source.last) : 0 < segSlope s p h ↔ p.entry < p.exit := by
  have hpos : (0 : ℚ) < ((s.source.last - s.source.first : Nat) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt h
  have hmul := segSlope_mul_elapsed s p h
  constructor <;> intro h' <;> nlinarith

theorem segSlope_eq_seg_prices (s : Seg ℚ) (p : DirectedEndpoints s)
    (h : s.source.first < s.source.last) :
    segSlope s p h = (s.exit - s.entry) / ((s.source.last - s.source.first : Nat) : ℚ) := by
  unfold segSlope
  rw [p.bound.1, p.bound.2]

theorem speedAlong_down (leg : ImpulseLeg) : leg.speedAlong .down = - leg.speedAlong .up := rfl

theorem speedAlong_flip (leg : ImpulseLeg) (side : Dir) :
    leg.speedAlong side.flip = - leg.speedAlong side := by
  cases side <;> simp [ImpulseLeg.speedAlong, Dir.flip, orientValue]

theorem speedAlong_linear (side : Dir) (l l₁ l₂ : ImpulseLeg) (a b : ℚ)
    (hs₁ : l.seg.source = l₁.seg.source) (hs₂ : l.seg.source = l₂.seg.source)
    (hen : l.prices.entry = a * l₁.prices.entry + b * l₂.prices.entry)
    (hex : l.prices.exit = a * l₁.prices.exit + b * l₂.prices.exit) :
    l.speedAlong side = a * l₁.speedAlong side + b * l₂.speedAlong side := by
  cases side <;>
    simp only [ImpulseLeg.speedAlong, orientValue, segSlope, ← hs₁, ← hs₂, hen, hex] <;>
    ring

/-! ## 三、三种读数的望远镜式与相互关系 -/

theorem impulseIn_eq_readSamples (kind : ReadingKind) (side : Dir) (w : ImpulseWindow) :
    impulseIn kind side w =
      readSamples kind (w.first.speedAlong side) ((speeds side w).tail) := rfl

theorem impulseZero_eq_readSamples (kind : ReadingKind) (side : Dir) (v0 : ℚ) (w : ImpulseWindow) :
    impulseZero kind side v0 w = readSamples kind v0 (speeds side w) := rfl

theorem impulsePre_eq_impulseZero (kind : ReadingKind) (side : Dir) (prev : ImpulseLeg)
    (w : ImpulseWindow) (adj : prev.followedBy w.first) :
    impulsePre kind side prev w adj = impulseZero kind side (prev.speedAlong side) w := rfl

theorem impulseIn_endpointDiff (side : Dir) (w : ImpulseWindow) :
    impulseIn .endpointDiff side w = (wLast w).speedAlong side - w.first.speedAlong side := by
  rw [impulseIn_eq_readSamples, readSamples_endpointDiff_eq]
  simp only [speeds, List.map_cons, List.tail_cons, wLast]
  rw [getLastD_map (·.speedAlong side) w.first w.rest]

theorem impulseZero_endpointDiff (side : Dir) (v0 : ℚ) (w : ImpulseWindow) :
    impulseZero .endpointDiff side v0 w = (wLast w).speedAlong side - v0 := by
  rw [impulseZero_eq_readSamples, readSamples_endpointDiff_eq]
  simp only [speeds, List.map_cons, List.getLastD_cons, wLast]
  rw [getLastD_map (·.speedAlong side) w.first w.rest]

theorem impulsePre_endpointDiff (side : Dir) (prev : ImpulseLeg) (w : ImpulseWindow)
    (adj : prev.followedBy w.first) :
    impulsePre .endpointDiff side prev w adj =
      (wLast w).speedAlong side - prev.speedAlong side := by
  rw [impulsePre_eq_impulseZero, impulseZero_endpointDiff]

theorem impulseZero_endpointDiff_eq_in_add (side : Dir) (v0 : ℚ) (w : ImpulseWindow) :
    impulseZero .endpointDiff side v0 w =
      (w.first.speedAlong side - v0) + impulseIn .endpointDiff side w := by
  rw [impulseZero_endpointDiff, impulseIn_endpointDiff]
  ring

theorem impulseZero_posVar_eq_in_add (side : Dir) (v0 : ℚ) (w : ImpulseWindow) :
    impulseZero .posVar side v0 w =
      max (w.first.speedAlong side - v0) 0 + impulseIn .posVar side w := by
  rw [impulseZero_eq_readSamples, speeds, List.map_cons, readSamples_posVar_cons,
    impulseIn_eq_readSamples]
  rfl

theorem impulseIn_single (kind : ReadingKind) (side : Dir) (w : ImpulseWindow)
    (h : w.rest = []) : impulseIn kind side w = 0 := by
  simp [impulseIn, h, readSamples_nil]

theorem impulseZero_single_endpointDiff (side : Dir) (v0 : ℚ) (w : ImpulseWindow)
    (h : w.rest = []) :
    impulseZero .endpointDiff side v0 w = w.first.speedAlong side - v0 := by
  simp [impulseZero_endpointDiff, wLast, h]

theorem impulseFromRest_terminalSpeed (side : Dir) (w : ImpulseWindow) :
    (impulseFromRest side w).terminalSpeed = (wLast w).speedAlong side := by
  simp [impulseFromRest, impulseZero_endpointDiff]

theorem impulseFromRest_positiveVariation (side : Dir) (w : ImpulseWindow) :
    (impulseFromRest side w).positiveVariation = readSamples .posVar 0 (speeds side w) := rfl

end Chan.Proofs.StructImpulseBasics

end
