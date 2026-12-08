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

theorem impulsePre_endpointDiff (side : Dir) (prev : ImpulseLeg) (w : ImpulseWindow)
    (adj : prev.followedBy w.first) :
    impulsePre .endpointDiff side prev w adj =
      (wLast w).speedAlong side - prev.speedAlong side := by
  rw [impulsePre_eq_impulseZero, impulseZero_eq_readSamples, readSamples_endpointDiff_eq]
  simp only [speeds, List.map_cons, List.getLastD_cons, wLast]
  rw [getLastD_map (·.speedAlong side) w.first w.rest]

theorem impulseZero_endpointDiff (side : Dir) (v0 : ℚ) (w : ImpulseWindow) :
    impulseZero .endpointDiff side v0 w = (wLast w).speedAlong side - v0 := by
  rw [impulseZero_eq_readSamples, readSamples_endpointDiff_eq]
  simp only [speeds, List.map_cons, List.getLastD_cons, wLast]
  rw [getLastD_map (·.speedAlong side) w.first w.rest]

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

/-! ## 四、左闭约定下相邻窗可加 -/

private theorem isChain_getLastD_rel {α : Type _} {R : α → α → Prop} {a b : α} {xs ys : List α}
    (hc : (a :: (xs ++ b :: ys)).IsChain R) : R (xs.getLastD a) b := by
  induction xs generalizing a with
  | nil =>
    exact (List.isChain_cons_cons.mp hc).1
  | cons x xs ih =>
    simp only [List.cons_append, List.getLastD_cons] at hc ⊢
    exact ih (List.isChain_cons_cons.mp hc).2

private theorem readSamples_append (kind : ReadingKind) (first : ℚ) (xs ys : List ℚ) :
    readSamples kind first (xs ++ ys) =
      readSamples kind first xs + readSamples kind (xs.getLastD first) ys := by
  cases ys with
  | nil =>
    simp [readSamples_nil]
  | cons y ys =>
    rw [readSamples_split]
    cases kind with
    | endpointDiff =>
      rw [readSamples_snoc_endpointDiff, readSamples_endpointDiff_cons]
      ring
    | posVar =>
      rw [readSamples_snoc_posVar, readSamples_posVar_cons]
      ring

theorem isConcat_adjacent {w w₁ w₂ : ImpulseWindow} (h : IsConcat w w₁ w₂) :
    (wLast w₁).followedBy w₂.first := by
  have hc := w.connected
  rw [h.1, h.2] at hc
  exact isChain_getLastD_rel hc

theorem impulseIn_concat (kind : ReadingKind) (side : Dir) {w w₁ w₂ : ImpulseWindow}
    (h : IsConcat w w₁ w₂) :
    impulseIn kind side w =
      impulseIn kind side w₁ + impulsePre kind side (wLast w₁) w₂ (isConcat_adjacent h) := by
  unfold impulseIn impulsePre
  rw [h.1, h.2, List.map_append, readSamples_append]
  rw [getLastD_map (·.speedAlong side) w₁.first w₁.rest]
  rfl

theorem impulseZero_concat (kind : ReadingKind) (side : Dir) (v0 : ℚ) {w w₁ w₂ : ImpulseWindow}
    (h : IsConcat w w₁ w₂) :
    impulseZero kind side v0 w =
      impulseZero kind side v0 w₁ + impulsePre kind side (wLast w₁) w₂ (isConcat_adjacent h) := by
  unfold impulseZero impulsePre
  have hlist : w.first :: w.rest = (w₁.first :: w₁.rest) ++ (w₂.first :: w₂.rest) := by
    simp [h.1, h.2]
  rw [hlist, List.map_append, readSamples_append]
  simp only [List.map_cons, List.getLastD_cons]
  rw [getLastD_map (·.speedAlong side) w₁.first w₁.rest]
  rfl

theorem impulsePre_concat (kind : ReadingKind) (side : Dir) (prev : ImpulseLeg)
    {w w₁ w₂ : ImpulseWindow} (h : IsConcat w w₁ w₂)
    (adj : prev.followedBy w.first) (adj₁ : prev.followedBy w₁.first) :
    impulsePre kind side prev w adj =
      impulsePre kind side prev w₁ adj₁ +
        impulsePre kind side (wLast w₁) w₂ (isConcat_adjacent h) := by
  rw [impulsePre_eq_impulseZero, impulsePre_eq_impulseZero,
    impulseZero_concat kind side (prev.speedAlong side) h]

/-! ## 五、端点三难：单段取零的量词决定是否有三个独立条件 -/

private def mkUnitLeg (d : Dir) (a b : Nat) (hab : a < b) (p q : ℚ) : ImpulseLeg :=
  let s := Seg.ofBounds d ⟨min p q, max p q, min_le_max⟩ ⟨a, b, Nat.le_of_lt hab⟩ p q
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
  ⟨s, DirectedEndpoints.fromSeg s, hab⟩

private def mkSingleWin (l : ImpulseLeg) : ImpulseWindow :=
  ⟨l, [], List.IsChain.singleton l⟩

private def testLeg1 (d : Dir) : ImpulseLeg :=
  match d with
  | .up => mkUnitLeg .down 0 1 (by decide) 2 0
  | .down => mkUnitLeg .down 0 1 (by decide) 0 2

private def testLeg2 (d : Dir) : ImpulseLeg :=
  match d with
  | .up => mkUnitLeg .up 1 2 (by decide) 0 1
  | .down => mkUnitLeg .up 1 2 (by decide) 1 0

private def testWin (d : Dir) : ImpulseWindow :=
  ⟨testLeg1 d, [testLeg2 d], by
    cases d <;> simp [testLeg1, testLeg2, mkUnitLeg, ImpulseLeg.followedBy, Seg.ofBounds]⟩

private theorem testLeg1_speed (d : Dir) : (testLeg1 d).speedAlong d = -2 := by
  cases d <;>
    simp only [testLeg1, mkUnitLeg, ImpulseLeg.speedAlong, orientValue, segSlope,
      DirectedEndpoints.fromSeg, Seg.ofBounds] <;>
    norm_num

private theorem testLeg2_speed (d : Dir) : (testLeg2 d).speedAlong d = 1 := by
  cases d <;>
    simp only [testLeg2, mkUnitLeg, ImpulseLeg.speedAlong, orientValue, segSlope,
      DirectedEndpoints.fromSeg, Seg.ofBounds] <;>
    norm_num

private theorem cutAdditive_all_singles_zero_aux (side : Dir) (F : EndpointReading)
    (hA : CutAdditive side F) (hS : SingleZero none F) :
    ∀ (rest : List ImpulseLeg) (first : ImpulseLeg)
      (hconn : (first :: rest).IsChain ImpulseLeg.followedBy) (u : ℚ),
      F u ⟨first, rest, hconn⟩ = 0 := by
  intro rest
  induction rest with
  | nil =>
    intro first hconn u
    exact hS u ⟨first, [], hconn⟩ rfl trivial
  | cons next tail ih =>
    intro first hconn u
    have htail : (next :: tail).IsChain ImpulseLeg.followedBy :=
      (List.isChain_cons_cons.mp hconn).2
    let w : ImpulseWindow := ⟨first, next :: tail, hconn⟩
    let w₁ : ImpulseWindow := ⟨first, [], List.IsChain.singleton first⟩
    let w₂ : ImpulseWindow := ⟨next, tail, htail⟩
    have hc : IsConcat w w₁ w₂ := ⟨rfl, rfl⟩
    rw [hA u w w₁ w₂ hc]
    have h1 : F u w₁ = 0 := hS u w₁ rfl trivial
    have h2 : F ((wLast w₁).speedAlong side) w₂ = 0 := ih next htail _
    rw [h1, h2, add_zero]

/-- 按所有来速检查单段时，局部性是冗余前提。 -/
theorem cutAdditive_all_singles_zero (side : Dir) (F : EndpointReading)
    (hA : CutAdditive side F) (hS : SingleZero none F) :
    ∀ (u : ℚ) (w : ImpulseWindow), F u w = 0 := by
  intro u w
  cases w with
  | mk first rest hconn =>
    exact cutAdditive_all_singles_zero_aux side F hA hS rest first hconn u

theorem single_scopes_agree_on_local (F : EndpointReading) (s : ImpulseLeg → ℚ)
    (hL : WindowLocal F) : SingleZero (some s) F ↔ SingleZero none F := by
  constructor
  · intro hS u w hw _
    rw [hL u (s w.first) w]
    exact hS (s w.first) w hw rfl
  · intro hS u w hw _
    exact hS u w hw trivial

theorem endpoint_trilemma (side : Dir) (test : Option (ImpulseLeg → ℚ))
    (F : EndpointReading) (hL : WindowLocal F) (hA : CutAdditive side F)
    (hS : SingleZero test F) : ∀ (u : ℚ) (w : ImpulseWindow), F u w = 0 := by
  cases test with
  | none =>
    exact cutAdditive_all_singles_zero side F hA hS
  | some s =>
    exact cutAdditive_all_singles_zero side F hA ((single_scopes_agree_on_local F s hL).mp hS)

/-- 以前驱速度求值即原 impulsePre，见 impulsePre_eq_impulseZero；
    以首速求值即窗内读数。 -/
theorem incoming_at_first (k : ReadingKind) (d : Dir) (w : ImpulseWindow) :
    impulseZero k d (w.first.speedAlong d) w = impulseIn k d w := by
  cases k with
  | endpointDiff =>
    rw [impulseZero_endpointDiff_eq_in_add]
    ring
  | posVar =>
    rw [impulseZero_posVar_eq_in_add]
    simp

theorem incoming_same_value_iff (k : ReadingKind) (d : Dir) (u v : ℚ) (w : ImpulseWindow) :
    impulseZero k d u w = impulseZero k d v w ↔
      match k with
      | .endpointDiff => u = v
      | .posVar => max (w.first.speedAlong d - u) 0 = max (w.first.speedAlong d - v) 0 := by
  cases k with
  | endpointDiff =>
    rw [impulseZero_endpointDiff, impulseZero_endpointDiff]
    constructor <;> intro h <;> linarith
  | posVar =>
    rw [impulseZero_posVar_eq_in_add, impulseZero_posVar_eq_in_add]
    constructor <;> intro h <;> linarith

theorem speed_sum_additive (side : Dir) (w w₁ w₂ : ImpulseWindow) (h : IsConcat w w₁ w₂) :
    (speeds side w).sum = (speeds side w₁).sum + (speeds side w₂).sum := by
  have hlist : w.first :: w.rest = (w₁.first :: w₁.rest) ++ (w₂.first :: w₂.rest) := by
    simp [h.1, h.2]
  simp [speeds, hlist, List.map_append, List.sum_append]
  ring

theorem inside_profile (k : ReadingKind) (d : Dir) :
    let F : EndpointReading := fun _ => impulseIn k d
    WindowLocal F ∧ SingleZero none F ∧ ¬ CutAdditive d F := by
  refine ⟨fun _ _ _ => rfl, fun _ w hw _ => impulseIn_single k d w hw, ?_⟩
  intro hA
  have h := hA 0 (testWin d) (mkSingleWin (testLeg1 d)) (mkSingleWin (testLeg2 d)) ⟨rfl, rfl⟩
  dsimp only at h
  have h1 : impulseIn k d (mkSingleWin (testLeg1 d)) = 0 := impulseIn_single k d _ rfl
  have h2 : impulseIn k d (mkSingleWin (testLeg2 d)) = 0 := impulseIn_single k d _ rfl
  rw [h1, h2, add_zero] at h
  cases k with
  | endpointDiff =>
    rw [impulseIn_endpointDiff] at h
    simp only [testWin, wLast, List.getLastD_cons, List.getLastD_nil,
      testLeg1_speed, testLeg2_speed] at h
    norm_num at h
  | posVar =>
    simp only [impulseIn, testWin, List.map_cons, List.map_nil, readSamples_posVar_cons,
      readSamples_nil, testLeg1_speed, testLeg2_speed] at h
    norm_num at h

theorem sumSingles_profile (d : Dir) (test : Option (ImpulseLeg → ℚ)) :
    WindowLocal (sumSingles d) ∧ CutAdditive d (sumSingles d) ∧
      ¬ SingleZero test (sumSingles d) := by
  refine ⟨fun _ _ _ => rfl, fun _ w w₁ w₂ hc => speed_sum_additive d w w₁ w₂ hc, ?_⟩
  intro hS
  have hval : sumSingles d 0 (mkSingleWin (testLeg2 d)) = 1 := by
    simp [sumSingles, speeds, mkSingleWin, testLeg2_speed]
  cases test with
  | none =>
    have h0 := hS 0 (mkSingleWin (testLeg2 d)) rfl trivial
    linarith
  | some s =>
    have h0 := hS (s (testLeg2 d)) (mkSingleWin (testLeg2 d)) rfl rfl
    have hval' : sumSingles d (s (testLeg2 d)) (mkSingleWin (testLeg2 d)) = 1 := by
      simp [sumSingles, speeds, mkSingleWin, testLeg2_speed]
    linarith

theorem incoming_profile (k : ReadingKind) (d : Dir) :
    let F := impulseZero k d
    CutAdditive d F ∧ SingleZero (some (fun l => l.speedAlong d)) F ∧
      ¬ WindowLocal F ∧ ¬ SingleZero none F := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u w w₁ w₂ hc
    rw [impulseZero_concat k d u hc, impulsePre_eq_impulseZero]
  · intro u w hw hu
    rw [hu, incoming_at_first, impulseIn_single k d w hw]
  · intro hL
    have h := hL 0 (-2) (mkSingleWin (testLeg2 d))
    cases k with
    | endpointDiff =>
      rw [impulseZero_single_endpointDiff d 0 _ rfl,
        impulseZero_single_endpointDiff d (-2) _ rfl] at h
      linarith
    | posVar =>
      simp only [impulseZero, mkSingleWin, List.map_cons, List.map_nil,
        readSamples_posVar_cons, readSamples_nil, testLeg2_speed] at h
      norm_num at h
  · intro hS
    have h := hS 0 (mkSingleWin (testLeg2 d)) rfl trivial
    cases k with
    | endpointDiff =>
      rw [impulseZero_single_endpointDiff d 0 _ rfl] at h
      simp only [mkSingleWin, testLeg2_speed] at h
      norm_num at h
    | posVar =>
      simp only [impulseZero, mkSingleWin, List.map_cons, List.map_nil,
        readSamples_posVar_cons, readSamples_nil, testLeg2_speed] at h
      norm_num at h

theorem fixed_rest_profile (k : ReadingKind) (d : Dir) (test : Option (ImpulseLeg → ℚ)) :
    let F : EndpointReading := fun _ => impulseZero k d 0
    WindowLocal F ∧ ¬ CutAdditive d F ∧ ¬ SingleZero test F := by
  refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
  · intro hA
    have h := hA 0 (testWin d) (mkSingleWin (testLeg1 d)) (mkSingleWin (testLeg2 d)) ⟨rfl, rfl⟩
    cases k with
    | endpointDiff =>
      simp only [impulseZero_endpointDiff, testWin, mkSingleWin, wLast,
        List.getLastD_cons, List.getLastD_nil, testLeg1_speed, testLeg2_speed] at h
      norm_num at h
    | posVar =>
      simp only [impulseZero, testWin, mkSingleWin, List.map_cons, List.map_nil,
        readSamples_posVar_cons, readSamples_nil, testLeg1_speed, testLeg2_speed] at h
      norm_num at h
  · intro hS
    have h0 : impulseZero k d 0 (mkSingleWin (testLeg2 d)) = 0 := by
      cases test with
      | none => exact hS 0 (mkSingleWin (testLeg2 d)) rfl trivial
      | some s => exact hS (s (testLeg2 d)) (mkSingleWin (testLeg2 d)) rfl rfl
    cases k with
    | endpointDiff =>
      rw [impulseZero_single_endpointDiff d 0 _ rfl] at h0
      simp only [mkSingleWin, testLeg2_speed] at h0
      norm_num at h0
    | posVar =>
      simp only [impulseZero, mkSingleWin, List.map_cons, List.map_nil,
        readSamples_posVar_cons, readSamples_nil, testLeg2_speed] at h0
      norm_num at h0

theorem compensated_profile (d : Dir) (s : ImpulseLeg → ℚ) :
    CutAdditive d (compensated d s) ∧ SingleZero (some s) (compensated d s) ∧
      ¬ WindowLocal (compensated d s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u w w₁ w₂ hc
    unfold compensated
    rw [impulseZero_concat .endpointDiff d u hc, impulsePre_eq_impulseZero]
    have hlist : w.first :: w.rest = (w₁.first :: w₁.rest) ++ (w₂.first :: w₂.rest) := by
      simp [hc.1, hc.2]
    rw [hlist, List.map_append, List.sum_append]
    ring
  · intro u w hw hu
    unfold compensated
    rw [impulseZero_single_endpointDiff d u w hw, hw, hu]
    simp
  · intro hL
    have h := hL 0 (-2) (mkSingleWin (testLeg2 d))
    unfold compensated at h
    rw [impulseZero_single_endpointDiff d 0 _ rfl,
      impulseZero_single_endpointDiff d (-2) _ rfl] at h
    linarith

private theorem additive_determined_by_singles_aux (F G : ImpulseWindow → ℚ)
    (hF : ∀ w w₁ w₂ : ImpulseWindow, IsConcat w w₁ w₂ → F w = F w₁ + F w₂)
    (hG : ∀ w w₁ w₂ : ImpulseWindow, IsConcat w w₁ w₂ → G w = G w₁ + G w₂)
    (single : ∀ w : ImpulseWindow, w.rest = [] → F w = G w) :
    ∀ (rest : List ImpulseLeg) (first : ImpulseLeg)
      (hconn : (first :: rest).IsChain ImpulseLeg.followedBy),
      F ⟨first, rest, hconn⟩ = G ⟨first, rest, hconn⟩ := by
  intro rest
  induction rest with
  | nil =>
    intro first hconn
    exact single ⟨first, [], hconn⟩ rfl
  | cons next tail ih =>
    intro first hconn
    have htail : (next :: tail).IsChain ImpulseLeg.followedBy :=
      (List.isChain_cons_cons.mp hconn).2
    let w : ImpulseWindow := ⟨first, next :: tail, hconn⟩
    let w₁ : ImpulseWindow := ⟨first, [], List.IsChain.singleton first⟩
    let w₂ : ImpulseWindow := ⟨next, tail, htail⟩
    have hc : IsConcat w w₁ w₂ := ⟨rfl, rfl⟩
    rw [hF w w₁ w₂ hc, hG w w₁ w₂ hc, single w₁ rfl, ih next htail]

theorem additive_determined_by_singles (F G : ImpulseWindow → ℚ)
    (hF : ∀ w w₁ w₂ : ImpulseWindow, IsConcat w w₁ w₂ → F w = F w₁ + F w₂)
    (hG : ∀ w w₁ w₂ : ImpulseWindow, IsConcat w w₁ w₂ → G w = G w₁ + G w₂)
    (single : ∀ w : ImpulseWindow, w.rest = [] → F w = G w) : ∀ w, F w = G w := by
  intro w
  cases w with
  | mk first rest hconn =>
    exact additive_determined_by_singles_aux F G hF hG single rest first hconn

/-! ## 六、从静止起算：正变差不小于峰值速度 -/

private theorem getLastD_mem_of_cons {α : Type _} (d x : α) (xs : List α) :
    (x :: xs).getLastD d ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    have h := ih y
    rw [List.getLastD_cons] at h
    rw [List.getLastD_cons, List.getLastD_cons]
    exact List.mem_cons_of_mem x h

theorem fromRest_positiveVariation_nonneg (side : Dir) (w : ImpulseWindow) :
    0 ≤ (impulseFromRest side w).positiveVariation := by
  rw [impulseFromRest_positiveVariation]
  exact readSamples_posVar_nonneg 0 (speeds side w)

theorem fromRest_terminal_le_positiveVariation (side : Dir) (w : ImpulseWindow) :
    (impulseFromRest side w).terminalSpeed ≤ (impulseFromRest side w).positiveVariation := by
  rw [impulseFromRest_terminalSpeed, impulseFromRest_positiveVariation]
  have hle := readSamples_endpointDiff_le_posVar 0 (speeds side w)
  rw [← impulseZero_eq_readSamples .endpointDiff side 0 w, impulseZero_endpointDiff, sub_zero] at hle
  exact hle

theorem fromRest_peak_le_positiveVariation (side : Dir) (w : ImpulseWindow) :
    ∀ l ∈ w.first :: w.rest, l.speedAlong side ≤ (impulseFromRest side w).positiveVariation := by
  intro l hl
  rw [impulseFromRest_positiveVariation]
  have hmem : l.speedAlong side ∈ speeds side w := List.mem_map_of_mem hl
  have hle := readSamples_posVar_ge_sample 0 (speeds side w) (l.speedAlong side) hmem
  linarith

theorem fromRest_positiveVariation_of_unimodal (side : Dir) (w : ImpulseWindow)
    (up down : List ℚ) (hsplit : speeds side w = up ++ down)
    (hup : ((0 : ℚ) :: up).IsChain (· ≤ ·))
    (hdown : (up.getLastD 0 :: down).IsChain (· ≥ ·)) :
    (impulseFromRest side w).positiveVariation = up.getLastD 0 := by
  rw [impulseFromRest_positiveVariation, hsplit, readSamples_posVar_of_unimodal 0 up down hup hdown]
  ring

/-- 从零基速开始，把段速度分成先非降、后非升的两段；若窗内某段达到非负最大速度，则从静止起算的正变差等于该段速度。 -/
theorem fromRest_positiveVariation_eq_peak_of_unimodal (side : Dir) (w : ImpulseWindow)
    (up down : List ℚ) (hsplit : speeds side w = up ++ down)
    (hup : ((0 : ℚ) :: up).IsChain (· ≤ ·))
    (hdown : (up.getLastD 0 :: down).IsChain (· ≥ ·))
    (peak : ImpulseLeg) (hmem : peak ∈ w.first :: w.rest)
    (hmax : ∀ l ∈ w.first :: w.rest, l.speedAlong side ≤ peak.speedAlong side)
    (hpeak : 0 ≤ peak.speedAlong side) :
    (impulseFromRest side w).positiveVariation = peak.speedAlong side := by
  have hpv := fromRest_positiveVariation_of_unimodal side w up down hsplit hup hdown
  have hge : peak.speedAlong side ≤ (impulseFromRest side w).positiveVariation :=
    fromRest_peak_le_positiveVariation side w peak hmem
  have hle : up.getLastD 0 ≤ peak.speedAlong side := by
    cases up with
    | nil =>
      simpa using hpeak
    | cons u us =>
      have hu : (u :: us).getLastD 0 ∈ u :: us := getLastD_mem_of_cons 0 u us
      have hsp : (u :: us).getLastD 0 ∈ speeds side w := by
        rw [hsplit]
        exact List.mem_append_left down hu
      rcases List.mem_map.mp hsp with ⟨l, hl, hleq⟩
      rw [← hleq]
      exact hmax l hl
  rw [hpv] at hge ⊢
  exact le_antisymm hle hge

/-! ## 七、固定组合型的端价线性与正变差分片 -/

private theorem map_speedAlong_priceMix (side : Dir) (a b : ℚ)
    (ls ls₁ ls₂ : List ImpulseLeg) (h₁ : ls.length = ls₁.length) (h₂ : ls.length = ls₂.length)
    (hmix : ∀ t ∈ ls.zip (ls₁.zip ls₂), LegPriceMix a b t.1 t.2.1 t.2.2) :
    ls.map (·.speedAlong side) =
      List.zipWith (fun x y => a * x + b * y) (ls₁.map (·.speedAlong side))
        (ls₂.map (·.speedAlong side)) := by
  induction ls generalizing ls₁ ls₂ with
  | nil =>
    cases ls₁ with
    | nil =>
      cases ls₂ with
      | nil => rfl
      | cons _ _ => simp at h₂
    | cons _ _ => simp at h₁
  | cons l ls ih =>
    cases ls₁ with
    | nil => simp at h₁
    | cons l₁ ls₁ =>
      cases ls₂ with
      | nil => simp at h₂
      | cons l₂ ls₂ =>
        simp only [List.length_cons, Nat.succ.injEq] at h₁ h₂
        have hhead : LegPriceMix a b l l₁ l₂ := hmix (l, l₁, l₂) (by simp)
        have htail : ∀ t ∈ ls.zip (ls₁.zip ls₂), LegPriceMix a b t.1 t.2.1 t.2.2 :=
          fun t ht => hmix t (by simp [ht])
        simp only [List.map_cons, List.zipWith_cons_cons]
        rw [speedAlong_linear side l l₁ l₂ a b
          hhead.2.2.1 hhead.2.2.2.1 hhead.2.2.2.2.1 hhead.2.2.2.2.2,
          ih ls₁ ls₂ h₁ h₂ htail]

private theorem speeds_priceMix (side : Dir) (a b : ℚ) (w w₁ w₂ : ImpulseWindow)
    (hmix : WindowPriceMix a b w w₁ w₂) :
    speeds side w =
      List.zipWith (fun x y => a * x + b * y) (speeds side w₁) (speeds side w₂) := by
  apply map_speedAlong_priceMix side a b (w.first :: w.rest) (w₁.first :: w₁.rest)
    (w₂.first :: w₂.rest)
  · simp [hmix.1]
  · simp [hmix.2.1]
  · exact hmix.2.2

private theorem readSamples_posVar_linear_on_common_branch (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (v₁ v₂ : ℚ) (xs₁ xs₂ : List ℚ)
    (hlen : xs₁.length = xs₂.length)
    (hbranch : ∀ t ∈ (speedIncrements v₁ xs₁).zip (speedIncrements v₂ xs₂),
      (0 ≤ t.1 ∧ 0 ≤ t.2) ∨ (t.1 ≤ 0 ∧ t.2 ≤ 0)) :
    readSamples .posVar (a * v₁ + b * v₂) (List.zipWith (fun x y => a * x + b * y) xs₁ xs₂) =
      a * readSamples .posVar v₁ xs₁ + b * readSamples .posVar v₂ xs₂ := by
  induction xs₁ generalizing v₁ v₂ xs₂ with
  | nil =>
    cases xs₂ with
    | nil => simp [readSamples_nil]
    | cons _ _ => simp at hlen
  | cons x₁ r₁ ih =>
    cases xs₂ with
    | nil => simp at hlen
    | cons x₂ r₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, readSamples_posVar_cons]
      have hhead : (0 ≤ x₁ - v₁ ∧ 0 ≤ x₂ - v₂) ∨ (x₁ - v₁ ≤ 0 ∧ x₂ - v₂ ≤ 0) :=
        hbranch (x₁ - v₁, x₂ - v₂) (by simp [speedIncrements])
      have htail : ∀ t ∈ (speedIncrements x₁ r₁).zip (speedIncrements x₂ r₂),
          (0 ≤ t.1 ∧ 0 ≤ t.2) ∨ (t.1 ≤ 0 ∧ t.2 ≤ 0) :=
        fun t ht => hbranch t (by
          simp only [speedIncrements, List.zipWith_cons_cons, List.zip_cons_cons] at ht ⊢
          exact List.mem_cons_of_mem _ ht)
      have hstep : max (a * x₁ + b * x₂ - (a * v₁ + b * v₂)) 0 =
          a * max (x₁ - v₁) 0 + b * max (x₂ - v₂) 0 := by
        rcases hhead with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hcomb : 0 ≤ a * x₁ + b * x₂ - (a * v₁ + b * v₂) := by nlinarith
          rw [max_eq_left hcomb, max_eq_left h1, max_eq_left h2]
          ring
        · have hcomb : a * x₁ + b * x₂ - (a * v₁ + b * v₂) ≤ 0 := by nlinarith
          rw [max_eq_right hcomb, max_eq_right h1, max_eq_right h2]
          ring
      rw [hstep, ih x₁ x₂ r₂ hlen htail]
      ring

theorem impulseZero_endpointDiff_linear (side : Dir) (a b v v₁ v₂ : ℚ)
    (w w₁ w₂ : ImpulseWindow) (hv : v = a * v₁ + b * v₂)
    (hmix : WindowPriceMix a b w w₁ w₂) :
    impulseZero .endpointDiff side v w =
      a * impulseZero .endpointDiff side v₁ w₁ + b * impulseZero .endpointDiff side v₂ w₂ := by
  rw [impulseZero_eq_readSamples, impulseZero_eq_readSamples, impulseZero_eq_readSamples,
    hv, speeds_priceMix side a b w w₁ w₂ hmix]
  apply readSamples_endpointDiff_linear
  simp [speeds, ← hmix.1, hmix.2.1]

theorem impulseIn_endpointDiff_linear (side : Dir) (a b : ℚ) (w w₁ w₂ : ImpulseWindow)
    (hmix : WindowPriceMix a b w w₁ w₂) :
    impulseIn .endpointDiff side w =
      a * impulseIn .endpointDiff side w₁ + b * impulseIn .endpointDiff side w₂ := by
  have hfirst : LegPriceMix a b w.first w₁.first w₂.first :=
    hmix.2.2 (w.first, w₁.first, w₂.first) (by simp)
  have hf : w.first.speedAlong side =
      a * w₁.first.speedAlong side + b * w₂.first.speedAlong side :=
    speedAlong_linear side w.first w₁.first w₂.first a b
      hfirst.2.2.1 hfirst.2.2.2.1 hfirst.2.2.2.2.1 hfirst.2.2.2.2.2
  have hrest : w.rest.map (·.speedAlong side) =
      List.zipWith (fun x y => a * x + b * y) (w₁.rest.map (·.speedAlong side))
        (w₂.rest.map (·.speedAlong side)) := by
    apply map_speedAlong_priceMix side a b w.rest w₁.rest w₂.rest hmix.1 hmix.2.1
    intro t ht
    exact hmix.2.2 t (by simp [ht])
  unfold impulseIn
  rw [hf, hrest]
  apply readSamples_endpointDiff_linear
  simp [← hmix.1, hmix.2.1]

theorem impulsePre_endpointDiff_linear (side : Dir) (a b : ℚ) (w w₁ w₂ : ImpulseWindow)
    (p p₁ p₂ : ImpulseLeg) (hp : LegPriceMix a b p p₁ p₂)
    (adj : p.followedBy w.first) (adj₁ : p₁.followedBy w₁.first) (adj₂ : p₂.followedBy w₂.first)
    (hmix : WindowPriceMix a b w w₁ w₂) :
    impulsePre .endpointDiff side p w adj =
      a * impulsePre .endpointDiff side p₁ w₁ adj₁ + b * impulsePre .endpointDiff side p₂ w₂ adj₂ := by
  rw [impulsePre_eq_impulseZero, impulsePre_eq_impulseZero, impulsePre_eq_impulseZero]
  have hpv : p.speedAlong side = a * p₁.speedAlong side + b * p₂.speedAlong side :=
    speedAlong_linear side p p₁ p₂ a b
      hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
  exact impulseZero_endpointDiff_linear side a b (p.speedAlong side) (p₁.speedAlong side)
    (p₂.speedAlong side) w w₁ w₂ hpv hmix

theorem impulseZero_posVar_linear_on_common_branch (side : Dir) (a b v v₁ v₂ : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w w₁ w₂ : ImpulseWindow)
    (hv : v = a * v₁ + b * v₂) (hmix : WindowPriceMix a b w w₁ w₂)
    (hbranch : ∀ t ∈ (speedIncrements v₁ (speeds side w₁)).zip
      (speedIncrements v₂ (speeds side w₂)),
      (0 ≤ t.1 ∧ 0 ≤ t.2) ∨ (t.1 ≤ 0 ∧ t.2 ≤ 0)) :
    impulseZero .posVar side v w =
      a * impulseZero .posVar side v₁ w₁ + b * impulseZero .posVar side v₂ w₂ := by
  rw [impulseZero_eq_readSamples, impulseZero_eq_readSamples, impulseZero_eq_readSamples,
    hv, speeds_priceMix side a b w w₁ w₂ hmix]
  apply readSamples_posVar_linear_on_common_branch a b ha hb v₁ v₂ (speeds side w₁)
    (speeds side w₂)
  · simp [speeds, ← hmix.1, hmix.2.1]
  · exact hbranch

end Chan.Proofs.StructImpulseBasics

end
