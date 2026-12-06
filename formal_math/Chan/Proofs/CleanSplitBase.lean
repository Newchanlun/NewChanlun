module

public import Chan.Defs.Level.CleanSplit
public import Chan.Proofs.CanonicalTowerExistence

/-!
# 洁净九段三分规则的基础性质、状态机不变式与规则级确定性（#2515）

本模块针对主干定义 `Chan.Defs.Level.cleanSplitRule`，在任意宇宙层 `u` 与任意线性序价格载体
`P : Type u` 上建立：
1. `Chan.Defs.Level.cleanNineAt`、`Chan.Defs.Center.CanSeedCenter` 与 `Chan.Defs.Level.extRun`
   的前缀保持、保序嵌入不变与镜像对偶不变引理；
2. 证明用状态机不变式 `Chan.Proofs.CleanSplit.CleanSplitState.Valid` 及
   `Chan.Defs.Level.stepCleanSplitState`、`Chan.Defs.Level.walkCleanSplitState`、
   `Chan.Defs.Level.evalCleanSplitState` 的合法性、单步追加、前缀保持、保序嵌入不变与镜像对偶不变；
3. 五项接口律中的四项（`Chan.Proofs.CleanSplit.cleanSplit_contracts`、
   `Chan.Proofs.CleanSplit.cleanSplit_seeded`、`Chan.Proofs.CleanSplit.cleanSplit_orderInvariant`、
   `Chan.Proofs.CleanSplit.cleanSplit_mirrorInvariant`），三段下界
   `Chan.Proofs.CleanSplit.cleanSplit_minThree`，以及规则级确定性
   `Chan.Proofs.CleanSplit.cleanSplit_det`。
-/

@[expose] public section

namespace Chan.Proofs.CleanSplit

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws

universe u

section BasicHelpers

variable {P Q : Type u} [LinearOrder P] [LinearOrder Q]

/-- 若 `xs <+: ys` 且 `k + 3 ≤ xs.length`，则 `k` 处三段成核判定在 `ys` 与 `xs` 上相同。 -/
theorem canSeedCenter_prefix {xs ys : List (Seg P)} (h : xs <+: ys) {k : Nat}
    (hk : k + 3 ≤ xs.length) :
    Center.CanSeedCenter ys k = Center.CanSeedCenter xs k := by
  obtain ⟨_, rfl⟩ := h
  unfold Center.CanSeedCenter
  rw [List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega)]

/-- `cleanNineAt xs seed = true` 蕴含 `nineAt xs seed = true`。 -/
theorem cleanNineAt_imp_nineAt {xs : List (Seg P)} {seed : Nat}
    (h : cleanNineAt xs seed = true) : nineAt xs seed = true := by
  unfold cleanNineAt at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

/-- `cleanNineAt xs seed = true` 蕴含 `[seed, seed + 9)` 存在同核九段窗口。 -/
theorem cleanNineAt_imp_window9 {xs : List (Seg P)} {seed : Nat}
    (h : cleanNineAt xs seed = true) : (Center.window? xs seed (seed + 9)).isSome = true := by
  have hna := cleanNineAt_imp_nineAt h
  unfold nineAt at hna
  exact (Bool.and_eq_true_iff.mp hna).1

/-- `cleanNineAt xs seed = true` 蕴含 `seed`、`seed + 3`、`seed + 6` 三组各自成核。 -/
theorem cleanNineAt_imp_seeds {xs : List (Seg P)} {seed : Nat}
    (h : cleanNineAt xs seed = true) :
    Center.CanSeedCenter xs seed = true ∧
    Center.CanSeedCenter xs (seed + 3) = true ∧
    Center.CanSeedCenter xs (seed + 6) = true := by
  unfold cleanNineAt at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

/-- 若 `xs <+: ys` 且 `seed + 9 ≤ xs.length`，则 `cleanNineAt` 在 `ys` 与 `xs` 上相同。 -/
theorem cleanNineAt_prefix {xs ys : List (Seg P)} (h : xs <+: ys) {seed : Nat}
    (hb : seed + 9 ≤ xs.length) :
    cleanNineAt ys seed = cleanNineAt xs seed := by
  unfold cleanNineAt
  rw [nineAt_prefix h hb,
      canSeedCenter_prefix h (by omega),
      canSeedCenter_prefix h (by omega),
      canSeedCenter_prefix h hb]

private theorem takeWhile_append_of_lt {α : Type _} (p : α → Bool) (l r : List α)
    (hlt : (l.takeWhile p).length < l.length) :
    (l ++ r).takeWhile p = l.takeWhile p := by
  induction l with
  | nil => simp at hlt
  | cons a tail ih =>
    simp only [List.cons_append, List.takeWhile_cons]
    cases hpa : p a with
    | false => simp
    | true =>
      simp only [List.takeWhile_cons, hpa, ↓reduceIte, List.length_cons] at hlt ⊢
      congr 1
      exact ih (by omega)

/-- 若 `xs <+: ys`、`s` 处已成核且连续延伸已在 `xs` 内终止（`s + extRun xs s < xs.length`），
则延拓为 `ys` 不改变 `extRun` 的取值。 -/
theorem extRun_prefix_of_lt {xs ys : List (Seg P)} (h : xs <+: ys) {s : Nat}
    (hs : (Center.window? xs s (s + 3)).isSome = true)
    (hlt : s + extRun xs s < xs.length) :
    extRun ys s = extRun xs s := by
  obtain ⟨r, rfl⟩ := h
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hs
  have hlen3 : s + 3 ≤ xs.length := (window?_le_len hz).2
  unfold extRun
  rw [List.drop_append_of_le_length (by omega)]
  cases hd : xs.drop s with
  | nil =>
    have := congrArg List.length hd; simp at this; omega
  | cons a l1 =>
    cases l1 with
    | nil =>
      have := congrArg List.length hd; simp at this; omega
    | cons b l2 =>
      cases l2 with
      | nil =>
        have := congrArg List.length hd; simp at this; omega
      | cons c tail =>
        have hdlen : 3 + tail.length = xs.length - s := by
          have := congrArg List.length hd
          simp only [List.length_drop, List.length_cons] at this
          omega
        unfold extRun at hlt
        rw [hd] at hlt
        simp only [List.cons_append]
        split
        · rename_i hseed
          simp only [hseed, ↓reduceDIte] at hlt
          congr 1
          rw [takeWhile_append_of_lt _ tail r (by omega)]
        · rename_i hnoseed
          simp only [hnoseed, ↓reduceDIte] at hlt
          rfl

/-- 任何从 `s` 到 `j` 的有效中枢窗口都满足 `j ≤ s + extRun xs s`。 -/
theorem window?_eq_some_of_extRun {xs : List (Seg P)} {s j : Nat} {z : Center P}
    (hw : Center.window? xs s j = some z) : j ≤ s + extRun xs s := by
  have wf := win_fields hw
  have hlen : j ≤ xs.length := wf.2.2
  have hge3 : s + 3 ≤ j := wf.2.1
  have hex : xs.extract s j = z.a :: z.b :: z.c :: z.more := wf.1
  have hd_pref : xs.extract s j <+: xs.drop s := by
    simp only [List.extract]
    exact List.take_prefix (j - s) (xs.drop s)
  rw [hex] at hd_pref
  obtain ⟨rest, hdrop⟩ := hd_pref
  unfold extRun
  rw [← hdrop]
  simp only [List.cons_append, z.seed, ↓reduceDIte]
  have htw : z.more.length ≤
      ((z.more ++ rest).takeWhile (fun t =>
        decide (overlaps ⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ t.range))).length := by
    have hgen : ∀ (p : Seg P → Bool) (l : List (Seg P)),
        (∀ t ∈ l, p t = true) → l.length ≤ ((l ++ rest).takeWhile p).length := by
      intro p l hl
      induction l with
      | nil => simp
      | cons u us ih =>
        simp only [List.cons_append, List.takeWhile_cons,
          hl u (List.mem_cons_self ..), ↓reduceIte, List.length_cons]
        have := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
        omega
    exact hgen _ z.more (fun t ht => decide_eq_true (z.extension t ht))
  have hmlen : j - s = 3 + z.more.length := by
    have := congrArg List.length hex
    simp only [List.extract, List.length_take, List.length_drop, List.length_cons] at this
    omega
  omega

/-- 严格保序嵌入不改变 `Center.CanSeedCenter`。 -/
theorem canSeedCenter_mapEmb (f : OrderEmb P Q) (xs : List (Seg P)) (k : Nat) :
    Center.CanSeedCenter (xs.map (Seg.mapEmb f)) k = Center.CanSeedCenter xs k := by
  unfold Center.CanSeedCenter
  simp only [List.getElem?_map]
  cases xs[k]? with
  | none => rfl
  | some a =>
    cases xs[k + 1]? with
    | none => rfl
    | some b =>
      cases xs[k + 2]? with
      | none => rfl
      | some c =>
        simp only [Option.map_some, mapSeg_seedBounds]
        exact decide_eq_decide.mpr (f.le_iff _ _)

/-- 严格保序嵌入不改变 `cleanNineAt`。 -/
theorem cleanNineAt_mapEmb (f : OrderEmb P Q) (xs : List (Seg P)) (seed : Nat) :
    cleanNineAt (xs.map (Seg.mapEmb f)) seed = cleanNineAt xs seed := by
  unfold cleanNineAt
  rw [nineAt_mapEmb, canSeedCenter_mapEmb, canSeedCenter_mapEmb, canSeedCenter_mapEmb]

/-- 价格镜像对偶不改变 `Center.CanSeedCenter`。 -/
theorem canSeedCenter_dual (xs : List (Seg P)) (k : Nat) :
    Center.CanSeedCenter (xs.map dualSeg) k = Center.CanSeedCenter xs k := by
  unfold Center.CanSeedCenter
  simp only [List.getElem?_map]
  cases xs[k]? with
  | none => rfl
  | some a =>
    cases xs[k + 1]? with
    | none => rfl
    | some b =>
      cases xs[k + 2]? with
      | none => rfl
      | some c =>
        simp only [Option.map_some, dualSeg_seedBounds]
        exact decide_eq_decide.mpr OrderDual.toDual_le_toDual

/-- 价格镜像对偶不改变 `cleanNineAt`。 -/
theorem cleanNineAt_dual (xs : List (Seg P)) (seed : Nat) :
    cleanNineAt (xs.map dualSeg) seed = cleanNineAt xs seed := by
  unfold cleanNineAt
  rw [nineAt_dual, canSeedCenter_dual, canSeedCenter_dual, canSeedCenter_dual]

end BasicHelpers

section StateMachine

variable {P Q : Type u} [LinearOrder P] [LinearOrder Q]

/-- 证明用辅助谓词：描述主干状态机 `Chan.Defs.Level.CleanSplitState` 在位置 `i` 处的边界与成核不变式。
其与主干状态重建函数的联系由 `Chan.Proofs.CleanSplit.evalCleanSplitState_valid` 给出。 -/
def CleanSplitState.Valid (xs : List (Seg P)) (i : Nat) : CleanSplitState → Prop
  | .invalid => True
  | .fresh => True
  | .mid e2 e3 =>
      e2 = i + 3 ∧ e3 = i + 6 ∧ e3 ≤ xs.length ∧
        Center.CanSeedCenter xs i = true ∧ Center.CanSeedCenter xs e2 = true
  | .last e3 =>
      e3 = i + 3 ∧ e3 ≤ xs.length ∧ Center.CanSeedCenter xs i = true

/-- 单步转移 `stepCleanSplitState` 保持 `CleanSplitState.Valid`。 -/
theorem stepCleanSplitState_valid (xs : List (Seg P)) {st : CleanSplitState} {cur next : Nat}
    (hv : CleanSplitState.Valid xs cur st) :
    CleanSplitState.Valid xs next (stepCleanSplitState xs st cur next) := by
  unfold stepCleanSplitState
  split
  · trivial
  · cases st with
    | invalid => trivial
    | mid e2 e3 =>
      obtain ⟨he2, he3, hlen, _, hce2⟩ := hv
      dsimp only
      split
      · rename_i hne
        have hEq : next = e2 := beq_iff_eq.mp hne
        subst hEq
        exact ⟨by omega, hlen, hce2⟩
      · trivial
    | last e3 =>
      dsimp only
      split <;> trivial
    | fresh =>
      dsimp only
      cases hs : firstSeedFrom xs cur with
      | none => trivial
      | some s =>
        dsimp only
        split
        · rename_i hw9
          split
          · rename_i hclean
            split
            · rename_i hne
              have hEq : next = s + 3 := beq_iff_eq.mp hne
              subst hEq
              obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9
              have h9le : s + 9 ≤ xs.length := (window?_le_len hz9).2
              have hseeds := cleanNineAt_imp_seeds hclean
              exact ⟨by omega, by omega, h9le, hseeds.2.1, hseeds.2.2⟩
            · trivial
          · split <;> trivial
        · split <;> trivial

/-- 沿块首链推进 `walkCleanSplitState` 保持 `CleanSplitState.Valid`。 -/
theorem walkCleanSplitState_valid (xs : List (Seg P)) :
    ∀ (l : List Nat) (st : CleanSplitState),
      (match l with | [] => True | i :: _ => CleanSplitState.Valid xs i st) →
      (match l.getLast? with | none => True | some last => CleanSplitState.Valid xs last (walkCleanSplitState xs st l))
  | [], _, _ => trivial
  | [_], _, hv => by simpa [walkCleanSplitState] using hv
  | cur :: next :: rest, st, hv => by
    simp only [walkCleanSplitState, List.getLast?_cons_cons]
    exact walkCleanSplitState_valid xs (next :: rest) (stepCleanSplitState xs st cur next)
      (stepCleanSplitState_valid xs hv)

/-- 对任意 `past` 与 `i`，主干 `evalCleanSplitState xs past i` 满足 `CleanSplitState.Valid xs i`。 -/
theorem evalCleanSplitState_valid (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    CleanSplitState.Valid xs i (evalCleanSplitState xs past i) := by
  unfold evalCleanSplitState
  have hlast : (past.reverse ++ [i]).getLast? = some i := by simp
  have hv := walkCleanSplitState_valid xs (past.reverse ++ [i]) .fresh (by cases past.reverse <;> trivial)
  rw [hlast] at hv
  exact hv

/-- 在块首链尾部追加一步 `[a, b]` 时，`walkCleanSplitState` 拆解为先走到 `a` 再单步转移至 `b`。 -/
theorem walkCleanSplitState_snoc (xs : List (Seg P)) :
    ∀ (st : CleanSplitState) (l : List Nat) (a b : Nat),
      walkCleanSplitState xs st (l ++ [a, b]) =
        stepCleanSplitState xs (walkCleanSplitState xs st (l ++ [a])) a b
  | _, [], _, _ => rfl
  | _, [_], _, _ => rfl
  | st, x :: y :: rest, a, b => by
    simp only [List.cons_append, walkCleanSplitState]
    exact walkCleanSplitState_snoc xs (stepCleanSplitState xs st x y) (y :: rest) a b

/-- 在逆序历史 `past` 前端压入当前块首 `i` 后，`evalCleanSplitState` 按 `stepCleanSplitState` 单步更新。 -/
theorem evalCleanSplitState_cons (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    evalCleanSplitState xs (i :: past) j =
      stepCleanSplitState xs (evalCleanSplitState xs past i) i j := by
  unfold evalCleanSplitState
  simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
  exact walkCleanSplitState_snoc xs .fresh past.reverse i j

/-- 若 `xs <+: ys` 且在 `xs` 上单步转移结果不为 `.invalid`，则延拓为 `ys` 保持相同的转移结果。 -/
theorem stepCleanSplitState_prefix {xs ys : List (Seg P)} (h : xs <+: ys)
    {st : CleanSplitState} {cur next : Nat}
    (hne : stepCleanSplitState xs st cur next ≠ .invalid) :
    stepCleanSplitState ys st cur next = stepCleanSplitState xs st cur next := by
  have hlen := h.length_le
  unfold stepCleanSplitState at hne ⊢
  by_cases hbd : (decide (cur < next) && decide (next ≤ xs.length)) = true
  · have hbd' : (decide (cur < next) && decide (next ≤ ys.length)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbd ⊢
      exact ⟨hbd.1, by omega⟩
    simp only [hbd, hbd', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    cases st with
    | invalid => exact (hne rfl).elim
    | mid e2 e3 => rfl
    | last e3 => rfl
    | fresh =>
      cases hs : firstSeedFrom xs cur with
      | none => exact (hne (by simp [hs])).elim
      | some s =>
        have hsy := firstSeedFrom_prefix h hs
        simp only [hs, hsy] at hne ⊢
        cases hw9 : (Center.window? xs s (s + 9)).isSome with
        | true =>
          obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp hw9
          have h9le : s + 9 ≤ xs.length := (window?_le_len hz9).2
          have hw9y : (Center.window? ys s (s + 9)).isSome = true := by
            rw [window?_prefix h h9le, hz9]; rfl
          simp only [hw9y, ↓reduceIte, cleanNineAt_prefix h h9le]
        | false =>
          simp only [hw9, Bool.false_eq_true, ↓reduceIte] at hne
          have hlt : s + extRun xs s < xs.length := by
            by_contra hge
            simp [hge] at hne
          have hs3 := (firstSeedFrom_info hs).2.1
          have hext_eq : extRun ys s = extRun xs s := extRun_prefix_of_lt h hs3 hlt
          have hwy9 : (Center.window? ys s (s + 9)).isSome = false := by
            apply Bool.eq_false_iff.mpr
            intro htrue
            obtain ⟨z9, hz9⟩ := Option.isSome_iff_exists.mp htrue
            have hle9 := window?_eq_some_of_extRun hz9
            rw [hext_eq] at hle9
            have h9le : s + 9 ≤ xs.length := by omega
            rw [window?_prefix h h9le] at hz9
            have : (Center.window? xs s (s + 9)).isSome = true := by rw [hz9]; rfl
            rw [hw9] at this
            contradiction
          simp only [hwy9, Bool.false_eq_true, ↓reduceIte, hext_eq]
          simp [show s + extRun xs s < xs.length from hlt, show s + extRun xs s < ys.length by omega]
  · have hbdf : (decide (cur < next) && decide (next ≤ xs.length)) = false := Bool.eq_false_iff.mpr hbd
    simp only [hbdf, Bool.not_false, ↓reduceIte] at hne
    exact (hne rfl).elim

/-- 从 `.invalid` 出发沿任意块首链推进仍停留在 `.invalid`。 -/
theorem walkCleanSplitState_invalid (xs : List (Seg P)) :
    ∀ l : List Nat, walkCleanSplitState xs .invalid l = .invalid
  | [] => rfl
  | [_] => rfl
  | cur :: next :: rest => by
    have hstep : stepCleanSplitState xs .invalid cur next = .invalid := by
      unfold stepCleanSplitState
      split <;> rfl
    simp only [walkCleanSplitState, hstep]
    exact walkCleanSplitState_invalid xs (next :: rest)

/-- 若 `xs <+: ys` 且沿 `l` 在 `xs` 上推进的结果不为 `.invalid`，则在 `ys` 上结果相同。 -/
theorem walkCleanSplitState_prefix {xs ys : List (Seg P)} (h : xs <+: ys) :
    ∀ (st : CleanSplitState) (l : List Nat),
      walkCleanSplitState xs st l ≠ .invalid →
      walkCleanSplitState ys st l = walkCleanSplitState xs st l
  | _, [], _ => rfl
  | _, [_], _ => rfl
  | st, cur :: next :: rest, hne => by
    simp only [walkCleanSplitState] at hne ⊢
    have hstep_ne : stepCleanSplitState xs st cur next ≠ .invalid := by
      intro hinv
      rw [hinv, walkCleanSplitState_invalid] at hne
      exact hne rfl
    rw [stepCleanSplitState_prefix h hstep_ne]
    exact walkCleanSplitState_prefix h (stepCleanSplitState xs st cur next) (next :: rest) hne

/-- 若 `xs <+: ys` 且 `evalCleanSplitState xs past i ≠ .invalid`，则在 `ys` 上重建的状态相同。 -/
theorem evalCleanSplitState_prefix {xs ys : List (Seg P)} (h : xs <+: ys)
    {past : List Nat} {i : Nat}
    (hne : evalCleanSplitState xs past i ≠ .invalid) :
    evalCleanSplitState ys past i = evalCleanSplitState xs past i :=
  walkCleanSplitState_prefix h .fresh (past.reverse ++ [i]) hne

/-- 严格保序嵌入不改变 `stepCleanSplitState`。 -/
theorem stepCleanSplitState_mapEmb (f : OrderEmb P Q) (xs : List (Seg P))
    (st : CleanSplitState) (cur next : Nat) :
    stepCleanSplitState (xs.map (Seg.mapEmb f)) st cur next =
      stepCleanSplitState xs st cur next := by
  unfold stepCleanSplitState
  simp only [List.length_map, firstSeedFrom_mapEmb, window?_mapEmb, Option.isSome_map,
    cleanNineAt_mapEmb, extRun_mapEmb]

/-- 严格保序嵌入不改变 `walkCleanSplitState`。 -/
theorem walkCleanSplitState_mapEmb (f : OrderEmb P Q) (xs : List (Seg P)) :
    ∀ (st : CleanSplitState) (l : List Nat),
      walkCleanSplitState (xs.map (Seg.mapEmb f)) st l = walkCleanSplitState xs st l
  | _, [] => rfl
  | _, [_] => rfl
  | st, cur :: next :: rest => by
    simp only [walkCleanSplitState, stepCleanSplitState_mapEmb]
    exact walkCleanSplitState_mapEmb f xs _ (next :: rest)

/-- 严格保序嵌入不改变 `evalCleanSplitState`。 -/
theorem evalCleanSplitState_mapEmb (f : OrderEmb P Q) (xs : List (Seg P))
    (past : List Nat) (i : Nat) :
    evalCleanSplitState (xs.map (Seg.mapEmb f)) past i = evalCleanSplitState xs past i :=
  walkCleanSplitState_mapEmb f xs .fresh (past.reverse ++ [i])

/-- 价格镜像对偶不改变 `stepCleanSplitState`。 -/
theorem stepCleanSplitState_dual (xs : List (Seg P))
    (st : CleanSplitState) (cur next : Nat) :
    stepCleanSplitState (xs.map dualSeg) st cur next =
      stepCleanSplitState xs st cur next := by
  unfold stepCleanSplitState
  simp only [List.length_map, firstSeedFrom_dual, window?_dual, Option.isSome_map,
    cleanNineAt_dual, extRun_dual]

/-- 价格镜像对偶不改变 `walkCleanSplitState`。 -/
theorem walkCleanSplitState_dual (xs : List (Seg P)) :
    ∀ (st : CleanSplitState) (l : List Nat),
      walkCleanSplitState (xs.map dualSeg) st l = walkCleanSplitState xs st l
  | _, [] => rfl
  | _, [_] => rfl
  | st, cur :: next :: rest => by
    simp only [walkCleanSplitState, stepCleanSplitState_dual]
    exact walkCleanSplitState_dual xs _ (next :: rest)

/-- 价格镜像对偶不改变 `evalCleanSplitState`。 -/
theorem evalCleanSplitState_dual (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    evalCleanSplitState (xs.map dualSeg) past i = evalCleanSplitState xs past i :=
  walkCleanSplitState_dual xs .fresh (past.reverse ++ [i])

end StateMachine

section InterfaceClauses

variable {P Q : Type u} [LinearOrder P] [LinearOrder Q]

/-- 若 `cleanSplitScore xs past i j = some sc`，则 `sc ≤ 2`。 -/
theorem cleanSplitScore_le_two {xs : List (Seg P)} {past : List Nat} {i j sc : Nat}
    (h : cleanSplitScore xs past i j = some sc) : sc ≤ 2 := by
  unfold cleanSplitScore at h
  cases hc : cleanSplitClass xs past i j with
  | none => simp [hc] at h
  | some cls =>
    cases cls with
    | zero => simp [hc] at h; omega
    | succ n =>
      cases n with
      | zero =>
        simp only [hc] at h
        split at h <;> (simp at h; omega)
      | succ _ => simp [hc] at h

/-- 接口律 1（边界合约）：`cleanSplitRule` 满足 `Chan.Proofs.InterfaceLaws.LawContracts`。 -/
theorem cleanSplit_contracts : LawContracts cleanSplitRule.{u} := by
  intro A _ k xs past i j h
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
  change cleanSplitScore xs past i j = some sc at hsc
  unfold cleanSplitScore at hsc
  cases hc : cleanSplitClass xs past i j with
  | none => simp [hc] at hsc
  | some _ =>
    unfold cleanSplitClass at hc
    split at hc
    · contradiction
    · rename_i hok
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hok
      exact ⟨hok.2, hok.1⟩

/-- 接口律 2（成核要求）：`cleanSplitRule` 满足 `Chan.Proofs.InterfaceLaws.LawSeeded`。 -/
theorem cleanSplit_seeded : LawSeeded cleanSplitRule.{u} := by
  intro A _ k xs past i j h
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
  change cleanSplitScore xs past i j = some sc at hsc
  unfold cleanSplitScore at hsc
  cases hc : cleanSplitClass xs past i j with
  | none => simp [hc] at hsc
  | some _ =>
    have hval := evalCleanSplitState_valid xs past i
    unfold cleanSplitClass at hc
    split at hc
    · contradiction
    · cases hst : evalCleanSplitState xs past i with
      | invalid => simp [hst] at hc
      | mid e2 e3 =>
        rw [hst] at hval
        obtain ⟨he2, _, _, hci, _⟩ := hval
        simp only [hst] at hc
        split at hc
        · rename_i hje2
          have hj : j = e2 := beq_iff_eq.mp hje2
          subst hj; subst he2
          refine ⟨by omega, ?_⟩
          apply List.any_eq_true.mpr
          exact ⟨0, by simp, by simpa using hci⟩
        · contradiction
      | last e3 =>
        rw [hst] at hval
        obtain ⟨he3, _, hci⟩ := hval
        simp only [hst] at hc
        split at hc
        · rename_i hje3
          have hj : j = e3 := beq_iff_eq.mp hje3
          subst hj; subst he3
          refine ⟨by omega, ?_⟩
          apply List.any_eq_true.mpr
          exact ⟨0, by simp, by simpa using hci⟩
        · contradiction
      | fresh =>
        simp only [hst] at hc
        cases hs : firstSeedFrom xs i with
        | none => simp [hs] at hc
        | some seed =>
          simp only [hs] at hc
          split at hc
          · contradiction
          · rename_i hjge
            have hinfo := firstSeedFrom_info hs
            refine ⟨by omega, ?_⟩
            apply List.any_eq_true.mpr
            refine ⟨seed - i, List.mem_range.mpr (by omega), ?_⟩
            rw [show i + (seed - i) = seed by omega]
            exact canSeedCenter_of_window3 hinfo.2.1

/-- 合法块至少三段：`cleanSplitRule` 满足 `Chan.Proofs.CanonicalTower.MinThree`。 -/
theorem cleanSplit_minThree : MinThree cleanSplitRule.{u} := by
  intro A _ k xs past i j sc h
  exact (cleanSplit_seeded k xs past i j (by simp [h])).1

/-- 严格保序嵌入不改变 `cleanSplitClass`。 -/
theorem cleanSplitClass_mapEmb (f : OrderEmb P Q) (xs : List (Seg P))
    (past : List Nat) (i j : Nat) :
    cleanSplitClass (xs.map (Seg.mapEmb f)) past i j = cleanSplitClass xs past i j := by
  unfold cleanSplitClass
  simp only [List.length_map, evalCleanSplitState_mapEmb]
  split
  · rfl
  · cases evalCleanSplitState xs past i with
    | invalid => rfl
    | mid _ _ => rfl
    | last _ => rfl
    | fresh =>
      rw [firstSeedFrom_mapEmb]
      cases firstSeedFrom xs i with
      | none => rfl
      | some seed =>
        simp only [cleanNineAt_mapEmb, window?_mapEmb, Option.isSome_map, nineAt_mapEmb,
          earlyTimingPullback_mapEmb, extract_map, blockExtWithin_mapEmb]
        split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · split
                · rfl
                · simp only [List.getElem?_map]
                  cases Center.window? xs seed j with
                  | none => rfl
                  | some z =>
                    cases xs[j]? with
                    | none => rfl
                    | some leave =>
                      have hrange : (Seg.mapEmb f leave).range = mapBarEmb f leave.range := rfl
                      simp only [Option.map_some, Center.extendsWith, centerMapEmb_core, hrange]
                      have he : decide (¬ overlaps (mapBarEmb f z.core) (mapBarEmb f leave.range)) =
                          decide (¬ overlaps z.core leave.range) :=
                        decide_eq_decide.mpr (not_congr (mapBarEmb_overlaps f z.core leave.range))
                      rw [he]

/-- 严格保序嵌入不改变 `cleanSplitScore`。 -/
theorem cleanSplitScore_mapEmb (f : OrderEmb P Q) (xs : List (Seg P))
    (past : List Nat) (i j : Nat) :
    cleanSplitScore (xs.map (Seg.mapEmb f)) past i j = cleanSplitScore xs past i j := by
  unfold cleanSplitScore
  simp only [cleanSplitClass_mapEmb]

/-- 严格保序嵌入不改变 `cleanSplitConfirmed`。 -/
theorem cleanSplitConfirmed_mapEmb (f : OrderEmb P Q) (xs : List (Seg P))
    (past : List Nat) (i j : Nat) :
    cleanSplitConfirmed (xs.map (Seg.mapEmb f)) past i j = cleanSplitConfirmed xs past i j := by
  unfold cleanSplitConfirmed
  simp only [cleanSplitScore_mapEmb, evalCleanSplitState_mapEmb, atCarryCap_mapEmb,
    cleanSplitClass_mapEmb]

/-- 接口律 3（序嵌入不变）：`cleanSplitRule` 满足 `Chan.Proofs.InterfaceLaws.LawOrderInvariant`。 -/
theorem cleanSplit_orderInvariant : LawOrderInvariant cleanSplitRule.{u} := by
  intro A B _ _ _ xs f past i j
  exact ⟨cleanSplitScore_mapEmb f xs past i j, cleanSplitConfirmed_mapEmb f xs past i j⟩

/-- 价格镜像对偶不改变 `cleanSplitClass`。 -/
theorem cleanSplitClass_dual (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    cleanSplitClass (xs.map dualSeg) past i j = cleanSplitClass xs past i j := by
  unfold cleanSplitClass
  simp only [List.length_map, evalCleanSplitState_dual]
  split
  · rfl
  · cases evalCleanSplitState xs past i with
    | invalid => rfl
    | mid _ _ => rfl
    | last _ => rfl
    | fresh =>
      rw [firstSeedFrom_dual]
      cases firstSeedFrom xs i with
      | none => rfl
      | some seed =>
        simp only [cleanNineAt_dual, window?_dual, Option.isSome_map, nineAt_dual,
          earlyTimingPullback_dual, extract_map, blockExtWithin_dual]
        split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split
              · rfl
              · split
                · rfl
                · simp only [List.getElem?_map]
                  cases Center.window? xs seed j with
                  | none => rfl
                  | some z =>
                    cases xs[j]? with
                    | none => rfl
                    | some leave =>
                      have hrange : (dualSeg leave).range = dualBar leave.range := rfl
                      simp only [Option.map_some, Center.extendsWith, dual_core, hrange]
                      have he : decide (¬ overlaps (dualBar z.core) (dualBar leave.range)) =
                          decide (¬ overlaps z.core leave.range) :=
                        decide_eq_decide.mpr (not_congr (dualBar_overlaps z.core leave.range))
                      rw [he]

/-- 价格镜像对偶不改变 `cleanSplitScore`。 -/
theorem cleanSplitScore_dual (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    cleanSplitScore (xs.map dualSeg) past i j = cleanSplitScore xs past i j := by
  unfold cleanSplitScore
  simp only [cleanSplitClass_dual]

/-- 价格镜像对偶不改变 `cleanSplitConfirmed`。 -/
theorem cleanSplitConfirmed_dual (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    cleanSplitConfirmed (xs.map dualSeg) past i j = cleanSplitConfirmed xs past i j := by
  unfold cleanSplitConfirmed
  simp only [cleanSplitScore_dual, evalCleanSplitState_dual, atCarryCap_dual,
    cleanSplitClass_dual]

/-- 接口律 4（镜像对偶不变）：`cleanSplitRule` 满足 `Chan.Proofs.InterfaceLaws.LawMirrorInvariant`。 -/
theorem cleanSplit_mirrorInvariant : LawMirrorInvariant cleanSplitRule.{u} := by
  intro A _ _ xs past i j
  exact ⟨cleanSplitScore_dual xs past i j, cleanSplitConfirmed_dual xs past i j⟩

end InterfaceClauses

section Determinism

variable {P : Type u} [LinearOrder P]

private theorem cleanSplit_class_zero {xs : List (Seg P)} {past : List Nat} {i j : Nat}
    (h : cleanSplitClass xs past i j = some 0) :
    evalCleanSplitState xs past i = .fresh ∧
    ∃ s, firstSeedFrom xs i = some s ∧
      ((j = s + 9 ∧ (Center.window? xs s j).isSome = true) ∨
       (j < s + 9 ∧
         ∃ (z : Center P) (v : Seg P),
           Center.window? xs s j = some z ∧ xs[j]? = some v ∧ ¬ z.extendsWith v)) := by
  unfold cleanSplitClass at h
  split at h
  · contradiction
  · cases hst : evalCleanSplitState xs past i with
    | invalid => simp [hst] at h
    | mid _ _ =>
      simp only [hst] at h
      split at h <;> simp at h
    | last _ =>
      simp only [hst] at h
      split at h <;> simp at h
    | fresh =>
      refine ⟨rfl, ?_⟩
      simp only [hst] at h
      cases hs : firstSeedFrom xs i with
      | none => simp [hs] at h
      | some s =>
        refine ⟨s, rfl, ?_⟩
        simp only [hs] at h
        split at h
        · contradiction
        · split at h
          · split at h <;> simp at h
          · split at h
            · rename_i hcap
              split at h
              · contradiction
              · rename_i hjne
                have hjeq : j = s + 9 := by simpa using hjne
                have hwin : (Center.window? xs s (s + 9)).isSome = true :=
                  (Bool.and_eq_true_iff.mp hcap).2
                exact Or.inl ⟨hjeq, hjeq ▸ hwin⟩
            · split at h
              · simp at h
              · split at h
                · contradiction
                · rename_i hlt9
                  cases hw : Center.window? xs s j with
                  | none => simp [hw] at h
                  | some z =>
                    cases hv : xs[j]? with
                    | none => simp [hw, hv] at h
                    | some v =>
                      simp only [hw, hv] at h
                      split at h
                      · rename_i hnot
                        exact Or.inr ⟨by omega, z, v, rfl, rfl, of_decide_eq_true hnot⟩
                      · contradiction

private theorem cleanSplit_zero_unique {xs : List (Seg P)} {past : List Nat} {i j l : Nat}
    (a : cleanSplitClass xs past i j = some 0) (b : cleanSplitClass xs past i l = some 0) :
    j = l := by
  wlog le : j ≤ l generalizing j l
  · exact (this b a (by omega)).symm
  by_contra ne
  obtain ⟨_, s, hs, h⟩ := cleanSplit_class_zero a
  obtain ⟨_, q, hq, t⟩ := cleanSplit_class_zero b
  rw [hs] at hq
  cases hq
  rcases h with ⟨hj, _⟩ | ⟨hj, z, v, hz, hv, notext⟩
  · rcases t with ⟨hl, _⟩ | ⟨hl, _⟩
    · omega
    · omega
  · rcases t with ⟨hl, hwin⟩ | ⟨hl, z', _, hw, _, _⟩
    · obtain ⟨z', hw⟩ := Option.isSome_iff_exists.mp hwin
      exact notext (before_longer hz hw (by omega) hv)
    · exact notext (before_longer hz hw (by omega) hv)

/-- 将 `cleanSplitScore = some sc` 拆解为类别与极小升级位置信息（供 `cleanSplit_det` 与 `cleanSplit_stable` 共用）。 -/
theorem cleanSplit_score_info {xs : List (Seg P)} {past : List Nat} {i j sc : Nat}
    (h : cleanSplitScore xs past i j = some sc) :
    (cleanSplitClass xs past i j = some 0 ∧ sc = 0) ∨
    (cleanSplitClass xs past i j = some 1 ∧
      (sc = 1 ∨ (sc = 2 ∧ ∀ t < j, cleanSplitClass xs past i t ≠ some 1))) := by
  unfold cleanSplitScore at h
  cases hc : cleanSplitClass xs past i j with
  | none => simp [hc] at h
  | some cls =>
    cases cls with
    | zero =>
      simp [hc] at h
      exact Or.inl ⟨rfl, h.symm⟩
    | succ n =>
      cases n with
      | zero =>
        simp only [hc] at h
        right; refine ⟨rfl, ?_⟩
        split at h
        · left; simpa using h.symm
        · right; refine ⟨by simpa using h.symm, fun t ht hct => ?_⟩
          rename_i hno
          exact hno (List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, beq_iff_eq.mpr hct⟩)
      | succ _ => simp [hc] at h

private theorem cleanSplit_upgraded_score {xs : List (Seg P)} {past : List Nat} {i j : Nat}
    (h : cleanSplitClass xs past i j = some 1) :
    ∃ t, t ≤ j ∧ cleanSplitClass xs past i t = some 1 ∧ cleanSplitScore xs past i t = some 2 := by
  classical
  let S := fun t => cleanSplitClass xs past i t = some 1
  have ex : ∃ t, S t := ⟨j, h⟩
  let t := Nat.find ex
  have ht : cleanSplitClass xs past i t = some 1 := Nat.find_spec ex
  have no : ∀ l < t, ¬ S l := fun l hl => Nat.find_min ex hl
  refine ⟨t, Nat.find_min' ex h, ht, ?_⟩
  simp only [cleanSplitScore, ht]
  have fail : ((List.range t).any fun l => cleanSplitClass xs past i l == some 1) = false := by
    simpa [S] using no
  rw [fail]
  rfl

/-- 规则级确定性：存在合法块尾时，恰有一个占优块尾（`Chan.Defs.Level.DeterministicRule`）。 -/
theorem cleanSplit_det : DeterministicRule cleanSplitRule.{u} := by
  intro A _ k xs past i
  apply det_at
  intro j l h g
  obtain ⟨a, ha, ij, bj, maxj⟩ := pref_info _ h
  obtain ⟨b, hb, il, bl, maxl⟩ := pref_info _ g
  have mj := ranked_mem cleanSplitRule ij bj ha
  have ml := ranked_mem cleanSplitRule il bl hb
  have same : a = b := Nat.le_antisymm (maxl _ mj) (maxj _ ml)
  subst b
  change cleanSplitScore xs past i j = some a at ha
  change cleanSplitScore xs past i l = some a at hb
  rcases cleanSplit_score_info ha with ⟨cj, rfl⟩ | ⟨cj, aa⟩
  · rcases cleanSplit_score_info hb with ⟨cl, _⟩ | ⟨_, _⟩
    · exact cleanSplit_zero_unique cj cl
    · omega
  · rcases cleanSplit_score_info hb with ⟨_, _⟩ | ⟨cl, bb⟩
    · omega
    · rcases aa with rfl | ⟨rfl, nj⟩
      · obtain ⟨t, _, _, st⟩ := cleanSplit_upgraded_score cj
        have ⟨it, bt⟩ := cleanSplit_contracts k xs past i t (by simp [cleanSplitRule, st])
        have h2 : (t, 2) ∈ cleanSplitRule.ends k xs past i :=
          ranked_mem cleanSplitRule it bt st
        exact False.elim (by have := maxj _ h2; omega)
      · rcases bb with _ | ⟨_, nl⟩
        · omega
        · by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hj | hl
          · exact nl _ hj cj
          · exact nj _ hl cl

end Determinism

end Chan.Proofs.CleanSplit
