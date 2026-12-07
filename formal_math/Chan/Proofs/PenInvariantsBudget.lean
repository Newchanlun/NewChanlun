module

public import Chan.Proofs.PenInvariantsBase

/-!
# 笔解析器修补预算充分性（#2560 第 1 项，R-5）

本模块形式化证明 #2560 第 1 项（预算充分 `R-5`）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，设扫描到的局部分型数为 n。
从解析器实际折栈得到的锚链出发，成功修补至多 2n² 次；以 2n²+1 为燃料返回的链，
再从链首调用 `Chan.Defs.Base.penPivots.penRepair` 必得 `none`，因而满足
`Chan.Defs.Base.penChoicesSaturated`。无额外输入前提。

势能论证的数学下界说明：
每个候选按 `Chan.Defs.Base.penPivots.preferPivot` 赋予取值于 `1 .. n` 的秩 `pivotRank`，
链势能 `chainPotential` 将每个端点计为 `n + pivotRank`。前端或尾端扩展新增一个端点且至多将
一个旧端点替换为其等值替身，即便旧端点降秩（真实降秩见证见
`ChanTest.PenInvariantsWitnesses.witness_climb14_preferEarlier_rank_drop`），旧端点至多损失
`n - 1` 秩，而新端点至少贡献 `n + 1`，净增至少 2；择优替换净增至少 1；内部细分新增两项。
普遍上界为 `2n²`，最坏步数紧性未定。由不动点到 `Chan.Defs.Base.penChoicesSaturated` 为
单向蕴含而非等价（反向反例见
`ChanTest.PenInvariantsWitnesses.witness_choicesSaturated_not_fixpoint`）。
-/

@[expose] public section

namespace Chan.Proofs.PenInvariantsBudget

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base
open Chan.Proofs.PenInvariantsBase

universe u
variable {P : Type u} [LinearOrder P]

/-! ## 第一部分：`penPivots.preferPivot` 严格偏序与候选秩 `pivotRank` -/

/-- 回答 #2560 第 1 项（R-5）势能基础：无额外前提，主干 `Chan.Defs.Base.penPivots.preferPivot` 非自反。 -/
theorem preferPivot_irrefl (tie : PenTiePolicy) (x : LocalFractal P) :
    penPivots.preferPivot tie x x = false := by
  unfold penPivots.preferPivot penPivots.betterExtreme penPivots.equalExtreme
  cases h : x.kind <;> cases tie <;> simp

/-- 回答 #2560 第 1 项（R-5）势能基础：前提为 `Chan.Defs.Base.penPivots.preferPivot` 的两步比较
`hxy` 与 `hyz`，结论是该偏好关系具有传递性。 -/
theorem preferPivot_trans (tie : PenTiePolicy) {x y z : LocalFractal P}
    (hxy : penPivots.preferPivot tie x y = true)
    (hyz : penPivots.preferPivot tie y z = true) :
    penPivots.preferPivot tie x z = true := by
  unfold penPivots.preferPivot penPivots.betterExtreme penPivots.equalExtreme at hxy hyz ⊢
  cases hx : x.kind <;> cases hy : y.kind <;> cases hz : z.kind <;> cases tie <;>
    simp [hx, hy, hz] at hxy hyz ⊢
  · rcases hxy with h1 | ⟨h1e, h1f⟩ <;> rcases hyz with h2 | ⟨h2e, h2f⟩
    · left; exact lt_trans h2 h1
    · left; rw [← h2e]; exact h1
    · left; rw [h1e]; exact h2
    · right; exact ⟨h1e.trans h2e, by omega⟩
  · rcases hxy with h1 | ⟨h1e, h1f⟩ <;> rcases hyz with h2 | ⟨h2e, h2f⟩
    · left; exact lt_trans h2 h1
    · left; rw [← h2e]; exact h1
    · left; rw [h1e]; exact h2
    · right; exact ⟨h1e.trans h2e, by omega⟩
  · rcases hxy with h1 | ⟨h1e, h1f⟩ <;> rcases hyz with h2 | ⟨h2e, h2f⟩
    · left; exact lt_trans h1 h2
    · left; rw [← h2e]; exact h1
    · left; rw [h1e]; exact h2
    · right; exact ⟨h1e.trans h2e, by omega⟩
  · rcases hxy with h1 | ⟨h1e, h1f⟩ <;> rcases hyz with h2 | ⟨h2e, h2f⟩
    · left; exact lt_trans h1 h2
    · left; rw [← h2e]; exact h1
    · left; rw [h1e]; exact h2
    · right; exact ⟨h1e.trans h2e, by omega⟩

private theorem filter_length_lt_length_of_exists_false {α : Type _} (p : α → Bool) :
    ∀ (l : List α), (∃ a ∈ l, p a = false) → (l.filter p).length < l.length
  | [], ⟨_, h, _⟩ => by simp at h
  | x :: xs, ⟨a, ha, hpa⟩ => by
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hle := List.length_filter_le p xs
      omega
    · have ih := filter_length_lt_length_of_exists_false p xs ⟨a, hmem, hpa⟩
      cases hpx : p x <;> simp only [List.filter_cons, hpx, ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

private theorem filter_length_lt_of_imp_exists {α : Type _} (p q : α → Bool) :
    ∀ (l : List α),
      (∀ x ∈ l, p x = true → q x = true) →
      (∃ a ∈ l, p a = false ∧ q a = true) →
      (l.filter p).length < (l.filter q).length
  | [], _, ⟨_, h, _⟩ => by simp at h
  | x :: xs, himp, ⟨a, ha, hpa, hqa⟩ => by
    have himp_xs : ∀ y ∈ xs, p y = true → q y = true :=
      fun y hy => himp y (List.mem_cons_of_mem _ hy)
    have hle_xs : (xs.filter p).length ≤ (xs.filter q).length := by
      clear ha hpa hqa himp x
      induction xs with
      | nil => simp
      | cons z zs ihz =>
        have hz : p z = true → q z = true := himp_xs z (by simp)
        have hzs : ∀ y ∈ zs, p y = true → q y = true := fun y hy => himp_xs y (by simp [hy])
        have hrec := ihz hzs
        cases hpz : p z <;> cases hqz : q z <;>
          simp only [List.filter_cons, hpz, hqz, ↓reduceIte, Bool.false_eq_true, List.length_cons]
        · exact hrec
        · omega
        · exact absurd (hz hpz) (by simp [hqz])
        · omega
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp only [List.filter_cons, hpa, hqa, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
    · have hrec := filter_length_lt_of_imp_exists p q xs himp_xs ⟨a, hmem, hpa, hqa⟩
      cases hpx : p x <;> cases hqx : q x <;>
        simp only [List.filter_cons, hpx, hqx, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      · exact hrec
      · omega
      · exact absurd (himp x (by simp) hpx) (by simp [hqx])
      · omega

/-- 候选分型在 `allPivots` 中的秩，定义为 `1` 加上被 `Chan.Defs.Base.penPivots.preferPivot`
严格劣于它的候选个数。对 `allPivots` 内成员，取值范围是 `1 .. allPivots.length`。 -/
def pivotRank (tie : PenTiePolicy) (allPivots : List (LocalFractal P)) (x : LocalFractal P) : Nat :=
  1 + (allPivots.filter (fun y => penPivots.preferPivot tie x y)).length

/-- 回答 #2560 第 1 项（R-5）势能基础：无额外前提，任意候选的 `pivotRank` 至少为 1。 -/
theorem pivotRank_pos (tie : PenTiePolicy) (allPivots : List (LocalFractal P)) (x : LocalFractal P) :
    1 ≤ pivotRank tie allPivots x := by
  unfold pivotRank
  omega

/-- 回答 #2560 第 1 项（R-5）势能基础：前提为 `x ∈ allPivots`，结论是 `pivotRank` 不超过
`allPivots.length`（因 `Chan.Defs.Base.penPivots.preferPivot` 非自反）。 -/
theorem pivotRank_le_length (tie : PenTiePolicy) (allPivots : List (LocalFractal P))
    {x : LocalFractal P} (hx : x ∈ allPivots) :
    pivotRank tie allPivots x ≤ allPivots.length := by
  unfold pivotRank
  have hlt := filter_length_lt_length_of_exists_false (fun y => penPivots.preferPivot tie x y)
    allPivots ⟨x, hx, preferPivot_irrefl tie x⟩
  omega

/-- 回答 #2560 第 1 项（R-5）势能基础：前提为旧端点 `a ∈ allPivots` 且
`Chan.Defs.Base.penPivots.preferPivot tie x a = true`，结论是 `pivotRank` 严格增大。 -/
theorem pivotRank_lt_of_prefer (tie : PenTiePolicy) (allPivots : List (LocalFractal P))
    {x a : LocalFractal P} (ha : a ∈ allPivots)
    (hpref : penPivots.preferPivot tie x a = true) :
    pivotRank tie allPivots a < pivotRank tie allPivots x := by
  unfold pivotRank
  have hlt := filter_length_lt_of_imp_exists
    (fun y => penPivots.preferPivot tie a y)
    (fun y => penPivots.preferPivot tie x y)
    allPivots
    (fun y _ hay => preferPivot_trans tie hpref hay)
    ⟨a, ha, preferPivot_irrefl tie a, hpref⟩
  omega

/-! ## 第二部分：链势能函数、上界与单步严格递增 -/

/-- 链势能：对链中每个端点计 `allPivots.length + pivotRank tie allPivots x` 之和。 -/
def chainPotential (tie : PenTiePolicy) (allPivots : List (LocalFractal P))
    (xs : List (LocalFractal P)) : Nat :=
  (xs.map (fun x => allPivots.length + pivotRank tie allPivots x)).sum

private theorem list_map_sum_le_mul {α : Type _} (f : α → Nat) (bound : Nat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ bound) → (l.map f).sum ≤ l.length * bound
  | [], _ => by simp
  | x :: xs, hb => by
    have hx := hb x (by simp)
    have hxs := list_map_sum_le_mul f bound xs (fun y hy => hb y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- 回答 #2560 第 1 项（R-5）势能上界：前提是 `xs ⊆ allPivots` 且两者均按
`Chan.Defs.Base.LocalFractal.first` 严格递增；结论是 `chainPotential tie allPivots xs ≤ 2 * n²`。 -/
theorem chainPotential_le_two_mul_sq (tie : PenTiePolicy) (allPivots xs : List (LocalFractal P))
    (hsub : xs ⊆ allPivots)
    (hxs_ord : xs.Pairwise (fun a b => a.first < b.first))
    (hall_ord : allPivots.Pairwise (fun a b => a.first < b.first)) :
    chainPotential tie allPivots xs ≤ 2 * allPivots.length ^ 2 := by
  unfold chainPotential
  have hsublist : xs.Sublist allPivots :=
    sublist_of_pairwise_lt_subset LocalFractal.first xs allPivots hxs_ord hall_ord hsub
  have hlen : xs.length ≤ allPivots.length := hsublist.length_le
  have hterm : ∀ x ∈ xs, allPivots.length + pivotRank tie allPivots x ≤ 2 * allPivots.length := by
    intro x hx
    have hr := pivotRank_le_length tie allPivots (hsub hx)
    omega
  have hsum := list_map_sum_le_mul (fun x => allPivots.length + pivotRank tie allPivots x)
    (2 * allPivots.length) xs hterm
  have hmul : xs.length * (2 * allPivots.length) ≤ allPivots.length * (2 * allPivots.length) :=
    Nat.mul_le_mul_right _ hlen
  have hsq : allPivots.length * (2 * allPivots.length) = 2 * allPivots.length ^ 2 := by
    rw [Nat.pow_two, Nat.mul_left_comm]
  omega

/-- 回答 #2560 第 1 项（R-5）核心势能递增引理：前提仅为 `xs ⊆ allPivots` 且
`Chan.Defs.Base.penPivots.penRepair` 返回 `some ys`（对任意布尔边谓词与前驱成立），
结论是 `chainPotential` 严格递增。 -/
theorem penRepair_potential_lt (tie : PenTiePolicy)
    (edge : LocalFractal P → LocalFractal P → Bool)
    (allPivots : List (LocalFractal P)) :
    ∀ (xs : List (LocalFractal P)) (prior : Option (LocalFractal P)) (ys : List (LocalFractal P)),
      xs ⊆ allPivots →
      penPivots.penRepair tie edge allPivots prior xs = some ys →
      chainPotential tie allPivots xs < chainPotential tie allPivots ys := by
  intro xs
  induction xs with
  | nil =>
    intro prior ys _ hrep
    simp [penPivots.penRepair] at hrep
  | cons a rest ih =>
    intro prior ys hxs hrep
    obtain ⟨ha_mem, hrest_mem⟩ := List.cons_subset.mp hxs
    have ha_rank_le : pivotRank tie allPivots a ≤ allPivots.length :=
      pivotRank_le_length tie allPivots ha_mem
    unfold penPivots.penRepair at hrep
    dsimp only at hrep
    generalize hprep :
      (if prior.isNone then
        (a :: allPivots).findSome? (fun x =>
          if penPivots.equalExtreme x a && rest.head?.all (edge x ·) then
            (allPivots.find? (edge · x)).map (·, x)
          else none)
      else none) = prepend at hrep
    generalize happ :
      (if rest.head?.isNone then
        (a :: allPivots).findSome? (fun x =>
          if penPivots.equalExtreme x a && prior.all (edge · x) then
            (allPivots.find? (edge x ·)).map (x, ·)
          else none)
      else none) = append at hrep
    cases prepend with
    | some xy =>
      rcases xy with ⟨x, y⟩
      simp only [Option.some.injEq] at hrep
      subst hrep
      have hx_pos := pivotRank_pos tie allPivots x
      have hy_pos := pivotRank_pos tie allPivots y
      simp only [chainPotential, List.map_cons, List.sum_cons]
      omega
    | none =>
      cases append with
      | some xy =>
        rcases xy with ⟨x, y⟩
        simp only [Option.some.injEq] at hrep
        subst hrep
        have hrest_nil : rest = [] := by
          cases rest with
          | nil => rfl
          | cons b bs =>
            simp at happ
        subst hrest_nil
        have hx_pos := pivotRank_pos tie allPivots x
        have hy_pos := pivotRank_pos tie allPivots y
        simp only [chainPotential, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      | none =>
        dsimp only at hrep
        cases hfind : allPivots.find? (fun x =>
            penPivots.preferPivot tie x a && prior.all (edge · x) && rest.head?.all (edge x ·)) with
        | some x =>
          rw [hfind] at hrep
          simp only [Option.some.injEq] at hrep
          subst hrep
          have hx_cond := List.find?_some hfind
          simp only [Bool.and_eq_true] at hx_cond
          have hlt := pivotRank_lt_of_prefer tie allPivots ha_mem hx_cond.1.1
          simp only [chainPotential, List.map_cons, List.sum_cons]
          omega
        | none =>
          rw [hfind] at hrep
          dsimp only at hrep
          generalize hins :
            (rest.head?.bind fun b =>
              let interior := allPivots.filter (fun x => a.first < x.first && x.first < b.first)
              interior.findSome? fun x =>
                if edge a x then (interior.find? (fun y => edge x y && edge y b)).map (x, ·)
                else none) = insertions at hrep
          cases insertions with
          | some xy =>
            rcases xy with ⟨x, y⟩
            simp only [Option.some.injEq] at hrep
            subst hrep
            have hx_pos := pivotRank_pos tie allPivots x
            have hy_pos := pivotRank_pos tie allPivots y
            simp only [chainPotential, List.map_cons, List.sum_cons]
            omega
          | none =>
            simp only [Option.map_eq_some_iff] at hrep
            obtain ⟨rest', hrec, hys⟩ := hrep
            subst hys
            have hlt := ih (some a) rest' hrest_mem hrec
            simp only [chainPotential, List.map_cons, List.sum_cons] at hlt ⊢
            omega

/-! ## 第三部分：预算充分性定理（R-5）与饱和推论 -/

/-- 回答 #2560 第 1 项（R-5）一般燃料充分引理（对 `fuel` 归纳）。
前提是候选集 `allPivots` 按 `Chan.Defs.Base.LocalFractal.first` 严格递增、边沿两端的 `Chan.Defs.Base.LocalFractal.first` 严格前进、
`xs ⊆ allPivots` 且为合法边链、且 `2 * allPivots.length ^ 2 ≤ chainPotential tie allPivots xs + fuel`；
结论是经 `Chan.Defs.Base.penPivots.saturatePivots` 后再从链首调用 `Chan.Defs.Base.penPivots.penRepair`
必得 `none`。 -/
theorem saturatePivots_fixpoint_of_budget (tie : PenTiePolicy)
    (edge : LocalFractal P → LocalFractal P → Bool)
    (allPivots : List (LocalFractal P))
    (hedge_lt : ∀ a b, edge a b = true → a.first < b.first)
    (hall_ord : allPivots.Pairwise (fun a b => a.first < b.first)) :
    ∀ (fuel : Nat) (xs : List (LocalFractal P)),
      xs ⊆ allPivots →
      xs.IsChain (EdgeRel edge) →
      2 * allPivots.length ^ 2 ≤ chainPotential tie allPivots xs + fuel →
      penPivots.penRepair tie edge allPivots none
        (penPivots.saturatePivots tie edge allPivots fuel xs) = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro xs hsub hch hbud
    simp only [penPivots.saturatePivots]
    cases hrep : penPivots.penRepair tie edge allPivots none xs with
    | none => rfl
    | some ys =>
      obtain ⟨hys_sub, hys_ch, _, _⟩ :=
        penRepair_preserves_all tie edge allPivots xs none ys hsub hch (by simp) hrep
      have hlt := penRepair_potential_lt tie edge allPivots xs none ys hsub hrep
      have hys_ord : ys.Pairwise (fun a b => a.first < b.first) :=
        (hys_ch.imp (fun {_ _} h => hedge_lt _ _ h)).pairwise
      have hys_le := chainPotential_le_two_mul_sq tie allPivots ys hys_sub hys_ord hall_ord
      omega
  | succ f ih =>
    intro xs hsub hch hbud
    simp only [penPivots.saturatePivots]
    cases hrep : penPivots.penRepair tie edge allPivots none xs with
    | none => exact hrep
    | some ys =>
      obtain ⟨hys_sub, hys_ch, _, _⟩ :=
        penRepair_preserves_all tie edge allPivots xs none ys hsub hch (by simp) hrep
      have hlt := penRepair_potential_lt tie edge allPivots xs none ys hsub hrep
      exact ih ys hys_sub hys_ch (by omega)

/-- 回答 #2560 第 1 项（预算充分 `R-5`）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，设扫描到的局部分型数为 n。
从解析器实际折栈得到的锚链出发，成功修补至多 2n² 次；以 2n²+1 为燃料返回的链
`Chan.Defs.Base.penPivots`，再从链首调用 `Chan.Defs.Base.penPivots.penRepair` 必得 `none`，
因而满足 `Chan.Defs.Base.penChoicesSaturated`。无额外输入前提。
引用主干声明 `Chan.Defs.Base.scanLocalFractals`、`Chan.Defs.Base.ValidPenPair`、
`Chan.Defs.Base.penPivots` 与 `Chan.Defs.Base.penPivots.penRepair`。 -/
theorem r5_penPivots_budget_sufficient (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    let allPivots := scanLocalFractals bars
    let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
    penPivots.penRepair tie edge allPivots none (penPivots r bars tie) = none := by
  unfold penPivots
  dsimp only
  let S := scanLocalFractals bars
  let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
  let st := S.foldl (penPivots.stepPivots edge) []
  have hst : StackInv S edge st := (foldl_stepPivots_inv edge S (fun _ h => h) [] (by simp [StackInv])).1
  have hinit_sub : ((st.head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []) ⊆ S := by
    cases h : st with
    | nil => simp
    | cons c cs =>
      have hm := hst c (by simp [h]) c.first (by simp)
      intro z hz
      simp only [List.head?_cons, Option.map_some, Option.getD_some, List.mem_reverse, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact hm.1
      · exact hm.2.1 hz'
  have hinit_ch : ((st.head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []).IsChain (EdgeRel edge) := by
    cases h : st with
    | nil => simp
    | cons c cs =>
      have hm := hst c (by simp [h]) c.first (by simp)
      simpa using hm.2.2
  have hedge_lt : ∀ a b, edge a b = true → a.first < b.first := by
    intro a b h
    have hv : ValidPenPair r bars a b := of_decide_eq_true h
    have := hv.2.1
    omega
  exact saturatePivots_fixpoint_of_budget tie edge S hedge_lt (scanLocalFractals_pairwise_first bars)
    (2 * S.length ^ 2 + 1) _ hinit_sub hinit_ch (by omega)

/-- 回答 #2560 第 1 项（预算充分 `R-5`，显式从折栈锚链 `init` 出发的展开表述）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，设扫描到的局部分型数为 n。
从解析器实际折栈 `Chan.Defs.Base.penPivots.stepPivots` 得到的锚链出发，成功修补至多 2n² 次；
以 2n²+1 为燃料经 `Chan.Defs.Base.penPivots.saturatePivots` 返回的链，再从链首调用
`Chan.Defs.Base.penPivots.penRepair` 必得 `none`，因而满足 `Chan.Defs.Base.penChoicesSaturated`。
无额外输入前提。引用主干声明 `Chan.Defs.Base.scanLocalFractals`、`Chan.Defs.Base.ValidPenPair`、
`Chan.Defs.Base.penPivots.stepPivots`、`Chan.Defs.Base.penPivots.saturatePivots` 与
`Chan.Defs.Base.penPivots.penRepair`。 -/
theorem r5_saturatePivots_reaches_fixpoint (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    let allPivots := scanLocalFractals bars
    let edge : LocalFractal P → LocalFractal P → Bool := fun a b => decide (ValidPenPair r bars a b)
    let init := ((allPivots.foldl (penPivots.stepPivots edge) []).head?.map
      (fun c => (c.first.1 :: c.first.2).reverse)).getD []
    let out := penPivots.saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1) init
    penPivots.penRepair tie edge allPivots none out = none :=
  r5_penPivots_budget_sufficient r bars tie

/-! ## 第四部分：从 `penPivots.penRepair` 返回 `none` 推出 `penChoicesSaturated = true` -/

/-- 回答 #2560 第 1 项与第 2 项的桥接引理（单向蕴含，反向不成立）：
前提是 `Chan.Defs.Base.penPivots.penRepair` 对以 `Chan.Defs.Base.ValidPenPair` 决定的边谓词返回 `none`；
结论是满足 `Chan.Defs.Base.penChoicesSaturated`。 -/
theorem penChoicesSaturated_of_penRepair_none (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy) (allPivots : List (LocalFractal P)) :
    ∀ (xs : List (LocalFractal P)) (prior : Option (LocalFractal P)),
      penPivots.penRepair tie (fun a b => decide (ValidPenPair r bars a b)) allPivots prior xs = none →
      penChoicesSaturated r bars allPivots prior xs = true := by
  intro xs
  induction xs with
  | nil =>
    intro prior _
    simp [penChoicesSaturated]
  | cons a rest ih =>
    intro prior hrep
    let edge : LocalFractal P → LocalFractal P → Bool := fun x y => decide (ValidPenPair r bars x y)
    unfold penPivots.penRepair at hrep
    dsimp only at hrep
    generalize hprep :
      (if prior.isNone then
        (a :: allPivots).findSome? (fun x =>
          if penPivots.equalExtreme x a && rest.head?.all (edge x ·) then
            (allPivots.find? (edge · x)).map (·, x)
          else none)
      else none) = prepend at hrep
    generalize happ :
      (if rest.head?.isNone then
        (a :: allPivots).findSome? (fun x =>
          if penPivots.equalExtreme x a && prior.all (edge · x) then
            (allPivots.find? (edge x ·)).map (x, ·)
          else none)
      else none) = append at hrep
    have hprep_none : prepend = none := by
      cases prepend with
      | none => rfl
      | some _ => simp at hrep
    rw [hprep_none] at hrep
    have happ_none : append = none := by
      cases append with
      | none => rfl
      | some _ => simp at hrep
    rw [happ_none] at hrep
    dsimp only at hrep
    cases hfind : allPivots.find? (fun x =>
        penPivots.preferPivot tie x a && prior.all (edge · x) && rest.head?.all (edge x ·)) with
    | some _ =>
      rw [hfind] at hrep
      simp at hrep
    | none =>
      rw [hfind] at hrep
      dsimp only at hrep
      generalize hins :
        (rest.head?.bind fun b =>
          let interior := allPivots.filter (fun x => a.first < x.first && x.first < b.first)
          interior.findSome? fun x =>
            if edge a x then (interior.find? (fun y => edge x y && edge y b)).map (x, ·)
            else none) = insertions at hrep
      cases insertions with
      | some _ => simp at hrep
      | none =>
        have hrec_none : penPivots.penRepair tie edge allPivots (some a) rest = none := by
          exact Option.map_eq_none_iff.mp hrep
        have hcanExt1 : (prior.isNone && allPivots.any (fun x =>
            (x.kind = a.kind && x.extreme = a.extreme) && rest.head?.all (edge x ·) &&
              allPivots.any (edge · x))) = false := by
          cases hp : prior.isNone with
          | false => simp
          | true =>
            simp only [Bool.true_and, List.any_eq_false, Bool.and_eq_true, not_and]
            intro x hx hcond
            rw [hp, ite_eq_left rfl] at hprep
            rw [hprep_none] at hprep
            have hx' : x ∈ a :: allPivots := List.mem_cons_of_mem _ hx
            have hnone := List.findSome?_eq_none_iff.mp hprep x hx'
            have heq : (penPivots.equalExtreme x a && rest.head?.all (edge x ·)) = true := by
              simpa [penPivots.equalExtreme] using hcond
            simp only [heq, ↓reduceIte, Option.map_eq_none_iff] at hnone
            intro hany
            obtain ⟨u, hu, heux⟩ := List.any_eq_true.mp hany
            have hcontra := List.find?_eq_none.mp hnone u hu
            exact hcontra heux
        have hcanExt2 : (rest.head?.isNone && allPivots.any (fun x =>
            (x.kind = a.kind && x.extreme = a.extreme) && prior.all (edge · x) &&
              allPivots.any (edge x ·))) = false := by
          cases hn : rest.head?.isNone with
          | false => simp
          | true =>
            simp only [Bool.true_and, List.any_eq_false, Bool.and_eq_true, not_and]
            intro x hx hcond
            rw [hn, ite_eq_left rfl] at happ
            rw [happ_none] at happ
            have hx' : x ∈ a :: allPivots := List.mem_cons_of_mem _ hx
            have hnone := List.findSome?_eq_none_iff.mp happ x hx'
            have heq : (penPivots.equalExtreme x a && prior.all (edge · x)) = true := by
              simpa [penPivots.equalExtreme] using hcond
            simp only [heq, ↓reduceIte, Option.map_eq_none_iff] at hnone
            intro hany
            obtain ⟨v, hv, hexv⟩ := List.any_eq_true.mp hany
            have hcontra := List.find?_eq_none.mp hnone v hv
            exact hcontra hexv
        have hdom : (allPivots.any fun x =>
            x.kind = a.kind && (if a.kind = .top then a.extreme < x.extreme else x.extreme < a.extreme) &&
              prior.all (edge · x) && rest.head?.all (edge x ·)) = false := by
          rw [List.any_eq_false]
          intro x hx htrue
          simp only [Bool.and_eq_true] at htrue
          have hbet : penPivots.betterExtreme x a = true := by
            unfold penPivots.betterExtreme
            exact Bool.and_eq_true _ _ |>.mpr htrue.1.1
          have hpref : penPivots.preferPivot tie x a = true := by
            unfold penPivots.preferPivot
            simp [hbet]
          have hcontra := List.find?_eq_none.mp hfind x hx
          exact hcontra (by simp [hpref, htrue.1.2, htrue.2])
        have hsubdiv : (rest.head?.any fun b =>
            let interior := allPivots.filter (fun x => a.first < x.first && x.first < b.first)
            interior.any fun x => edge a x && interior.any (fun y => edge x y && edge y b)) = false := by
          cases hrest : rest.head? with
          | none => simp
          | some b =>
            rw [hrest] at hins
            simp only [Option.bind_some] at hins
            simp only [Option.any_some]
            rw [List.any_eq_false]
            intro x hx htrue
            simp only [Bool.and_eq_true] at htrue
            have hnone := List.findSome?_eq_none_iff.mp hins x hx
            simp only [htrue.1, ↓reduceIte, Option.map_eq_none_iff] at hnone
            obtain ⟨y, hy, hxyb⟩ := List.any_eq_true.mp htrue.2
            exact List.find?_eq_none.mp hnone y hy hxyb
        have htail := ih (some a) hrec_none
        unfold penChoicesSaturated
        dsimp only
        change !((prior.isNone && allPivots.any (fun x =>
            (x.kind = a.kind && x.extreme = a.extreme) && rest.head?.all (edge x ·) &&
              allPivots.any (edge · x))) ||
          (rest.head?.isNone && allPivots.any (fun x =>
            (x.kind = a.kind && x.extreme = a.extreme) && prior.all (edge · x) &&
              allPivots.any (edge x ·)))) &&
          !(allPivots.any fun x =>
            x.kind = a.kind && (if a.kind = .top then a.extreme < x.extreme else x.extreme < a.extreme) &&
              prior.all (edge · x) && rest.head?.all (edge x ·)) &&
          !(rest.head?.any fun b =>
            let interior := allPivots.filter (fun x => a.first < x.first && x.first < b.first)
            interior.any fun x => edge a x && interior.any (fun y => edge x y && edge y b)) &&
          penChoicesSaturated r bars allPivots (some a) rest = true
        rw [hcanExt1, hcanExt2, hdom, hsubdiv, htail]
        rfl

/-- 回答 #2560 第 1 项（预算充分 `R-5` 的饱和推论）与第 2 项（INV-1 饱和项）：
对任意线性序价格类型、笔规则、合并 K 线列与破平策略，无额外输入前提，
`Chan.Defs.Base.penPivots` 的输出必然满足强化饱和条件 `Chan.Defs.Base.penChoicesSaturated`。
引用主干声明 `Chan.Defs.Base.penChoicesSaturated`、`Chan.Defs.Base.scanLocalFractals` 与
`Chan.Defs.Base.penPivots`。 -/
theorem penPivots_choicesSaturated (r : PenRule) (bars : List (MergedBar P))
    (tie : PenTiePolicy := .preferEarlier) :
    penChoicesSaturated r bars (scanLocalFractals bars) none (penPivots r bars tie) = true :=
  penChoicesSaturated_of_penRepair_none r bars tie (scanLocalFractals bars) (penPivots r bars tie) none
    (r5_penPivots_budget_sufficient r bars tie)

end Chan.Proofs.PenInvariantsBudget
