module

public import ChanLab.Proved.Tower.Evaluator
import Chan.Proofs.CanonicalTowerExistence

/-!
# 规范塔已确认切点的前缀稳定性

本模块定义可直接求值的已确认行走 `confirmedWalk`、`confirmedRow` 与已确认塔 `confirmedCuts`，
并证明在主线接口律 `InterfaceLaws` 与规则级确定性 `DeterministicRule` 下：
1. 第一层：段列 `xs` 是 `ys` 的前缀时，`confirmedRow r k xs` 是 `walkRow r k ys [] 0` 与
   `confirmedRow r k ys` 的前缀；
2. 底层交替段列延拓时，`canonicalCuts` 第 0 行里由 `confirmedRow` 给出的部分是延拓后第 0 行的前缀；
3. 高层：已确认块粗化出的上层段列是延拓后上层段列的前缀，并逐层推出已确认塔的每一行都是
   延拓后规范塔对应行与已确认塔对应行的前缀；
4. 规则凡有评分即已确认时，已确认行等于规范行、已确认塔等于规范塔，规范塔整体前缀稳定。

以上均不需要 `MinThree`（接口律本身已蕴含三段下界，见主线 `min3_of_laws`）。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level
open Chan.Proofs.CanonicalTower

universe u

@[expose] public section

/-- 已确认行走：沿 `walkRow` 的同一轨迹推进，遇到第一个未确认的占优块即停止。 -/
def confirmedWalk {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (k : Nat)
    (xs : List (Seg P)) (past : List Nat) (i : Nat) : List Nat :=
  match _h : winners r k xs past i with
  | [j] => if r.confirmed k xs past i j then j :: confirmedWalk r k xs (i :: past) j else []
  | _ => []
termination_by xs.length - i
decreasing_by
  obtain ⟨_, hm⟩ := winner_mem r k xs _h
  obtain ⟨hij, hjlen, _⟩ := mem_ends r k xs hm
  omega

/-- 层深 `k` 上从起点 0、空历史出发的已确认切点行（不含起点 0）。 -/
def confirmedRow {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (k : Nat)
    (xs : List (Seg P)) : List Nat :=
  confirmedWalk r k xs [] 0

/-- 带层深燃料的已确认塔：每层只取已确认行 `confirmedRow`，映射回底层原始坐标后经 `Stage.ascend`
粗化上升；上一层只读取由已确认块粗化出的段。写法与 `canonicalCutsGo` 逐项平行。 -/
def confirmedCutsGo {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (dir : CoarseDirPolicy)
    (k : Nat) (s : Stage P) : Nat → List (List Nat)
  | 0 => []
  | fuel + 1 =>
    match confirmedRow r k s.items with
    | [] => []
    | j :: js =>
      let raw := (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0)
      match s.ascend dir raw with
      | some (_, up) => raw :: confirmedCutsGo r dir (k + 1) up fuel
      | none => []

/-- 整座已确认塔的切点：从 `Stage.bottom base`、层深 0 起算，层深燃料取 `base.items.length`。 -/
def confirmedCuts {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (dir : CoarseDirPolicy)
    (base : AltSeq P) : List (List Nat) :=
  confirmedCutsGo r dir 0 (Stage.bottom base) base.items.length

end

public section

variable {P : Type u} [LinearOrder P]

/-- 辅助引理：唯一占优块尾为 `j` 时 `walkRow` 前进一步。 -/
theorem walkRow_cons (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) {past : List Nat}
    {i j : Nat} (hw : winners r k xs past i = [j]) :
    walkRow r k xs past i = j :: walkRow r k xs (i :: past) j := by
  rw [walkRow]
  split
  · rename_i j' h
    rw [hw] at h
    simp only [List.cons.injEq, and_true] at h
    subst h
    rfl
  · rename_i hne
    exact False.elim (hne j hw)

/-- 辅助引理：`confirmedWalk` 要么为空，要么是唯一占优且已确认的一步接着递归。 -/
theorem confirmedWalk_cases (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) :
    confirmedWalk r k xs past i = [] ∨
      ∃ j, winners r k xs past i = [j] ∧ r.confirmed k xs past i j = true ∧
        confirmedWalk r k xs past i = j :: confirmedWalk r k xs (i :: past) j := by
  rw [confirmedWalk]
  split
  · rename_i j hw
    by_cases hc : r.confirmed k xs past i j = true
    · refine Or.inr ⟨j, hw, hc, ?_⟩
      simp only [hc, ↓reduceIte]
    · left
      simp [hc]
  · exact Or.inl rfl

/-- 辅助引理：同一段列上，`confirmedWalk` 是 `walkRow` 的前缀。 -/
theorem confirmedWalk_prefix_walkRow (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) :
    confirmedWalk r k xs past i <+: walkRow r k xs past i := by
  rcases confirmedWalk_cases r k xs past i with h | ⟨j, hw, _, h⟩
  · rw [h]; exact List.nil_prefix
  · obtain ⟨_, hm⟩ := winner_mem r k xs hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends r k xs hm
    rw [h, walkRow_cons r k xs hw]
    exact List.cons_prefix_cons.mpr ⟨rfl, confirmedWalk_prefix_walkRow r k xs (i :: past) j⟩
termination_by xs.length - i

/-- 辅助引理（单步稳定）：接口律与规则级确定性下，`xs` 上已确认的唯一占优块尾 `j`
在任意以 `xs` 为前缀的 `ys` 上仍是唯一占优块尾，且仍已确认。 -/
theorem winners_stable {r : BlockRule.{u}} (hl : InterfaceLaws r) (hd : DeterministicRule r)
    (k : Nat) {xs ys : List (Seg P)} (hpre : xs <+: ys) {past : List Nat} {i j : Nat}
    (hw : winners r k xs past i = [j]) (hc : r.confirmed k xs past i j = true) :
    winners r k ys past i = [j] ∧ r.confirmed k ys past i j = true := by
  obtain ⟨sc, hm⟩ := winner_mem r k xs hw
  obtain ⟨hij, hjlen, hr⟩ := mem_ends r k xs hm
  have hlaw := hl k xs ys (⟨id, fun _ _ => Iff.rfl⟩ : Chan.Defs.Path.OrderEmb P P) past i j
  simp only [checkStageInterfaceLaws, Bool.and_eq_true_iff] at hlaw
  have hst := hlaw.2
  have hpf : xs.isPrefixOf ys = true := List.isPrefixOf_iff_prefix.mpr hpre
  simp only [hc, hpf, Bool.not_true, Bool.false_or, Bool.and_eq_true_iff,
    decide_eq_true_eq] at hst
  obtain ⟨⟨⟨⟨_, _⟩, hry⟩, hpy⟩, hcy⟩ := hst
  have hylen : j ≤ ys.length := le_trans hjlen hpre.length_le
  have hmy : (j, sc) ∈ r.ends k ys past i := by
    apply List.mem_filterMap.mpr
    refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
    simp [hij, hry, hr]
  have hjy : j ∈ winners r k ys past i := by
    apply List.mem_map.mpr
    exact ⟨(j, sc), List.mem_filter.mpr ⟨hmy, hpy⟩, rfl⟩
  have hne : r.ends k ys past i ≠ [] := List.ne_nil_of_mem hmy
  have hlen : (winners r k ys past i).length = 1 := by
    simpa [winners] using hd k ys past i hne
  obtain ⟨j', hj'⟩ := List.length_eq_one_iff.mp hlen
  rw [hj'] at hjy ⊢
  simp only [List.mem_singleton] at hjy
  subst hjy
  exact ⟨rfl, hcy⟩

/-- 第一层稳定性（行走形式）：`xs` 是 `ys` 的前缀时，`xs` 上的已确认行走同时是
`ys` 上占优行走与已确认行走的前缀。 -/
theorem confirmedWalk_stable {r : BlockRule.{u}} (hl : InterfaceLaws r) (hd : DeterministicRule r)
    (k : Nat) {xs ys : List (Seg P)} (hpre : xs <+: ys) (past : List Nat) (i : Nat) :
    confirmedWalk r k xs past i <+: walkRow r k ys past i ∧
      confirmedWalk r k xs past i <+: confirmedWalk r k ys past i := by
  rcases confirmedWalk_cases r k xs past i with h | ⟨j, hw, hc, h⟩
  · rw [h]; exact ⟨List.nil_prefix, List.nil_prefix⟩
  · obtain ⟨_, hm⟩ := winner_mem r k xs hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends r k xs hm
    obtain ⟨hwy, hcy⟩ := winners_stable hl hd k hpre hw hc
    obtain ⟨ih1, ih2⟩ := confirmedWalk_stable hl hd k hpre (i :: past) j
    rcases confirmedWalk_cases r k ys past i with hy | ⟨j', hw', _, hy⟩
    · rw [confirmedWalk] at hy
      split at hy
      · rename_i j'' h''
        rw [hwy] at h''
        simp only [List.cons.injEq, and_true] at h''
        subst h''
        simp [hcy] at hy
      · rename_i hne
        exact False.elim (hne j hwy)
    · rw [hwy] at hw'
      simp only [List.cons.injEq, and_true] at hw'
      subst hw'
      rw [h, hy, walkRow_cons r k ys hwy]
      exact ⟨List.cons_prefix_cons.mpr ⟨rfl, ih1⟩, List.cons_prefix_cons.mpr ⟨rfl, ih2⟩⟩
termination_by xs.length - i

/-- 第一层稳定性（核心）：接口律与规则级确定性下，`xs` 是 `ys` 的前缀时，
`confirmedRow r k xs` 是 `walkRow r k ys [] 0` 的前缀。 -/
theorem confirmedRow_prefix_walkRow {r : BlockRule.{u}} (hl : InterfaceLaws r)
    (hd : DeterministicRule r) (k : Nat) {xs ys : List (Seg P)} (hpre : xs <+: ys) :
    confirmedRow r k xs <+: walkRow r k ys [] 0 :=
  (confirmedWalk_stable hl hd k hpre [] 0).1

/-- 第一层稳定性（确认只增不减）：接口律与规则级确定性下，`xs` 是 `ys` 的前缀时，
`confirmedRow r k xs` 是 `confirmedRow r k ys` 的前缀。 -/
theorem confirmedRow_mono {r : BlockRule.{u}} (hl : InterfaceLaws r)
    (hd : DeterministicRule r) (k : Nat) {xs ys : List (Seg P)} (hpre : xs <+: ys) :
    confirmedRow r k xs <+: confirmedRow r k ys :=
  (confirmedWalk_stable hl hd k hpre [] 0).2

/-! ## 高层：已确认块粗化出的上层段与逐层稳定 -/

/-- 辅助引理：两条前缀相关的列表逐位配对后仍保持前缀关系。 -/
theorem zip_prefix {a a' b b' : List Nat} (ha : a <+: a') (hb : b <+: b') :
    a.zip b <+: a'.zip b' := by
  induction a generalizing a' b b' with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨t, rfl⟩ := ha
    cases b with
    | nil => simp
    | cons y ys =>
      obtain ⟨u, rfl⟩ := hb
      simp only [List.cons_append, List.zip_cons_cons]
      exact List.cons_prefix_cons.mpr ⟨rfl, ih (List.prefix_append _ _) (List.prefix_append _ _)⟩

/-- 辅助引理：前缀上两函数逐点一致时，`Option` 版 `mapM` 的成功结果保持前缀关系。 -/
theorem mapM_prefix {α β : Type _} {f g : α → Option β} :
    ∀ {l l' : List α} {bs bs' : List β}, l <+: l' → (∀ a ∈ l, f a = g a) →
      l.mapM f = some bs → l'.mapM g = some bs' → bs <+: bs'
  | [], _, bs, _, _, _, h, _ => by
    simp at h
    subst h
    exact List.nil_prefix
  | a :: l, l', bs, bs', hp, hfg, h, h' => by
    obtain ⟨t, rfl⟩ := hp
    simp only [List.cons_append, List.mapM_cons, bind_pure_comp] at h h'
    rw [hfg a List.mem_cons_self] at h
    cases ha : g a with
    | none => simp [ha] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [ha, hl] at h
      | some cs =>
        cases hl' : (l ++ t).mapM g with
        | none => simp [ha, hl'] at h'
        | some cs' =>
          simp [ha, hl] at h
          simp [ha, hl'] at h'
          subst h h'
          exact List.cons_prefix_cons.mpr ⟨rfl, mapM_prefix (List.prefix_append l t)
            (fun x hx => hfg x (List.mem_cons_of_mem a hx)) hl hl'⟩

/-- 辅助引理：前缀上两函数逐点一致时，`map` 的结果保持前缀关系。 -/
theorem map_prefix {α β : Type _} {f g : α → β} {l l' : List α} (hp : l <+: l')
    (hfg : ∀ a ∈ l, f a = g a) : l.map f <+: l'.map g := by
  obtain ⟨t, rfl⟩ := hp
  refine ⟨t.map g, ?_⟩
  rw [List.map_append, List.map_congr_left hfg]

/-- 辅助引理：前缀内的下标在前缀与全表上读数相同。 -/
theorem getElem?_of_prefix {α : Type _} {l l' : List α} (hp : l <+: l') {i : Nat}
    (hi : i < l.length) : l[i]? = l'[i]? := by
  obtain ⟨t, rfl⟩ := hp
  rw [List.getElem?_append_left hi]

/-- 辅助引理：块尾不超过 `xs` 长度时，粗化只读取块内段，在任意以 `xs` 为前缀的 `ys` 上结果相同。 -/
theorem coarsen_of_prefix {xs ys : List (Seg P)} (hp : xs <+: ys) (dir : CoarseDirPolicy)
    {i j : Nat} (hj : j ≤ xs.length) :
    BlockRule.coarsen xs i j dir = BlockRule.coarsen ys i j dir := by
  obtain ⟨t, rfl⟩ := hp
  by_cases hij : i < j
  · have hd : (xs ++ t).drop i = xs.drop i ++ t := List.drop_append_of_le_length (by omega)
    have hext : (xs ++ t).extract i j = xs.extract i j := by
      simp only [List.extract_eq_take_drop, hd]
      rw [List.take_append_of_le_length (by simp; omega)]
    unfold BlockRule.coarsen
    rw [hext]
    simp [hij, hj, show j ≤ xs.length + t.length by omega]
  · simp [BlockRule.coarsen, hij]

/-- 辅助引理：严格递增且不越界的切点表，逐块粗化必成功，块数等于切点数减一。 -/
theorem coarsen_mapM_exists (xs : List (Seg P)) (dir : CoarseDirPolicy) :
    ∀ {a : Nat} {l : List Nat}, (a :: l).IsChain (· < ·) → (∀ x ∈ a :: l, x ≤ xs.length) →
      ∃ bs, ((a :: l).zip l).mapM (fun e => BlockRule.coarsen xs e.1 e.2 dir) = some bs ∧
        bs.length = l.length
  | _, [], _, _ => ⟨[], rfl, rfl⟩
  | a, b :: l, ch, bd => by
    have lt : a < b := (List.isChain_cons_cons.mp ch).1
    have ch' := (List.isChain_cons_cons.mp ch).2
    obtain ⟨bs, eq, len⟩ := coarsen_mapM_exists xs dir ch' (fun x hx => bd x (List.mem_cons_of_mem a hx))
    obtain ⟨v, hv⟩ := coarsen_exists xs dir lt (bd b (by simp))
    exact ⟨v :: bs, by simp [hv, eq], by simp [len]⟩

/-- 辅助引理：已确认行走从 `i ≤ xs.length` 出发严格递增且不越界。 -/
theorem confirmedWalk_geometry (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) (hi : i ≤ xs.length) :
    (i :: confirmedWalk r k xs past i).IsChain (· < ·) ∧
      ∀ a ∈ i :: confirmedWalk r k xs past i, a ≤ xs.length := by
  rcases confirmedWalk_cases r k xs past i with h | ⟨j, hw, _, h⟩
  · rw [h]; exact ⟨.singleton _, by simpa⟩
  · obtain ⟨_, hm⟩ := winner_mem r k xs hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends r k xs hm
    obtain ⟨ch, bd⟩ := confirmedWalk_geometry r k xs (i :: past) j hjlen
    rw [h]
    exact ⟨.cons_cons hij ch, by simpa using And.intro hi bd⟩
termination_by xs.length - i

/-- 辅助引理：良构阶段上任一从 0 起首、严格递增、不越界的至少两点切点表都能上升一层，
上升后的阶段仍良构，原始切点即该表经 `s.raw` 映射所得，块数等于切点数减一。 -/
theorem ascend_chain (dir : CoarseDirPolicy) {s : Stage P} {n : Nat} (g : Good n s)
    {j : Nat} {js : List Nat} (ch : (0 :: j :: js).IsChain (· < ·))
    (bounds : ∀ a ∈ 0 :: j :: js, a ≤ s.items.length) :
    ∃ bs : List (Seg P),
      ((0 :: j :: js).zip (j :: js)).mapM (fun e => BlockRule.coarsen s.items e.1 e.2 dir) = some bs ∧
      s.ascend dir ((0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0)) =
        some (0 :: j :: js, ⟨bs, (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0)⟩) ∧
      Good n (⟨bs, (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0)⟩ : Stage P) ∧
      bs.length = (j :: js).length := by
  obtain ⟨bs, eq, hb⟩ := coarsen_mapM_exists s.items dir ch bounds
  refine ⟨bs, eq, ?_⟩
  generalize hF : (fun idx : Nat => s.raw[idx]?.getD 0) = f
  have inside (i) (hi : i ∈ 0 :: j :: js) : i < s.raw.length := by
    rw [g.len]; have := bounds i hi; omega
  have fe (i) (hi : i ∈ 0 :: j :: js) : f i = s.raw[i]'(inside i hi) := by
    subst hF; simp [List.getElem?_eq_getElem (inside i hi)]
  have nd : s.raw.Nodup := g.sorted.imp (fun h => Nat.ne_of_lt h)
  have fi (i) (hi : i ∈ 0 :: j :: js) : s.raw.idxOf (f i) = i := by
    rw [fe i hi]; exact nd.idxOf_getElem _ _
  have sub (a) (ha : a ∈ (0 :: j :: js).map f) : a ∈ s.raw := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [fe i hi]; exact List.getElem_mem _
  have f0 : f 0 = 0 := by subst hF; simp [g.starts]
  have sr : ((0 :: j :: js).map f).IsChain (· < ·) := by
    apply (List.isChain_map f).mpr
    exact ch.imp_of_mem_imp fun a b ha hb' lt => by
      rw [fe a ha, fe b hb']; exact g.sorted.rel_get_of_lt lt
  have inv : ((0 :: j :: js).map f).map (fun x => s.raw.idxOf x) = 0 :: j :: js := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (0 :: j :: js)]
    exact List.map_congr_left fi
  refine ⟨?_, ⟨by simp [f0], by simp [hb], List.isChain_iff_pairwise.mp sr,
    fun a ha => g.bounded a (sub a ha)⟩, hb⟩
  have al : ((0 :: j :: js).map f).all (fun x => s.raw.contains x) = true :=
    List.all_eq_true.mpr (by intro x hx; simpa using sub x hx)
  have gn : (((0 :: j :: js).map f).length < 2) = False := by simp
  unfold Stage.ascend
  simp only [gn, decide_false, al, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, inv]
  change ((List.mapM _ ((0 :: j :: js).zip (j :: js))) : Option (List (Seg P))).bind _ = _
  rw [eq]
  rfl

/-- 高层单步（上层段前缀）：两良构阶段 `s`、`s'` 的段列与原始边界分别成前缀，
`s` 上的切点表 `0 :: c` 是 `s'` 上切点表 `0 :: w` 的前缀且二者均严格递增、不越界时，
两边各自上升一层，`s` 一侧上升得到的上层段列与原始边界分别是 `s'` 一侧的前缀。
已确认块只读块内段，粗化结果与延拓无关，即本引理的内容。 -/
theorem ascend_prefix (dir : CoarseDirPolicy) {s s' : Stage P} {n n' : Nat}
    (g : Good n s) (g' : Good n' s') (hi : s.items <+: s'.items) (hr : s.raw <+: s'.raw)
    {j : Nat} {js js' : List Nat} (hc : js <+: js')
    (ch : (0 :: j :: js).IsChain (· < ·)) (bd : ∀ a ∈ 0 :: j :: js, a ≤ s.items.length)
    (ch' : (0 :: j :: js').IsChain (· < ·)) (bd' : ∀ a ∈ 0 :: j :: js', a ≤ s'.items.length) :
    ∃ bs bs' : List (Seg P),
      s.ascend dir ((0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0)) =
        some (0 :: j :: js, ⟨bs, (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0)⟩) ∧
      s'.ascend dir ((0 :: j :: js').map (fun idx => s'.raw[idx]?.getD 0)) =
        some (0 :: j :: js', ⟨bs', (0 :: j :: js').map (fun idx => s'.raw[idx]?.getD 0)⟩) ∧
      Good n (⟨bs, (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0)⟩ : Stage P) ∧
      Good n' (⟨bs', (0 :: j :: js').map (fun idx => s'.raw[idx]?.getD 0)⟩ : Stage P) ∧
      bs <+: bs' ∧
      (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0) <+:
        (0 :: j :: js').map (fun idx => s'.raw[idx]?.getD 0) := by
  obtain ⟨bs, eq, asc, good, _⟩ := ascend_chain dir g ch bd
  obtain ⟨bs', eq', asc', good', _⟩ := ascend_chain dir g' ch' bd'
  have hpc : (0 :: j :: js) <+: (0 :: j :: js') :=
    List.cons_prefix_cons.mpr ⟨rfl, List.cons_prefix_cons.mpr ⟨rfl, hc⟩⟩
  refine ⟨bs, bs', asc, asc', good, good', ?_, ?_⟩
  · refine mapM_prefix (zip_prefix hpc (List.cons_prefix_cons.mpr ⟨rfl, hc⟩)) ?_ eq eq'
    intro e he
    have hb : e.2 ∈ j :: js := (List.of_mem_zip he).2
    exact coarsen_of_prefix hi dir (bd e.2 (List.mem_cons_of_mem 0 hb))
  · refine map_prefix hpc ?_
    intro a ha
    have : a < s.raw.length := by rw [g.len]; have := bd a ha; omega
    simp only [getElem?_of_prefix hr this]

/-- 辅助引理：`walkRow` 从 `i ≤ xs.length` 出发严格递增且不越界。 -/
theorem walkRow_geometry {r : BlockRule.{u}} (hd : DeterministicRule r) (k : Nat)
    (xs : List (Seg P)) (dir : CoarseDirPolicy) {past : List Nat} {i : Nat} (hi : i ≤ xs.length) :
    (i :: walkRow r k xs past i).IsChain (· < ·) ∧
      ∀ a ∈ i :: walkRow r k xs past i, a ≤ xs.length := by
  obtain ⟨ch, bd, _⟩ := walk_geometry r k xs dir (walkRow_walk r k xs hd past i) hi
  exact ⟨ch, bd⟩

/-- 高层逐层稳定（阶段形式）：接口律与规则级确定性下，两良构阶段的段列与原始边界分别成前缀，
且燃料不多于对方时，已确认塔每一行都是对方规范塔与对方已确认塔对应行的前缀。 -/
theorem confirmedCutsGo_stable {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    (hl : InterfaceLaws r) (hd : DeterministicRule r) :
    ∀ (fuel fuel' k : Nat) {n n' : Nat} (s s' : Stage P), Good n s → Good n' s' →
      s.items <+: s'.items → s.raw <+: s'.raw → fuel ≤ fuel' →
      ∀ (m : Nat) (row : List Nat), (confirmedCutsGo r dir k s fuel)[m]? = some row →
        (∃ row', (canonicalCutsGo r dir k s' fuel')[m]? = some row' ∧ row <+: row') ∧
        (∃ row', (confirmedCutsGo r dir k s' fuel')[m]? = some row' ∧ row <+: row')
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [confirmedCutsGo] at h
  | f + 1, fuel', k, n, n', s, s', g, g', hi, hr, hf, m, row, h => by
    obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
    cases hc : confirmedRow r k s.items with
    | nil => simp [confirmedCutsGo, hc] at h
    | cons j js =>
      -- 本侧已确认行的几何
      have geo := confirmedWalk_geometry r k s.items [] 0 (Nat.zero_le _)
      rw [show confirmedWalk r k s.items [] 0 = j :: js from hc] at geo
      have hjle : j ≤ s.items.length := geo.2 j (by simp)
      -- 对方规范行
      have hpw := confirmedRow_prefix_walkRow hl hd k hi
      rw [hc] at hpw
      obtain ⟨tw, hw⟩ := hpw
      have geoW := walkRow_geometry hd k s'.items dir (past := []) (Nat.zero_le _)
      rw [← hw] at geoW
      -- 对方已确认行
      have hpc := confirmedRow_mono hl hd k hi
      rw [hc] at hpc
      obtain ⟨tc, hcc⟩ := hpc
      have geoC := confirmedWalk_geometry r k s'.items [] 0 (Nat.zero_le _)
      change (0 :: confirmedRow r k s'.items).IsChain _ ∧ ∀ a ∈ 0 :: confirmedRow r k s'.items, _
        at geoC
      rw [← hcc] at geoC
      obtain ⟨bs, bsW, asc, ascW, good, goodW, pbW, prW⟩ :=
        ascend_prefix dir g g' hi hr (List.prefix_append js tw) geo.1 geo.2 geoW.1 geoW.2
      obtain ⟨bs2, bsC, asc2, ascC, _, goodC, pbC, prC⟩ :=
        ascend_prefix dir g g' hi hr (List.prefix_append js tc) geo.1 geo.2 geoC.1 geoC.2
      rw [asc] at asc2
      simp only [Option.some.injEq, Prod.mk.injEq, Stage.mk.injEq, true_and, and_true] at asc2
      subst asc2
      have hL : confirmedCutsGo r dir k s (f + 1) =
          (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0) ::
            confirmedCutsGo r dir (k + 1)
              ⟨bs, (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0)⟩ f := by
        simp only [confirmedCutsGo, hc, asc]
      have hW : canonicalCutsGo r dir k s' (f' + 1) =
          (0 :: j :: (js ++ tw)).map (fun idx => s'.raw[idx]?.getD 0) ::
            canonicalCutsGo r dir (k + 1)
              ⟨bsW, (0 :: j :: (js ++ tw)).map (fun idx => s'.raw[idx]?.getD 0)⟩ f' := by
        simp only [canonicalCutsGo, ← hw, List.cons_append, ascW]
      have hC : confirmedCutsGo r dir k s' (f' + 1) =
          (0 :: j :: (js ++ tc)).map (fun idx => s'.raw[idx]?.getD 0) ::
            confirmedCutsGo r dir (k + 1)
              ⟨bsC, (0 :: j :: (js ++ tc)).map (fun idx => s'.raw[idx]?.getD 0)⟩ f' := by
        simp only [confirmedCutsGo, ← hcc, List.cons_append, ascC]
      rw [hL] at h
      rw [hW, hC]
      cases m with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨⟨_, rfl, prW⟩, ⟨_, rfl, prC⟩⟩
      | succ m =>
        simp only [List.getElem?_cons_succ] at h ⊢
        exact ⟨(confirmedCutsGo_stable hl hd f f' (k + 1) _ _ good goodW pbW prW (by omega) m row h).1,
          (confirmedCutsGo_stable hl hd f f' (k + 1) _ _ good goodC pbC prC (by omega) m row h).2⟩

/-- 辅助引理：底层阶段良构。 -/
theorem good_bottom (base : AltSeq P) : Good base.items.length (Stage.bottom base) := by
  constructor <;> simp [Stage.bottom, List.pairwise_lt_range]
  omega

/-- 辅助引理：底层段列成前缀时，底层原始边界也成前缀。 -/
theorem bottom_raw_prefix {base base' : AltSeq P} (hp : base.items <+: base'.items) :
    (Stage.bottom base).raw <+: (Stage.bottom base').raw := by
  have hlen := hp.length_le
  simp only [Stage.bottom]
  have e := @List.range_add (base.items.length + 1) (base'.items.length - base.items.length)
  rw [show base.items.length + 1 + (base'.items.length - base.items.length) =
    base'.items.length + 1 by omega] at e
  rw [e]
  exact List.prefix_append _ _

/-- 高层稳定性（整塔）：接口律与规则级确定性下，底层段列 `base.items` 是 `base'.items` 的前缀时，
`confirmedCuts r dir base` 的每一行都是 `canonicalCuts r dir base'` 对应行的前缀，
也是 `confirmedCuts r dir base'` 对应行的前缀（各层确认只增不减）。 -/
theorem confirmedCuts_stable {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    (hl : InterfaceLaws r) (hd : DeterministicRule r) {base base' : AltSeq P}
    (hp : base.items <+: base'.items) (m : Nat) {row : List Nat}
    (h : (confirmedCuts r dir base)[m]? = some row) :
    (∃ row', (canonicalCuts r dir base')[m]? = some row' ∧ row <+: row') ∧
      (∃ row', (confirmedCuts r dir base')[m]? = some row' ∧ row <+: row') :=
  confirmedCutsGo_stable hl hd _ _ 0 _ _ (good_bottom base) (good_bottom base') hp
    (bottom_raw_prefix hp) hp.length_le m row h

/-- 推论：同一底层上，已确认塔每一行都是规范塔对应行的前缀。 -/
theorem confirmedCuts_prefix_canonicalCuts {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    (hl : InterfaceLaws r) (hd : DeterministicRule r) (base : AltSeq P) (m : Nat) {row : List Nat}
    (h : (confirmedCuts r dir base)[m]? = some row) :
    ∃ row', (canonicalCuts r dir base)[m]? = some row' ∧ row <+: row' :=
  (confirmedCuts_stable hl hd (List.prefix_refl _) m h).1

/-- 辅助引理：底层原始边界在不越界下标上是恒等映射。 -/
theorem bottom_map_raw (base : AltSeq P) {l : List Nat} (hl : ∀ a ∈ l, a ≤ base.items.length) :
    l.map (fun idx => (Stage.bottom base).raw[idx]?.getD 0) = l := by
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro a ha
  have := hl a ha
  simp [Stage.bottom, List.getElem?_range (show a < base.items.length + 1 by omega)]

/-- 辅助引理：已确认行非空时，已确认塔第 0 行就是 `0 :: confirmedRow r 0 base.items`。 -/
theorem confirmedCuts_head {r : BlockRule.{u}} {dir : CoarseDirPolicy} (base : AltSeq P)
    (hne : confirmedRow r 0 base.items ≠ []) :
    (confirmedCuts r dir base)[0]? = some (0 :: confirmedRow r 0 base.items) := by
  obtain ⟨j, js, hc⟩ := List.ne_nil_iff_exists_cons.mp hne
  have geo := confirmedWalk_geometry r 0 base.items [] 0 (Nat.zero_le _)
  rw [show confirmedWalk r 0 base.items [] 0 = j :: js from hc] at geo
  have hj := geo.2 j (by simp)
  obtain ⟨bs, _, asc, _, _⟩ := ascend_chain dir (good_bottom base) geo.1 geo.2
  have hraw := bottom_map_raw base geo.2
  obtain ⟨f, hf⟩ : ∃ f, base.items.length = f + 1 := ⟨base.items.length - 1, by
    have := (List.isChain_cons_cons.mp geo.1).1; omega⟩
  rw [hraw] at asc
  have hbi : (Stage.bottom base).items = base.items := rfl
  simp [confirmedCuts, hf, confirmedCutsGo, hbi, hc, hraw, asc]

/-- 辅助引理：规范行非空时，`canonicalCuts` 第 0 行就是 `0 :: walkRow r 0 base.items [] 0`。 -/
theorem canonicalCuts_head {r : BlockRule.{u}} {dir : CoarseDirPolicy} (hd : DeterministicRule r)
    (base : AltSeq P) (hne : walkRow r 0 base.items [] 0 ≠ []) :
    (canonicalCuts r dir base)[0]? = some (0 :: walkRow r 0 base.items [] 0) := by
  obtain ⟨j, js, hc⟩ := List.ne_nil_iff_exists_cons.mp hne
  have geo := walkRow_geometry hd 0 base.items dir (past := []) (Nat.zero_le _)
  rw [hc] at geo
  obtain ⟨bs, _, asc, _, _⟩ := ascend_chain dir (good_bottom base) geo.1 geo.2
  have hraw := bottom_map_raw base geo.2
  obtain ⟨f, hf⟩ : ∃ f, base.items.length = f + 1 := ⟨base.items.length - 1, by
    have := (List.isChain_cons_cons.mp geo.1).1; have := geo.2 j (by simp); omega⟩
  rw [hraw] at asc
  have hbi : (Stage.bottom base).items = base.items := rfl
  simp [canonicalCuts, hf, canonicalCutsGo, hbi, hc, hraw, asc]

/-- 对 `canonicalCuts` 的推论：底层段列 `base.items` 是 `base'.items` 的前缀且 `base` 上已确认行非空时，
`base` 与 `base'` 的 `canonicalCuts` 第 0 行都存在，且由 `confirmedRow` 给出的那部分
`0 :: confirmedRow r 0 base.items` 同时是二者的前缀。 -/
theorem canonicalCuts_head_confirmed_prefix {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    (hl : InterfaceLaws r) (hd : DeterministicRule r) {base base' : AltSeq P}
    (hp : base.items <+: base'.items) (hne : confirmedRow r 0 base.items ≠ []) :
    (∃ row, (canonicalCuts r dir base)[0]? = some row ∧ 0 :: confirmedRow r 0 base.items <+: row) ∧
      (∃ row', (canonicalCuts r dir base')[0]? = some row' ∧
        0 :: confirmedRow r 0 base.items <+: row') :=
  ⟨(confirmedCuts_stable hl hd (List.prefix_refl _) 0 (confirmedCuts_head base hne)).1,
    (confirmedCuts_stable hl hd hp 0 (confirmedCuts_head base hne)).1⟩

/-- 高层第一步（上层段前缀，底层形式）：底层段列成前缀且 `base` 上已确认行非空时，
`base` 的已确认切点与 `base'` 的规范切点各自上升一层，前者粗化出的上层段列与原始边界
分别是后者的前缀。 -/
theorem confirmed_upper_prefix {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    (hl : InterfaceLaws r) (hd : DeterministicRule r) {base base' : AltSeq P}
    (hp : base.items <+: base'.items) (hne : confirmedRow r 0 base.items ≠ []) :
    ∃ up up' : Stage P,
      (Stage.bottom base).ascend dir (0 :: confirmedRow r 0 base.items) =
        some (0 :: confirmedRow r 0 base.items, up) ∧
      (Stage.bottom base').ascend dir (0 :: walkRow r 0 base'.items [] 0) =
        some (0 :: walkRow r 0 base'.items [] 0, up') ∧
      up.items <+: up'.items ∧ up.raw <+: up'.raw := by
  obtain ⟨j, js, hc⟩ := List.ne_nil_iff_exists_cons.mp hne
  have geo := confirmedWalk_geometry r 0 base.items [] 0 (Nat.zero_le _)
  rw [show confirmedWalk r 0 base.items [] 0 = j :: js from hc] at geo
  have hpw := confirmedRow_prefix_walkRow hl hd 0 hp
  rw [hc] at hpw
  obtain ⟨tw, hw⟩ := hpw
  have geoW := walkRow_geometry hd 0 base'.items dir (past := []) (Nat.zero_le _)
  rw [← hw] at geoW
  obtain ⟨bs, bs', asc, asc', _, _, pb, pr⟩ :=
    ascend_prefix dir (good_bottom base) (good_bottom base') hp (bottom_raw_prefix hp)
      (List.prefix_append js tw) geo.1 geo.2 geoW.1 geoW.2
  rw [bottom_map_raw base geo.2] at asc pr
  rw [bottom_map_raw base' (l := 0 :: j :: (js ++ tw)) geoW.2] at asc' pr
  rw [hc, ← hw]
  exact ⟨_, _, asc, asc', pb, pr⟩

/-! ## 有评分即已确认的规则 -/

/-- 辅助引理：段列 `xs` 与层深 `k` 上凡有评分的块都已确认时，已确认行走等于占优行走。 -/
theorem confirmedWalk_eq_walkRow {r : BlockRule.{u}} (k : Nat) (xs : List (Seg P))
    (hc : ∀ past i j, (r.rank k xs past i j).isSome = true → r.confirmed k xs past i j = true)
    (past : List Nat) (i : Nat) :
    confirmedWalk r k xs past i = walkRow r k xs past i := by
  rcases confirmedWalk_cases r k xs past i with h | ⟨j, hw, _, h⟩
  · rw [h, walkRow]
    split
    · rename_i j hw
      obtain ⟨sc, hm⟩ := winner_mem r k xs hw
      obtain ⟨_, _, hr⟩ := mem_ends r k xs hm
      rw [confirmedWalk] at h
      split at h
      · rename_i j' hw'
        rw [hw] at hw'
        simp only [List.cons.injEq, and_true] at hw'
        subst hw'
        simp [hc past i j (by simp [hr])] at h
      · rename_i hne
        exact False.elim (hne j hw)
    · rfl
  · obtain ⟨_, hm⟩ := winner_mem r k xs hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends r k xs hm
    rw [h, walkRow_cons r k xs hw, confirmedWalk_eq_walkRow k xs hc (i :: past) j]
termination_by xs.length - i

/-- 辅助引理：每层已确认行都等于规范行时，已确认塔逐层等于规范塔。 -/
theorem confirmedCutsGo_eq_canonicalCutsGo {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    (h : ∀ (k : Nat) (xs : List (Seg P)), confirmedRow r k xs = walkRow r k xs [] 0) :
    ∀ (fuel k : Nat) (s : Stage P), confirmedCutsGo r dir k s fuel = canonicalCutsGo r dir k s fuel
  | 0, _, _ => rfl
  | fuel + 1, k, s => by
    simp only [confirmedCutsGo, canonicalCutsGo, h]
    cases walkRow r k s.items [] 0 with
    | nil => rfl
    | cons j js =>
      simp only
      cases s.ascend dir ((0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0)) with
      | none => rfl
      | some p =>
        obtain ⟨_, up⟩ := p
        simp only [confirmedCutsGo_eq_canonicalCutsGo h fuel (k + 1) up]

/-- 规则凡有评分即已确认时，接口律与规则级确定性下规范塔整体前缀稳定：
底层段列成前缀时，`canonicalCuts r dir base` 的每一行都是 `canonicalCuts r dir base'` 对应行的前缀。 -/
theorem canonicalCuts_stable_of_total {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    (hl : InterfaceLaws r) (hd : DeterministicRule r)
    (hc : ∀ (k : Nat) (xs : List (Seg P)) past i j,
      (r.rank k xs past i j).isSome = true → r.confirmed k xs past i j = true)
    {base base' : AltSeq P} (hp : base.items <+: base'.items) (m : Nat) {row : List Nat}
    (h : (canonicalCuts r dir base)[m]? = some row) :
    ∃ row', (canonicalCuts r dir base')[m]? = some row' ∧ row <+: row' := by
  have he : ∀ (k : Nat) (xs : List (Seg P)), confirmedRow r k xs = walkRow r k xs [] 0 :=
    fun k xs => confirmedWalk_eq_walkRow k xs (hc k xs) [] 0
  have hcc : ∀ b : AltSeq P, confirmedCuts r dir b = canonicalCuts r dir b :=
    fun b => confirmedCutsGo_eq_canonicalCutsGo he _ _ _
  rw [← hcc] at h
  exact (confirmedCuts_stable hl hd hp m h).1

end

end ChanLab.Tower
