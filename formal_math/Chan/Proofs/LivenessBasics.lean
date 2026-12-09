module

public import Chan.Defs.Limits.Liveness
public import Chan.Proofs.DivergenceLimitsBoundedTerm
public import Chan.Proofs.CanonicalTowerBase
public import Chan.Proofs.CutChainBasics
import Chan.Proofs.LevelTowerBasics

/-! # 无限走势、柱集可观测性、最终稳定与有界终结基础定理

本模块收录 `prefixOf`、`PrefixObservable`、`EventuallyStable`、`DecompExistsSpec`、`WeakSafetySpec` 与 `UnboundedWeakSafetySpec`、`BoundedTerminationSpec` 与 `BoundedTerminationPerLayer` 以及 `MinThree` 合法塔指数界的相关定理。 -/

@[expose] public section

namespace Chan.Proofs.LivenessBasics

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits
open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.CutChainBasics
open Chan.Proofs.DivergenceLimitsBoundedTerm

universe u

/-! ## `prefixOf` 与 `PrefixObservable` 基本引理 -/

/-- 无限路径 `x` 的前 `n` 项前缀 `prefixOf x n` 长度等于 `n`。 -/
theorem prefixOf_length {P : Type*} (x : InfPath P) (n : Nat) :
    (prefixOf x n).length = n := by
  simp [prefixOf]

/-- 两条无限路径的前 `n` 项前缀相等，当且仅当它们在所有小于 `n` 的下标处取值相同。 -/
theorem prefixOf_eq_iff {P : Type*} (x y : InfPath P) (n : Nat) :
    prefixOf x n = prefixOf y n ↔ ∀ i, i < n → x i = y i := by
  constructor
  · intro h i hi
    have hget := congrArg (fun l : List P => l[i]?) h
    simpa [prefixOf, hi] using hget
  · intro h
    apply List.ext_getElem
    · simp [prefixOf]
    · intro i hi _
      have hin : i < n := by simpa [prefixOf] using hi
      simpa [prefixOf] using h i hin

/-- 当 `m ≤ n` 时，无限路径 `x` 的前 `m` 项前缀是前 `n` 项前缀的列表前缀。 -/
theorem prefixOf_isPrefix_of_le {P : Type*} (x : InfPath P) {m n : Nat} (h : m ≤ n) :
    IsPrefix (prefixOf x m) (prefixOf x n) := by
  refine ⟨List.ofFn (fun i : Fin (n - m) => x (m + i.val)), ?_⟩
  apply List.ext_getElem
  · simp [prefixOf]
    omega
  · intro i hi _
    rw [List.getElem_append]
    split
    · simp [prefixOf]
    · rename_i hge
      have hlen : (prefixOf x m).length = m := prefixOf_length x m
      simp only [prefixOf, List.getElem_ofFn, List.length_ofFn]
      congr 1
      omega

/-- 若 `m ≤ n` 且两条无限路径的前 `n` 项前缀相等，则它们的前 `m` 项前缀也相等。 -/
theorem prefixOf_eq_of_le {P : Type*} {x y : InfPath P} {m n : Nat}
    (hmn : m ≤ n) (h : prefixOf x n = prefixOf y n) :
    prefixOf x m = prefixOf y m := by
  rw [prefixOf_eq_iff] at h ⊢
  intro i hi
  exact h i (Nat.lt_of_lt_of_le hi hmn)

/-- 恒真路径性质满足柱集可观测 `PrefixObservable`。 -/
theorem prefixObservable_true {P : Type*} :
    PrefixObservable (fun _ : InfPath P => True) := by
  intro _ _
  exact ⟨0, fun _ _ => trivial⟩

/-- 恒假路径性质满足柱集可观测 `PrefixObservable`。 -/
theorem prefixObservable_false {P : Type*} :
    PrefixObservable (fun _ : InfPath P => False) := by
  intro _ hf
  exact False.elim hf

/-- 若两个路径性质都满足 `PrefixObservable`，则它们的合取也满足 `PrefixObservable`。 -/
theorem prefixObservable_and {P : Type*} {Q₁ Q₂ : InfPath P → Prop}
    (h₁ : PrefixObservable Q₁) (h₂ : PrefixObservable Q₂) :
    PrefixObservable (fun x => Q₁ x ∧ Q₂ x) := by
  intro x ⟨hx₁, hx₂⟩
  obtain ⟨n₁, hn₁⟩ := h₁ x hx₁
  obtain ⟨n₂, hn₂⟩ := h₂ x hx₂
  refine ⟨max n₁ n₂, fun y hpre => ⟨?_, ?_⟩⟩
  · exact hn₁ y (prefixOf_eq_of_le (Nat.le_max_left n₁ n₂) hpre)
  · exact hn₂ y (prefixOf_eq_of_le (Nat.le_max_right n₁ n₂) hpre)

/-- 若两个路径性质都满足 `PrefixObservable`，则它们的析取也满足 `PrefixObservable`。 -/
theorem prefixObservable_or {P : Type*} {Q₁ Q₂ : InfPath P → Prop}
    (h₁ : PrefixObservable Q₁) (h₂ : PrefixObservable Q₂) :
    PrefixObservable (fun x => Q₁ x ∨ Q₂ x) := by
  intro x hx
  rcases hx with hx₁ | hx₂
  · obtain ⟨n, hn⟩ := h₁ x hx₁
    exact ⟨n, fun y hpre => Or.inl (hn y hpre)⟩
  · obtain ⟨n, hn⟩ := h₂ x hx₂
    exact ⟨n, fun y hpre => Or.inr (hn y hpre)⟩

/-- 若指标族中的每个路径性质 `Q i` 都满足 `PrefixObservable`，则其存在并 `∃ i, Q i x` 也满足 `PrefixObservable`。 -/
theorem prefixObservable_iExists {P : Type*} {ι : Type*} {Q : ι → InfPath P → Prop}
    (h : ∀ i, PrefixObservable (Q i)) :
    PrefixObservable (fun x => ∃ i, Q i x) := by
  intro x ⟨i, hxi⟩
  obtain ⟨n, hn⟩ := h i x hxi
  exact ⟨n, fun y hpre => ⟨i, hn y hpre⟩⟩

/-- 对任意有限历史谓词 `pred`，性质「存在某有限前缀满足 `pred`」必满足 `PrefixObservable`。 -/
theorem prefixObservable_exists_prefixPred {P : Type*} (pred : History P → Prop) :
    PrefixObservable (fun x => ∃ n, pred (prefixOf x n)) := by
  intro x ⟨n, hn⟩
  refine ⟨n, fun y hpre => ⟨n, ?_⟩⟩
  rw [hpre]
  exact hn

/-- 路径性质 `Q` 满足 `PrefixObservable`，当且仅当存在有限历史谓词 `pred` 使得对一切路径 `x`，`Q x` 等价于存在有限前缀满足 `pred`。 -/
theorem prefixObservable_iff_exists_prefixPred {P : Type*} (Q : InfPath P → Prop) :
    PrefixObservable Q ↔ ∃ pred : History P → Prop, ∀ x, Q x ↔ ∃ n, pred (prefixOf x n) := by
  constructor
  · intro hQ
    refine ⟨fun h => ∀ y, prefixOf y h.length = h → Q y, fun x => ⟨?_, ?_⟩⟩
    · intro hx
      obtain ⟨n, hn⟩ := hQ x hx
      refine ⟨n, fun y hpre => hn y ?_⟩
      simpa [prefixOf_length] using hpre
    · rintro ⟨n, hn⟩
      exact hn x (by simp [prefixOf_length])
  · rintro ⟨pred, hiff⟩
    intro x hx
    obtain ⟨n, hn⟩ := (hiff x).mp hx
    refine ⟨n, fun y hpre => (hiff y).mpr ⟨n, ?_⟩⟩
    rw [hpre]
    exact hn

/-- 对任意读数器 `readout` 与目标值 `v`，性质「存在有限前缀使 `readout` 已确认且取值等于 `v`」满足 `PrefixObservable`。 -/
theorem prefixObservable_confirmed_value {P V : Type*} (readout : History P → V) (v : V) :
    PrefixObservable (fun x => ∃ n, Confirmed readout (prefixOf x n) ∧ readout (prefixOf x n) = v) := by
  exact prefixObservable_exists_prefixPred (fun h => Confirmed readout h ∧ readout h = v)

/-! ## `EventuallyStable` 基本引理与 `History` 桥接 -/

/-- `readout` 沿无限路径 `x` 最终稳定，当且仅当存在起始长度 `n` 使所有不短于 `n` 的前缀都给出与 `prefixOf x n` 相同的读数。 -/
theorem eventuallyStable_iff_exists_tail {P V : Type*} (readout : History P → V) (x : InfPath P) :
    EventuallyStable readout x ↔
      ∃ n, ∀ m, n ≤ m → readout (prefixOf x m) = readout (prefixOf x n) := by
  unfold EventuallyStable
  rw [Filter.HasBasis.eventuallyConst_iff' Filter.atTop_basis (fun _ _ => le_rfl)]
  simp

/-- `Chan.Defs.Limits.EventuallyStable` 与 `Chan.Defs.Path.LimitStable` 对任意读数器与无限路径逐点等价。 -/
theorem eventuallyStable_iff_limitStable {P V : Type*} (readout : History P → V) (x : InfPath P) :
    EventuallyStable readout x ↔ LimitStable readout x := by
  rw [eventuallyStable_iff_exists_tail]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨readout (prefixOf x n), n, hn⟩
  · rintro ⟨v, n, hn⟩
    refine ⟨n, fun m hnm => ?_⟩
    exact (hn m hnm).trans (hn n le_rfl).symm

/-- 若读数器 `readout` 在无限路径 `x` 的某有限前缀 `prefixOf x n` 上已确认，则 `readout` 沿 `x` 最终稳定。 -/
theorem eventuallyStable_of_confirmed_prefix {P V : Type*} {readout : History P → V}
    {x : InfPath P} {n : Nat} (hc : Confirmed readout (prefixOf x n)) :
    EventuallyStable readout x := by
  rw [eventuallyStable_iff_exists_tail]
  refine ⟨n, fun m hnm => ?_⟩
  rcases prefixOf_isPrefix_of_le x hnm with ⟨tail, htail⟩
  rw [← htail]
  exact hc tail

private theorem prefixOf_take {P : Type*} (x : InfPath P) {m n : Nat} (h : m ≤ n) :
    (prefixOf x n).take m = prefixOf x m := by
  rcases prefixOf_isPrefix_of_le x h with ⟨tail, htail⟩
  rw [← htail, List.take_left' (prefixOf_length x m)]

/-- 若按位置读数器 `f` 满足延迟 `k` 的延迟因果性 `DelayedCausal f k`，则对任意路径 `x` 与位置 `i`，读数 `fun h => f h i` 沿 `x` 最终稳定。 -/
theorem eventuallyStable_of_delayedCausal {P V : Type*} {f : History P → Nat → V} {k : Nat}
    (hd : DelayedCausal f k) (x : InfPath P) (i : Nat) :
    EventuallyStable (fun h => f h i) x := by
  rw [eventuallyStable_iff_exists_tail]
  refine ⟨i + k + 1, fun m hm => ?_⟩
  have hlt : i + k < (prefixOf x m).length := by
    rw [prefixOf_length]
    omega
  have h1 := hd (prefixOf x m) i hlt
  rw [prefixOf_take x hm] at h1
  exact h1.symm

/-- 若 `readout` 沿无限路径 `x` 最终稳定，则对任意后复合函数 `g`，复合读数 `fun h => g (readout h)` 也沿 `x` 最终稳定。 -/
theorem eventuallyStable_comp {P V W : Type*} {readout : History P → V} (g : V → W)
    {x : InfPath P} (hs : EventuallyStable readout x) :
    EventuallyStable (fun h => g (readout h)) x := by
  rw [eventuallyStable_iff_exists_tail] at hs ⊢
  obtain ⟨n, hn⟩ := hs
  exact ⟨n, fun m hnm => congrArg g (hn m hnm)⟩

/-- 常值读数器沿任意无限路径 `x` 均最终稳定。 -/
theorem eventuallyStable_const {P V : Type*} (v : V) (x : InfPath P) :
    EventuallyStable (fun _ : History P => v) x := by
  rw [eventuallyStable_iff_exists_tail]
  exact ⟨0, fun _ _ => rfl⟩

/-! ## `DecompExistsSpec` 由空塔或单块塔无条件满足 -/

private theorem idxOf_range_eq {n k : Nat} (hk : k < n) : (List.range n).idxOf k = k := by
  have hget : (List.range n)[k]'(by simp [hk]) = k := List.getElem_range (by simp [hk])
  have hnodup : (List.range n).Nodup := List.nodup_range
  simpa [hget] using List.Nodup.idxOf_getElem hnodup k (by simp [hk])

private theorem coarsen_exists {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {i j : Nat} {dir : CoarseDirPolicy}
    (hij : i < j) (hj : j ≤ xs.length) :
    ∃ s : Seg P, BlockRule.coarsen xs i j dir = some s := by
  unfold BlockRule.coarsen
  simp only [hij, hj, and_self, ↓reduceIte]
  cases he : xs.extract i j with
  | nil =>
    have hlen : (xs.extract i j).length = 0 := by rw [he]; rfl
    simp [List.extract] at hlen
    omega
  | cons a tail =>
    exact ⟨_, rfl⟩

/-- `DecompExistsSpec` 对任意线序载体、任意块规则、任意粗化方向策略与任意基底抽取器均成立，不要求接口律、确定性或三段下界；
这是因为该规格本身较宽，零点无合法块尾时取空塔、存在合法块尾时取单行单块塔即可满足，并非有内容的完整分解存在性。 -/
theorem decompExistsSpec_all_rules {P : Type u} [LinearOrder P]
    (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P) :
    DecompExistsSpec rule dir extractBase := by
  intro h
  let b := extractBase h
  cases hends : rule.ends 0 b.items [] 0 with
  | nil =>
    refine ⟨emptyTower rule dir b, validDecomp_emptyTower rule dir b, ?_⟩
    intro hne
    exact False.elim (hne rfl)
  | cons p rest =>
    obtain ⟨j, sc⟩ := p
    have hmem : (j, sc) ∈ rule.ends 0 b.items [] 0 := by
      rw [hends]
      exact List.mem_cons_self
    have ⟨hj_pos, hj_le, hrank⟩ := mem_ends rule 0 b.items hmem
    let row : CutChain b.items.length :=
      { marks := [0, j]
        nonempty := by simp
        increasing := by simp [hj_pos]
        bounded := by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact Nat.zero_le _
          · exact hj_le }
    have hidx0 : (List.range (b.items.length + 1)).idxOf 0 = 0 :=
      idxOf_range_eq (Nat.zero_lt_succ _)
    have hidxj : (List.range (b.items.length + 1)).idxOf j = j :=
      idxOf_range_eq (Nat.lt_succ_of_le hj_le)
    obtain ⟨seg, hcoarsen⟩ := coarsen_exists (dir := dir) hj_pos hj_le
    have hasc : (Stage.bottom b).ascend dir [0, j] = some ([0, j], ⟨[seg], [0, j]⟩) := by
      unfold Stage.ascend
      simp [Stage.bottom, Nat.lt_succ_of_le hj_le, hidx0, hidxj, hcoarsen]
    let t : LevelTower rule dir b :=
      { partition := ⟨[row], by simp⟩
        anchored := by
          intro r hr
          rw [List.mem_singleton.mp hr]
          rfl
        realized := by
          simp [row, realize, hasc] }
    refine ⟨t, ?_, ?_⟩
    · unfold ValidDecomp LevelTower.stages? LevelTower.cuts
      have hreal : realize dir (Stage.bottom b) [[0, j]] =
          some ([(Stage.bottom b, [0, j])], ⟨[seg], [0, j]⟩) := by
        simp [realize, hasc]
      change (match realize dir (Stage.bottom b) [[0, j]] with
        | none => false
        | some (levels, _) => levels.zipIdx.all fun entry =>
            let (stage, cuts) := entry.1
            (cuts.zip cuts.tail).zipIdx.all fun p =>
              (rule.rank entry.2 stage.items (cuts.take p.2).reverse p.1.1 p.1.2).isSome) = true
      rw [hreal]
      simp [Stage.bottom, hrank]
    · intro _
      refine ⟨j, [], rfl, ?_⟩
      change (rule.rank 0 b.items [] 0 j).isSome = true
      simp [hrank]

/-! ## 弱安全两读法在即时登记下的反方向蕴含 -/

private theorem prefixOf_trunc {P : Type u} (x : InfPath P) (m k : Nat) (hk : k ≤ m + 1) :
    prefixOf (fun i => if i ≤ m then x i else x m) k = prefixOf x k := by
  rw [prefixOf_eq_iff]
  intro i hi
  have him : i ≤ m := by omega
  simp [him]

/-- 对任意线序价格 `P`（允许有最小元）、块规则 `rule`、读层器 `readStage` 与买点谓词 `buyNow`，若满足即时登记前提（对任意无限路径 `x`、层深 `depth`、
时刻 `t` 与中枢 `z`，只要 `z` 出现在 `readStage depth (prefixOf x (t + 1))` 的账本中枢列表且 `z.c.source.last ≤ t`，
则 `z` 已出现在 `readStage depth (prefixOf x (z.c.source.last + 1))` 的账本中枢列表），
则无期限弱安全 `UnboundedWeakSafetySpec` 推出有期限弱安全 `WeakSafetySpec`。 -/
theorem weakSafety_of_unbounded_of_immediate_registration {P : Type u} [LinearOrder P]
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (buyNow : Decomposition P → Prop)
    (hreg : ∀ (x : InfPath P) (depth t : Nat) (z : Center P),
      z ∈ (readStage depth (prefixOf x (t + 1))).val.ledger.centers →
      z.c.source.last ≤ t →
      z ∈ (readStage depth (prefixOf x (z.c.source.last + 1))).val.ledger.centers) :
    UnboundedWeakSafetySpec rule readStage buyNow →
    WeakSafetySpec rule readStage buyNow := by
  intro hU x depth buy t _ hbuy z hz m hm hbm hmt
  by_cases hle : x buy ≤ x m
  · exact ⟨m, hbm, le_rfl, hle⟩
  · have hlt : x m < x buy := lt_of_not_ge hle
    let y : InfPath P := fun i => if i ≤ m then x i else x m
    have hz' : z ∈ (readStage depth (prefixOf y (m + 1))).val.ledger.centers := by
      rw [prefixOf_trunc x m (m + 1) le_rfl, hm]
      exact hreg x depth t z hz (hm ▸ hmt)
    have hbuy' : buyNow (readStage depth (prefixOf y (buy + 1))).val := by
      rw [prefixOf_trunc x m (buy + 1) (by omega)]
      exact hbuy
    obtain ⟨e, he, hye⟩ := hU y depth buy m hbm hbuy' ⟨z, hz', hm ▸ hbm, hm ▸ le_rfl⟩
    have hyb : y buy = x buy := by simp [y, show buy ≤ m by omega]
    by_cases hem : e ≤ m
    · refine ⟨e, he, hem, ?_⟩
      have hye' : y e = x e := by simp [y, hem]
      rw [← hyb, ← hye']
      exact hye
    · exfalso
      have hye' : y e = x m := by simp [y, hem]
      rw [hyb, hye'] at hye
      exact absurd hye (not_le.mpr hlt)

/-! ## 有界终结（`BoundedTerminationSpec` 与 `BoundedTerminationPerLayer`）的界单调性、有界按层界刻画、带待决实例的零界否证与 `MinThree` 塔指数下界 -/

/-- 若 `b₁ ≤ b₂` 且跨层共用界 `b₁` 的 `BoundedTerminationSpec` 成立，则共用界 `b₂` 的 `BoundedTerminationSpec` 也成立。 -/
theorem boundedTerminationSpec_mono_bound {P : Type u} [LinearOrder P] {Id : Type*}
    {rule : BlockRule.{u}} {readStage : StageReader P rule}
    {live : InfPath P → Prop} {b₁ b₂ : Nat}
    {pending complete promoted : Id → Decomposition P → Prop}
    (hle : b₁ ≤ b₂)
    (h : BoundedTerminationSpec rule readStage live b₁ pending complete promoted) :
    BoundedTerminationSpec rule readStage live b₂ pending complete promoted := by
  intro x hl n depth id hp
  obtain ⟨m, hnm, hmle, hres⟩ := h x hl n depth id hp
  exact ⟨m, hnm, Nat.le_trans hmle (Nat.add_le_add_left hle n), hres⟩

/-- 若按层界函数逐层满足 `f d ≤ g d` 且按层界 `f` 的 `BoundedTerminationPerLayer` 成立，
则按层界 `g` 的 `BoundedTerminationPerLayer` 也成立。 -/
theorem boundedTerminationPerLayer_mono_bound {P : Type u} [LinearOrder P] {Id : Type*}
    {rule : BlockRule.{u}} {readStage : StageReader P rule}
    {live : InfPath P → Prop} {f g : Nat → Nat}
    {pending complete promoted : Id → Decomposition P → Prop}
    (hle : ∀ d, f d ≤ g d)
    (h : BoundedTerminationPerLayer rule readStage live f pending complete promoted) :
    BoundedTerminationPerLayer rule readStage live g pending complete promoted := by
  intro x hl n depth id hp
  obtain ⟨m, hnm, hmle, hres⟩ := h x hl n depth id hp
  exact ⟨m, hnm, Nat.le_trans hmle (Nat.add_le_add_left (hle depth) n), hres⟩

/-- 存在跨层共用常数界使 `BoundedTerminationSpec` 成立，当且仅当存在有统一上界的按层界函数 `boundFn` 使 `BoundedTerminationPerLayer` 成立。 -/
theorem exists_uniform_iff_exists_bounded_perLayer {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (live : InfPath P → Prop)
    (pending complete promoted : Id → Decomposition P → Prop) :
    (∃ bound : Nat, BoundedTerminationSpec rule readStage live bound pending complete promoted) ↔
    (∃ boundFn : Nat → Nat, (∃ B : Nat, ∀ d, boundFn d ≤ B) ∧
      BoundedTerminationPerLayer rule readStage live boundFn pending complete promoted) := by
  constructor
  · rintro ⟨bound, hb⟩
    exact ⟨fun _ => bound, ⟨bound, fun _ => le_rfl⟩,
      t1_implies_t2 rule readStage live bound pending complete promoted hb⟩
  · rintro ⟨boundFn, ⟨B, hle⟩, hbt⟩
    exact ⟨B, boundedTerminationPerLayer_mono_bound hle hbt⟩

/-- 只要存在满足活性前提的路径以及某时刻、某层深、某对象的待决实例，步数界取 `0` 的 `BoundedTerminationSpec` 必然不成立。 -/
theorem not_boundedTerminationSpec_zero {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (live : InfPath P → Prop)
    (pending complete promoted : Id → Decomposition P → Prop)
    (hinh : ∃ x n depth id, live x ∧ pending id (readStage depth (prefixOf x n)).val) :
    ¬ BoundedTerminationSpec rule readStage live 0 pending complete promoted := by
  intro hbt
  obtain ⟨x, n, depth, id, hl, hp⟩ := hinh
  obtain ⟨m, hnm, hmle, _⟩ := hbt x hl n depth id hp
  omega

private theorem realize_rows_two_le {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy} :
    ∀ (rows : List (List Nat)) (s : Stage P),
      (realize dir s rows).isSome = true → ∀ row ∈ rows, 2 ≤ row.length
  | [], _, _, _, hrow => by cases hrow
  | r :: rs, s, hs, row, hrow => by
    cases ha : s.ascend dir r with
    | none => simp [realize, ha] at hs
    | some p =>
      obtain ⟨lc, up⟩ := p
      have h2 : 2 ≤ r.length := by
        by_contra hlt
        have hlt' : r.length < 2 := by omega
        simp [Stage.ascend, hlt'] at ha
      have hrest : (realize dir up rs).isSome = true := by
        cases hr : realize dir up rs with
        | none => simp [realize, ha, hr] at hs
        | some _ => rfl
      rcases List.mem_cons.mp hrow with rfl | htl
      · exact h2
      · exact realize_rows_two_le rs up hrest row htl

private theorem levelTower_row_blocks_ne_nil {P : Type u} [LinearOrder P]
    {rule : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower rule dir base) {r : Nat} {row : CutChain base.items.length}
    (hrow : t.partition.rows[r]? = some row) : blocksOf row ≠ [] := by
  have hmem : row.marks ∈ t.partition.rows.map CutChain.marks :=
    List.mem_map_of_mem (List.mem_of_getElem? hrow)
  have h2 := realize_rows_two_le _ _ t.realized row.marks hmem
  unfold blocksOf
  match hm : row.marks with
  | [] => rw [hm] at h2; simp at h2
  | [_] => rw [hm] at h2; simp at h2
  | _ :: _ :: _ => simp

private theorem three_pow_rows_le_aux {P : Type u} [LinearOrder P]
    {rule : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower rule dir base) (hvalid : ValidDecomp t = true) (hmin : MinThree rule)
    (hne : 0 < t.partition.rows.length) :
    3 ^ t.partition.rows.length ≤ base.items.length := by
  cases hL : t.partition.rows.length with
  | zero => omega
  | succ k =>
    have hk : k < t.partition.rows.length := by omega
    have hrow : t.partition.rows[k]? = some (t.partition.rows[k]'hk) := List.getElem?_eq_getElem hk
    have htf := Chan.Proofs.LevelTowerBasics.valid_tower_threefold_and_base_width t hvalid hmin
    exact threeFold_depth_bound t.partition htf.1 htf.2 hrow (levelTower_row_blocks_ne_nil t hrow)

private theorem three_pow_le_add_perLayer_aux {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (towerOf : (h : History P) → LevelTower rule dir (extractBase h))
    (readStage : StageReader P rule)
    (live : InfPath P → Prop)
    (boundFn : Nat → Nat)
    (pending complete promoted : Id → Decomposition P → Prop)
    (hmin : MinThree rule)
    (hlen : ∀ h, (extractBase h).items.length ≤ h.length)
    (hvalid : ∀ h, ValidDecomp (towerOf h) = true)
    (hcomp : ∀ h depth id, 0 < depth →
      complete id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row)
    (hprom : ∀ h depth id, 0 < depth →
      promoted id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row)
    (hbt : BoundedTerminationPerLayer rule readStage live boundFn pending complete promoted)
    {n depth : Nat} (hdep : 0 < depth)
    (hpend : ∃ x id, live x ∧ pending id (readStage depth (prefixOf x n)).val) :
    3 ^ depth ≤ n + boundFn depth := by
  obtain ⟨x, id, hlive, hp⟩ := hpend
  obtain ⟨m, _, hmle, hres⟩ := hbt x hlive n depth id hp
  have key : ∀ d, 0 < d → (∃ row, (towerOf (prefixOf x m)).partition.rows[d - 1]? = some row) →
      3 ^ d ≤ m := by
    intro d hd ⟨row, hrow⟩
    have hlt : d - 1 < (towerOf (prefixOf x m)).partition.rows.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hrow
      cases hrow
    have h3 := three_pow_rows_le_aux (towerOf (prefixOf x m)) (hvalid _) hmin (by omega)
    have hl := hlen (prefixOf x m)
    have hpl : (prefixOf x m).length = m := prefixOf_length x m
    have hmono : 3 ^ d ≤ 3 ^ (towerOf (prefixOf x m)).partition.rows.length :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hdm : 3 ^ depth ≤ m := by
    rcases hres with hc | ⟨higher, hgt, hpr⟩
    · exact key depth hdep (hcomp _ depth id hdep hc)
    · have hhi : 0 < higher := by omega
      have := key higher hhi (hprom _ higher id hhi hpr)
      exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hgt)) this
  omega

private theorem succ_lt_three_pow_succ (B : Nat) : 1 + B < 3 ^ (B + 1) := by
  induction B with
  | zero => decide
  | succ k ih =>
    have hpow : 3 ^ (k + 2) = 3 ^ (k + 1) * 3 := Nat.pow_succ 3 (k + 1)
    omega

/-- 若规则满足三段下界 `MinThree`，对任意有限历史 `h` 基底抽取段数不超过 `h.length` 且 `ValidDecomp (towerOf h) = true`，
塔族对任意正层深 `depth`（`0 < depth`）的完成与升级均提供第 `depth - 1` 行支撑（`rows[depth - 1]? = some row`），
且对任意深度阈值 `k` 存在满足 `live x` 的路径 `x` 与 `k ≤ depth`、对象 `id` 在 `prefixOf x 1` 上处于待决状态，
则任意跨层共用常数界 `B` 的 `BoundedTerminationSpec` 均不成立。 -/
theorem not_uniform_boundedTermination_of_minThree_tower {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (towerOf : (h : History P) → LevelTower rule dir (extractBase h))
    (readStage : StageReader P rule)
    (live : InfPath P → Prop)
    (pending complete promoted : Id → Decomposition P → Prop)
    (hmin : MinThree rule)
    (hlen : ∀ h, (extractBase h).items.length ≤ h.length)
    (hvalid : ∀ h, ValidDecomp (towerOf h) = true)
    (hcomp : ∀ h depth id, 0 < depth →
      complete id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row)
    (hprom : ∀ h depth id, 0 < depth →
      promoted id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row)
    (hpend : ∀ k, ∃ x depth id, live x ∧ k ≤ depth ∧
      pending id (readStage depth (prefixOf x 1)).val) :
    ∀ B : Nat, ¬ BoundedTerminationSpec rule readStage live B pending complete promoted := by
  intro B hB
  obtain ⟨x, depth, id, hl, hk, hp⟩ := hpend (B + 1)
  have hdep : 0 < depth := by omega
  have hpl : 3 ^ depth ≤ 1 + B :=
    three_pow_le_add_perLayer_aux rule dir extractBase towerOf readStage live (fun _ => B)
      pending complete promoted hmin hlen hvalid hcomp hprom
      (t1_implies_t2 rule readStage live B pending complete promoted hB) hdep ⟨x, id, hl, hp⟩
  have h1 : 1 + B < 3 ^ (B + 1) := succ_lt_three_pow_succ B
  have h2 : 3 ^ (B + 1) ≤ 3 ^ depth := Nat.pow_le_pow_right (by decide) hk
  omega

/-- 若规则满足三段下界 `MinThree`，对任意有限历史 `h` 基底抽取段数不超过 `h.length` 且 `ValidDecomp (towerOf h) = true`，
塔族对任意正层深 `depth`（`0 < depth`）的完成与升级均提供第 `depth - 1` 行支撑（`rows[depth - 1]? = some row`），
且按层界 `boundFn` 满足 `BoundedTerminationPerLayer`，则对任意起始前缀长度 `n` 与正层深 `depth`（`0 < depth`），
只要存在满足 `live x` 的路径 `x` 与对象 `id` 在 `prefixOf x n` 上于层深 `depth` 处于待决状态，
必有 `3 ^ depth ≤ n + boundFn depth`。 -/
theorem three_pow_le_add_perLayer_of_minThree_tower {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (towerOf : (h : History P) → LevelTower rule dir (extractBase h))
    (readStage : StageReader P rule)
    (live : InfPath P → Prop)
    (boundFn : Nat → Nat)
    (pending complete promoted : Id → Decomposition P → Prop)
    (hmin : MinThree rule)
    (hlen : ∀ h, (extractBase h).items.length ≤ h.length)
    (hvalid : ∀ h, ValidDecomp (towerOf h) = true)
    (hcomp : ∀ h depth id, 0 < depth →
      complete id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row)
    (hprom : ∀ h depth id, 0 < depth →
      promoted id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row)
    (hbt : BoundedTerminationPerLayer rule readStage live boundFn pending complete promoted)
    {n depth : Nat} (hdep : 0 < depth)
    (hpend : ∃ x id, live x ∧ pending id (readStage depth (prefixOf x n)).val) :
    3 ^ depth ≤ n + boundFn depth := by
  exact three_pow_le_add_perLayer_aux rule dir extractBase towerOf readStage live boundFn
    pending complete promoted hmin hlen hvalid hcomp hprom hbt hdep hpend

/-- 对满足三段下界 `MinThree` 的规则上的合法塔（`ValidDecomp t = true`），若切点行数至少为 1，
则 3 的切点行数次方不超过底层段数。 -/
theorem three_pow_rows_le {P : Type u} [LinearOrder P]
    {rule : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower rule dir base) (hvalid : ValidDecomp t = true) (hmin : MinThree rule)
    (hne : 0 < t.partition.rows.length) :
    3 ^ t.partition.rows.length ≤ base.items.length := by
  exact three_pow_rows_le_aux t hvalid hmin hne

end Chan.Proofs.LivenessBasics
