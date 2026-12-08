#!/usr/bin/env python3
import subprocess, sys
from pathlib import Path

TARGET = Path("/var/tmp/fm-pre-w4-l1-fm50/formal_math/Chan/Proofs/LivenessBasics.lean")
END_LINE = "\nend Chan.Proofs.LivenessBasics\n"

ITEMS = [
    ("decompExistsSpec_all_rules", """
/-! ## 第 2 项：新式 `DecompExistsSpec` 对一切规则成立 -/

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

/-- 新式存在规格 `DecompExistsSpec` 对任意线序载体、任意块规则、任意粗化方向策略与任意基底抽取器无条件成立，不要求接口律、确定性或三段下界。 -/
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
"""),
    ("weakSafety_of_unbounded_of_immediate_registration", """
/-! ## 第 3 项（补充）：弱安全两读法在即时登记下的反方向等价 -/

private theorem prefixOf_trunc {P : Type u} (x : InfPath P) (m k : Nat) (hk : k ≤ m + 1) :
    prefixOf (fun i => if i ≤ m then x i else x m) k = prefixOf x k := by
  rw [prefixOf_eq_iff]
  intro i hi
  have him : i ≤ m := by omega
  simp [him]

/-- 对任意价格线序（允许有最小元），若读层器保证任一在时刻 `t` 账本中出现且成枢末时刻不晚于 `t` 的中枢在成枢前缀 `z.c.source.last + 1` 上即已入账，则无期限弱安全 `UnboundedWeakSafetySpec` 推出有期限弱安全 `WeakSafetySpec`。 -/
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
"""),
    ("boundedTerminationSpec_mono_bound", """
/-! ## 第 4 项（补充）：有界终结的界单调性、有界按层界刻画、零界不可行与 `MinThree` 塔支撑指数下界及共用界否证 -/

/-- 若 `b₁ ≤ b₂` 且跨层共用界 `b₁` 的 `BoundedTerminationSpec` 成立，则更大共用界 `b₂` 的 `BoundedTerminationSpec` 也成立。 -/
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
"""),
    ("boundedTerminationPerLayer_mono_bound", """
/-- 若按层界函数逐层满足 `f d ≤ g d` 且 `f` 的按层有界终结成立，则 `g` 的按层有界终结也成立。 -/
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
"""),
    ("exists_uniform_iff_exists_bounded_perLayer", """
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
"""),
    ("not_boundedTerminationSpec_zero", """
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
"""),
    ("not_uniform_boundedTermination_of_minThree_tower", """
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

/-- 若规则满足三段下界 `MinThree`，基底抽取段数不超过历史长度，合法塔族为读层器正层深的完成与升级提供对应行支撑，
且对任意深度阈值 `k` 存在活性路径在首项非空前缀 `prefixOf x 1` 上于某层深 `depth ≥ k` 具有待决对象，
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
"""),
    ("three_pow_le_add_perLayer_of_minThree_tower", """
/-- 定量逐层指数下界：若规则满足三段下界 `MinThree`，基底抽取段数不超过历史长度，
合法塔族为读层器正层深的完成与升级提供对应行支撑，且按层界 `boundFn` 满足 `BoundedTerminationPerLayer`，
则对任意起始前缀长度 `n` 与存在待决对象的正层深 `depth`，必有 `3 ^ depth ≤ n + boundFn depth`。 -/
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
"""),
    ("three_pow_rows_le", """
/-- 对满足三段下界 `MinThree` 的规则上的合法塔（`ValidDecomp t = true`），若切点行数至少为 1，
则 3 的切点行数次方不超过底层段数。 -/
theorem three_pow_rows_le {P : Type u} [LinearOrder P]
    {rule : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower rule dir base) (hvalid : ValidDecomp t = true) (hmin : MinThree rule)
    (hne : 0 < t.partition.rows.length) :
    3 ^ t.partition.rows.length ≤ base.items.length := by
  exact three_pow_rows_le_aux t hvalid hmin hne
"""),
]

for name, snippet in ITEMS:
    orig = TARGET.read_text()
    assert orig.endswith(END_LINE), f"Unexpected ending before {name}"
    if f"theorem {name} " in orig:
        print(f"SKIP {name}")
        continue
    updated = orig[:-len(END_LINE)] + "\n" + snippet.lstrip("\n") + END_LINE
    TARGET.write_text(updated)
    r = subprocess.run(["bash", "/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm50/build_one.sh"], capture_output=True, text=True)
    if r.returncode != 0:
        TARGET.write_text(orig)
        print(f"FAIL {name}")
        print(r.stdout)
        print(r.stderr)
        sys.exit(1)
    c = subprocess.run(["bash", "/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm50/commit_one.sh", f"proof(formal_math): #2669 证明 {name}"], capture_output=True, text=True)
    if c.returncode != 0:
        print(f"COMMIT_FAIL {name}")
        print(c.stdout, c.stderr)
        sys.exit(1)
    sha = c.stdout.strip().splitlines()[-1]
    print(f"OK {name} {sha}", flush=True)
