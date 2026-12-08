module

public import Chan.Defs.Limits.Liveness
public import Chan.Proofs.DivergenceLimitsBoundedTerm
public import Chan.Proofs.CanonicalTowerBase
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Proofs.CutChainBasics
public import Chan.Proofs.LevelTowerBasics

/-! FM-50 复核工位（Claude 家族）独立内核核验：只作佐证，不入库。 -/

@[expose] public section

namespace RevFm50

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits
open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.CutChainBasics Chan.Proofs.LevelTowerBasics
open Chan.Proofs.DivergenceLimitsBoundedTerm

universe u

/-! ## A. 新第 20 条的独立证明（不带 `hnoBot`） -/

theorem prefixOf_trunc {P : Type u} (x : InfPath P) (m k : Nat) (hk : k ≤ m + 1) :
    prefixOf (fun i => if i ≤ m then x i else x m) k = prefixOf x k := by
  unfold prefixOf
  congr 1
  funext i
  have : i.val ≤ m := by omega
  simp [this]

theorem rev20 {P : Type u} [LinearOrder P]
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

/-! ## B. 已实现塔每个切点行块列表非空（独立证明） -/

theorem realize_rows_two_le {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy} :
    ∀ (rows : List (List Nat)) (s : Stage P),
      (realize dir s rows).isSome = true → ∀ row ∈ rows, 2 ≤ row.length
  | [], _, _, row, hrow => by cases hrow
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

theorem levelTower_row_blocks_ne_nil {P : Type u} [LinearOrder P]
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
  | a :: b :: rest => simp

/-- 「`ValidDecomp` 塔的切点行数 `L` 满足 `3 ^ L ≤` 底层段数」（FM-21 第 4 项未决部分）。 -/
theorem three_pow_rows_le {P : Type u} [LinearOrder P]
    {rule : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower rule dir base) (hvalid : ValidDecomp t = true) (hmin : MinThree rule)
    (hne : 0 < t.partition.rows.length) :
    3 ^ t.partition.rows.length ≤ base.items.length := by
  cases hL : t.partition.rows.length with
  | zero => omega
  | succ k =>
    have hk : k < t.partition.rows.length := by omega
    have hrow : t.partition.rows[k]? = some (t.partition.rows[k]'hk) := List.getElem?_eq_getElem hk
    have htf := valid_tower_threefold_and_base_width t hvalid hmin
    exact threeFold_depth_bound t.partition htf.1 htf.2 hrow (levelTower_row_blocks_ne_nil t hrow)

/-! ## C. 新第 26 条（含不带 `hdep` 的加强版）与由它推出的新第 25 条 -/

theorem rev26_noHdep {P : Type u} [LinearOrder P] {Id : Type*}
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
    {n depth : Nat}
    (hpend : ∃ x id, live x ∧ pending id (readStage depth (prefixOf x n)).val) :
    3 ^ depth ≤ n + boundFn depth := by
  obtain ⟨x, id, hlive, hp⟩ := hpend
  obtain ⟨m, hnm, hmle, hres⟩ := hbt x hlive n depth id hp
  -- 关键：存在行 `d - 1`（`d > 0`）时 `3 ^ d ≤ m`
  have key : ∀ d, 0 < d → (∃ row, (towerOf (prefixOf x m)).partition.rows[d - 1]? = some row) →
      3 ^ d ≤ m := by
    intro d hd ⟨row, hrow⟩
    have hlt : d - 1 < (towerOf (prefixOf x m)).partition.rows.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hrow
      cases hrow
    have h3 := three_pow_rows_le (towerOf (prefixOf x m)) (hvalid _) hmin (by omega)
    have hl := hlen (prefixOf x m)
    have hpl : (prefixOf x m).length = m := by simp [prefixOf]
    have hmono : 3 ^ d ≤ 3 ^ (towerOf (prefixOf x m)).partition.rows.length :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hdm : 3 ^ depth ≤ m := by
    rcases Nat.eq_zero_or_pos depth with h0 | hpos
    · subst h0; simp; omega
    · rcases hres with hc | ⟨higher, hgt, hpr⟩
      · exact key depth hpos (hcomp _ depth id hpos hc)
      · have := key higher (by omega) (hprom _ higher id (by omega) hpr)
        exact le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hgt)) this
  omega

theorem rev26 {P : Type u} [LinearOrder P] {Id : Type*}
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
    {n depth : Nat} (_hdep : 0 < depth)
    (hpend : ∃ x id, live x ∧ pending id (readStage depth (prefixOf x n)).val) :
    3 ^ depth ≤ n + boundFn depth :=
  rev26_noHdep rule dir extractBase towerOf readStage live boundFn pending complete promoted
    hmin hlen hvalid hcomp hprom hbt hpend

theorem rev25 {P : Type u} [LinearOrder P] {Id : Type*}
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
  have hpl : 3 ^ depth ≤ 1 + B := rev26_noHdep rule dir extractBase towerOf readStage live (fun _ => B)
    pending complete promoted hmin hlen hvalid hcomp hprom
    (t1_implies_t2 rule readStage live B pending complete promoted hB) ⟨x, id, hl, hp⟩
  have h1 : B + 1 < 3 ^ (B + 1) := Nat.lt_pow_self (by decide)
  have h2 : 3 ^ (B + 1) ≤ 3 ^ depth := Nat.pow_le_pow_right (by decide) hk
  omega

/-- 新第 25 条的推广（任意固定起点 `n₀`）同样由第 26 条推出；`n₀ = 0` 时前提退化（见报告）。 -/
theorem rev25_anyStart {P : Type u} [LinearOrder P] {Id : Type*}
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
    (n₀ : Nat)
    (hpend : ∀ k, ∃ x depth id, live x ∧ k ≤ depth ∧
      pending id (readStage depth (prefixOf x n₀)).val) :
    ∀ B : Nat, ¬ BoundedTerminationSpec rule readStage live B pending complete promoted := by
  intro B hB
  obtain ⟨x, depth, id, hl, hk, hp⟩ := hpend (n₀ + B)
  have hpl : 3 ^ depth ≤ n₀ + B := rev26_noHdep rule dir extractBase towerOf readStage live (fun _ => B)
    pending complete promoted hmin hlen hvalid hcomp hprom
    (t1_implies_t2 rule readStage live B pending complete promoted hB) ⟨x, id, hl, hp⟩
  have h1 : n₀ + B < 3 ^ (n₀ + B) := Nat.lt_pow_self (by decide)
  have h2 : 3 ^ (n₀ + B) ≤ 3 ^ depth := Nat.pow_le_pow_right (by decide) hk
  omega

#print axioms rev20
#print axioms levelTower_row_blocks_ne_nil
#print axioms three_pow_rows_le
#print axioms rev26_noHdep
#print axioms rev26
#print axioms rev25
#print axioms rev25_anyStart

end RevFm50
