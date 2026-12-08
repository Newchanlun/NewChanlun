module

public import Chan.Defs.Limits.Liveness
public import Chan.Proofs.DivergenceLimitsBoundedTerm
public import Chan.Proofs.CanonicalTowerBase
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Proofs.CutChainBasics
public import Chan.Proofs.LevelTowerBasics

@[expose] public section

namespace CexAuditFm50Extra

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits
open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.CutChainBasics Chan.Proofs.LevelTowerBasics
open Chan.Proofs.DivergenceLimitsBoundedTerm

universe u

private theorem ascend_row_len_ge_two {P : Type u} [LinearOrder P] {s up : Stage P}
    {dir : CoarseDirPolicy} {row lc : List Nat}
    (h : s.ascend dir row = some (lc, up)) : 2 ≤ row.length := by
  unfold Stage.ascend at h
  split at h
  · contradiction
  · rename_i hgood
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt,
      Bool.not_eq_false] at hgood
    exact hgood.1

private theorem realize_row_len_ge_two {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy}
    {s top : Stage P} {rows : List (List Nat)} {lv : List (Stage P × List Nat)}
    (hr : realize dir s rows = some (lv, top)) :
    ∀ row ∈ rows, 2 ≤ row.length := by
  induction rows generalizing s lv top with
  | nil => intro _ hm; cases hm
  | cons r rs ih =>
    cases ha : s.ascend dir r with
    | none => simp [realize, ha] at hr
    | some p =>
      obtain ⟨lc, up⟩ := p
      cases hrest : realize dir up rs with
      | none => simp [realize, ha, hrest] at hr
      | some q =>
        obtain ⟨lv', top'⟩ := q
        simp [realize, ha, hrest] at hr
        intro row hm
        rcases List.mem_cons.mp hm with rfl | htail
        · exact ascend_row_len_ge_two ha
        · exact ih hrest row htail

/-- `LevelTower` 的任意切点行自动满足 `blocksOf row ≠ []`。 -/
theorem levelTower_row_blocksOf_ne_nil {P : Type u} [LinearOrder P]
    {rule : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (t : LevelTower rule dir base) {r : Nat} {row : CutChain base.items.length}
    (hrow : t.partition.rows[r]? = some row) :
    blocksOf row ≠ [] := by
  obtain ⟨⟨lv, top⟩, hreal⟩ := Option.isSome_iff_exists.mp t.realized
  have hmem : row ∈ t.partition.rows := List.mem_of_getElem? hrow
  have hmem_marks : row.marks ∈ t.partition.rows.map CutChain.marks :=
    List.mem_map_of_mem (f := CutChain.marks) hmem
  have hge2 : 2 ≤ row.marks.length := realize_row_len_ge_two hreal row.marks hmem_marks
  intro hnil
  have hlen : (blocksOf row).length = row.marks.length - 1 := blocksOf_length row
  rw [hnil] at hlen
  simp at hlen
  omega

/-- 建议追加定理（定量逐层指数下界）：对任意起始时刻 `n` 与正层深 `depth`，推出 `3 ^ depth ≤ n + boundFn depth`。 -/
theorem three_pow_le_add_perLayer_of_minThree_tower
    {P : Type u} [LinearOrder P] {Id : Type*}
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
  obtain ⟨x, id, hlive, hpn⟩ := hpend
  obtain ⟨m, _, hmle, hres⟩ := hbt x hlive n depth id hpn
  have htf := valid_tower_threefold_and_base_width
    (towerOf (prefixOf x m)) (hvalid (prefixOf x m)) hmin
  have hlen_m : (extractBase (prefixOf x m)).items.length ≤ m := by
    have := hlen (prefixOf x m)
    simpa [prefixOf] using this
  rcases hres with hc | ⟨higher, hgt, hp⟩
  · obtain ⟨row, hrow⟩ := hcomp (prefixOf x m) depth id hdep hc
    have hne := levelTower_row_blocksOf_ne_nil (towerOf (prefixOf x m)) hrow
    have hpow := threeFold_depth_bound (towerOf (prefixOf x m)).partition htf.1 htf.2 hrow hne
    have hidx : depth - 1 + 1 = depth := by omega
    rw [hidx] at hpow
    exact le_trans hpow (le_trans hlen_m hmle)
  · have hhi_pos : 0 < higher := by omega
    obtain ⟨row, hrow⟩ := hprom (prefixOf x m) higher id hhi_pos hp
    have hne := levelTower_row_blocksOf_ne_nil (towerOf (prefixOf x m)) hrow
    have hpow := threeFold_depth_bound (towerOf (prefixOf x m)).partition htf.1 htf.2 hrow hne
    have hidx : higher - 1 + 1 = higher := by omega
    rw [hidx] at hpow
    have hmono : 3 ^ depth ≤ 3 ^ higher := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hgt)
    exact le_trans hmono (le_trans hpow (le_trans hlen_m hmle))

private theorem succ_lt_three_pow_succ (B : Nat) : 1 + B < 3 ^ (B + 1) := by
  induction B with
  | zero => decide
  | succ k ih =>
    have hpow : 3 ^ (k + 2) = 3 ^ (k + 1) * 3 := Nat.pow_succ 3 (k + 1)
    omega

/-- 修订版第 25 条：改用 `prefixOf x 1` 与多路径量词 `∀ k, ∃ x depth id, ...`，使 `hmin`、`hlen`、`hvalid`
均在无限价序上成为严格必要前提（不再被有限集合 `maxRowLen` 架空）。 -/
theorem not_uniform_boundedTermination_of_minThree_tower_n1
    {P : Type u} [LinearOrder P] {Id : Type*}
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
  intro B hU
  obtain ⟨x, depth, id, hlive, hdep_ge, hp1⟩ := hpend (B + 1)
  have hdep_pos : 0 < depth := by omega
  have hbt : BoundedTerminationPerLayer rule readStage live (fun _ => B) pending complete promoted :=
    t1_implies_t2 rule readStage live B pending complete promoted hU
  have hpow : 3 ^ depth ≤ 1 + B :=
    three_pow_le_add_perLayer_of_minThree_tower rule dir extractBase towerOf readStage live
      (fun _ => B) pending complete promoted hmin hlen hvalid hcomp hprom hbt hdep_pos
      ⟨x, id, hlive, hp1⟩
  have hmono : 3 ^ (B + 1) ≤ 3 ^ depth := Nat.pow_le_pow_right (by decide) hdep_ge
  have hlt := succ_lt_three_pow_succ B
  omega

/-! ### 铁证：修订版第 25 条去掉 `hmin` 确有 `BoundedTerminationSpec ... 1` 的内核反例 -/

def oneSegBase : AltSeq Nat := ⟨prices [0, 2], by decide +kernel⟩
def emptyNatAlt : AltSeq Nat := ⟨[], by decide⟩
def oneSegRow : CutChain oneSegBase.items.length :=
  ⟨[0, 1], by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem oneSegStage_ascend (s : Stage Nat) (hs_raw : s.raw = [0, 1])
    (hs_len : s.items.length = 1) :
    ∃ seg, s.ascend .firstSegment [0, 1] = some ([0, 1], ⟨[seg], [0, 1]⟩) := by
  cases hitems : s.items with
  | nil => simp [hitems] at hs_len
  | cons a tl =>
    cases tl with
    | cons _ _ => simp [hitems] at hs_len
    | nil =>
      let seg : Seg Nat := ⟨CoarseDirPolicy.firstSegment.dirOf a, hullInterval a.range [],
        a.source, a.entry, a.exit, (coarsen_ends_inside a []).1, (coarsen_ends_inside a []).2⟩
      have hcoarsen : BlockRule.coarsen [a] 0 1 .firstSegment = some seg := by
        simp [BlockRule.coarsen, List.extract, seg]
      refine ⟨seg, ?_⟩
      unfold Stage.ascend
      simp [hs_raw, hitems, hcoarsen]

private theorem realize_replicate_oneSeg (k : Nat) (s : Stage Nat)
    (hs_raw : s.raw = [0, 1]) (hs_len : s.items.length = 1) :
    ∃ lv top, realize .firstSegment s (List.replicate k [0, 1]) = some (lv, top) ∧
      ∀ entry ∈ lv, entry.1.items.length = 1 ∧ entry.2 = [0, 1] := by
  induction k generalizing s with
  | zero =>
    exact ⟨[], s, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨seg, hasc⟩ := oneSegStage_ascend s hs_raw hs_len
    obtain ⟨lv, top, hrest, hall⟩ := ih ⟨[seg], [0, 1]⟩ rfl rfl
    refine ⟨(s, [0, 1]) :: lv, top, ?_, ?_⟩
    · simp [List.replicate_succ, realize, hasc, hrest]
    · intro entry hm
      rcases List.mem_cons.mp hm with rfl | htl
      · exact ⟨hs_len, rfl⟩
      · exact hall entry htl

def kRowBadTower (k : Nat) : LevelTower badNoLawsRule .firstSegment oneSegBase where
  partition := {
    rows := List.replicate k oneSegRow
    nested := by
      intro p hp j hj
      have h1 : p.1 ∈ List.replicate k oneSegRow := (List.of_mem_zip hp).1
      have h2 : p.2 ∈ (List.replicate k oneSegRow).tail := (List.of_mem_zip hp).2
      have h2' : p.2 ∈ List.replicate k oneSegRow := List.mem_of_mem_tail h2
      have hp1 := List.eq_of_mem_replicate h1
      have hp2 := List.eq_of_mem_replicate h2'
      rw [hp1]; rw [hp2] at hj; exact hj
  }
  anchored := by
    intro row hr
    rw [List.eq_of_mem_replicate hr]
    decide +kernel
  realized := by
    have hmap : (List.replicate k oneSegRow).map CutChain.marks = List.replicate k [0, 1] := by
      rw [List.map_replicate]; rfl
    rw [hmap]
    have hraw : (Stage.bottom oneSegBase).raw = [0, 1] := by decide +kernel
    have hlen : (Stage.bottom oneSegBase).items.length = 1 := by decide +kernel
    obtain ⟨lv, top, hr, _⟩ := realize_replicate_oneSeg k (Stage.bottom oneSegBase) hraw hlen
    rw [hr]; rfl

theorem validDecomp_kRowBadTower (k : Nat) : ValidDecomp (kRowBadTower k) = true := by
  unfold ValidDecomp LevelTower.stages? LevelTower.cuts
  have hmap : (kRowBadTower k).partition.rows.map CutChain.marks = List.replicate k [0, 1] := by
    simp [kRowBadTower, oneSegRow]
  rw [hmap]
  have hraw : (Stage.bottom oneSegBase).raw = [0, 1] := by decide +kernel
  have hlen : (Stage.bottom oneSegBase).items.length = 1 := by decide +kernel
  obtain ⟨lv, top, hr, hall⟩ := realize_replicate_oneSeg k (Stage.bottom oneSegBase) hraw hlen
  rw [hr]
  apply List.all_eq_true.mpr
  rintro ⟨⟨stage, cuts⟩, idx⟩ hmem
  have hlv : (stage, cuts) ∈ lv :=
    List.mem_of_getElem? (by simpa using (List.mk_mem_zipIdx_iff_getElem?.mp hmem))
  obtain ⟨h1, h2⟩ := hall (stage, cuts) hlv
  dsimp only at h1 h2 ⊢
  rw [h2]
  simp [badNoLawsRule, h1]

def extractForRevCex : History Nat → AltSeq Nat
  | [] => emptyNatAlt
  | _ :: _ => oneSegBase

def towerForRevCex : (h : History Nat) → LevelTower badNoLawsRule .firstSegment (extractForRevCex h)
  | [] => emptyTower badNoLawsRule .firstSegment emptyNatAlt
  | c :: _ => kRowBadTower c

def segVal (c : Nat) : Seg Nat :=
  Seg.ofBounds .up ⟨c, c, le_rfl⟩ ⟨0, 1, by decide⟩ c c ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩

def mkStepsBadDecomp (depth : Nat) (xs : List (Seg Nat)) :
    {d : Decomposition Nat // d.rule = badNoLawsRule ∧ d.depth = depth} :=
  ⟨{
    depth := depth
    rule := badNoLawsRule
    steps := xs
    marks := [0]
    closingDir? := fun i => xs[i]?.map Seg.dir
    closingAtBase := fun _ _ => rfl
    ledger := {
      validMarks := ⟨by simp, by simp, fun j hj => by simp at hj; omega⟩
      price := fun i => DirectedEndpoints.fromSeg xs[i.val]
      legal := by simp
      completed := []
      aligned := rfl
      centers := []
      chronological := by simp
      actual := by simp
      respectsCuts := by simp
      accounts := by simp
      origin := 0
      originBounded := Nat.zero_le _
    }
  }, rfl, rfl⟩

def readerForRevCex : StageReader Nat badNoLawsRule := fun depth h =>
  match h with
  | [] => mkStepsBadDecomp depth []
  | [c] => mkStepsBadDecomp depth [segVal c]
  | c :: _ :: _ => if depth ≤ c then mkStepsBadDecomp depth [segVal c, segVal c] else mkStepsBadDecomp depth []

def pendRevCex (_ : Unit) (d : Decomposition Nat) : Prop :=
  ∃ s, d.steps = [s] ∧ d.depth = s.range.lo

def compRevCex (_ : Unit) (d : Decomposition Nat) : Prop :=
  d.steps.length = 2

theorem cex_revised_25_without_minThree :
    ¬ MinThree badNoLawsRule ∧
    (∀ h : History Nat, (extractForRevCex h).items.length ≤ h.length) ∧
    (∀ h : History Nat, ValidDecomp (towerForRevCex h) = true) ∧
    (∀ h depth id, 0 < depth →
      compRevCex id (readerForRevCex depth h).val →
      ∃ row, (towerForRevCex h).partition.rows[depth - 1]? = some row) ∧
    (∀ h depth id, 0 < depth →
      (fun (_ : Unit) (_ : Decomposition Nat) => False) id (readerForRevCex depth h).val →
      ∃ row, (towerForRevCex h).partition.rows[depth - 1]? = some row) ∧
    (∀ k, ∃ (x : InfPath Nat) (depth : Nat) (id : Unit),
      True ∧ k ≤ depth ∧ pendRevCex id (readerForRevCex depth (prefixOf x 1)).val) ∧
    BoundedTerminationSpec badNoLawsRule readerForRevCex (fun _ => True) 1
      pendRevCex compRevCex (fun _ _ => False) := by
  have hnotmin : ¬ MinThree badNoLawsRule := by
    intro h
    have hr : badNoLawsRule.rank 0 oneSegBase.items [] 0 1 = some 0 := by decide +kernel
    have h3 := h 0 oneSegBase.items [] 0 1 0 hr
    omega
  refine ⟨hnotmin, ?_, ?_, ?_, fun _ _ _ _ hf => hf.elim, ?_, ?_⟩
  · intro h
    cases h with
    | nil => simp [extractForRevCex, emptyNatAlt]
    | cons _ _ =>
      have hl : oneSegBase.items.length = 1 := by decide +kernel
      simp [extractForRevCex, hl]
  · intro h
    cases h with
    | nil => exact validDecomp_emptyTower badNoLawsRule .firstSegment emptyNatAlt
    | cons c _ => exact validDecomp_kRowBadTower c
  · intro h depth _ hdep hc
    cases h with
    | nil => simp [compRevCex, readerForRevCex, mkStepsBadDecomp] at hc
    | cons c tl =>
      cases tl with
      | nil => simp [compRevCex, readerForRevCex, mkStepsBadDecomp] at hc
      | cons d tl2 =>
        unfold compRevCex readerForRevCex at hc
        dsimp only at hc
        by_cases hle : depth ≤ c
        · refine ⟨oneSegRow, ?_⟩
          have hlt : depth - 1 < c := by omega
          change (List.replicate c oneSegRow)[depth - 1]? = some oneSegRow
          rw [List.getElem?_eq_getElem (by simp [hlt])]
          simp
        · simp [hle, mkStepsBadDecomp] at hc
  · intro k
    refine ⟨fun _ => k, k, (), trivial, le_rfl, ?_⟩
    have hpre : prefixOf (fun _ : Nat => k) 1 = [k] := rfl
    rw [hpre]
    exact ⟨segVal k, rfl, rfl⟩
  · intro x _ n depth _ hpend
    cases hn : n with
    | zero =>
      have hpre : prefixOf x 0 = [] := rfl
      rw [hn, hpre] at hpend
      rcases hpend with ⟨s, hs, _⟩
      simp [readerForRevCex, mkStepsBadDecomp] at hs
    | succ k =>
      cases k with
      | zero =>
        have hpre1 : prefixOf x 1 = [x 0] := rfl
        rw [hn, hpre1] at hpend
        rcases hpend with ⟨s, hs, hdep⟩
        simp only [readerForRevCex, mkStepsBadDecomp, List.cons.injEq] at hs
        have hseq : segVal (x 0) = s := hs.1
        subst hseq
        have hdeq : depth = x 0 := hdep
        refine ⟨2, by omega, by omega, Or.inl ?_⟩
        have hpre2 : prefixOf x 2 = [x 0, x 1] := rfl
        rw [hpre2]
        simp [compRevCex, readerForRevCex, hdeq, mkStepsBadDecomp]
      | succ j =>
        have hlen2 : (prefixOf x (j + 2)).length = j + 2 := by simp [prefixOf]
        cases hpre : prefixOf x (j + 2) with
        | nil => simp [hpre] at hlen2
        | cons c tl =>
          cases tl with
          | nil => simp [hpre] at hlen2
          | cons d tl2 =>
            rw [hn, hpre] at hpend
            rcases hpend with ⟨s, hs, _⟩
            unfold readerForRevCex at hs
            dsimp only at hs
            split at hs <;> simp [mkStepsBadDecomp] at hs

#print axioms levelTower_row_blocksOf_ne_nil
#print axioms three_pow_le_add_perLayer_of_minThree_tower
#print axioms not_uniform_boundedTermination_of_minThree_tower_n1
#print axioms cex_revised_25_without_minThree

end CexAuditFm50Extra
