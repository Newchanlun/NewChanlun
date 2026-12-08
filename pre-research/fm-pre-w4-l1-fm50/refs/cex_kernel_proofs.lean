module

public import Chan.Defs.Limits.Liveness
public import Chan.Proofs.DivergenceLimitsBoundedTerm
public import Chan.Proofs.CanonicalTowerBase
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Proofs.CutChainBasics
public import Chan.Proofs.LevelTowerBasics

@[expose] public section

namespace CexAuditFm50

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits
open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Signal
open Chan.Proofs.CanonicalTower Chan.Proofs.CutChainBasics Chan.Proofs.LevelTowerBasics
open Chan.Proofs.DivergenceLimitsBoundedTerm

universe u

private theorem prefixOf_freeze_eq {P : Type u} (x : InfPath P) (m k : Nat) (hk : k ≤ m + 1) :
    prefixOf (fun i => if i ≤ m then x i else x m) k = prefixOf x k := by
  apply List.ext_getElem
  · simp [prefixOf]
  · intro i hi _
    have hik : i < k := by simpa [prefixOf] using hi
    have him : i ≤ m := by omega
    simp [prefixOf, him]

/-- 铁证 1：第 20 条删去 `hnoBot` 后对任意 `[LinearOrder P]`（含 `Nat`、`Fin 1`、`Fin 2`）均无条件成立，
且完全不需要 `Classical.choice`。 -/
theorem weakSafety_of_unbounded_of_immediate_registration_noBot {P : Type u} [LinearOrder P]
    (rule : BlockRule.{u}) (readStage : StageReader P rule)
    (buyNow : Decomposition P → Prop)
    (hreg : ∀ (x : InfPath P) (depth t : Nat) (z : Center P),
      z ∈ (readStage depth (prefixOf x (t + 1))).val.ledger.centers →
      z.c.source.last ≤ t →
      z ∈ (readStage depth (prefixOf x (z.c.source.last + 1))).val.ledger.centers) :
    UnboundedWeakSafetySpec rule readStage buyNow →
    WeakSafetySpec rule readStage buyNow := by
  intro hunb x depth buy t _ hbuy z hz m hm hbm hmt
  subst hm
  rcases le_or_gt (x buy) (x z.c.source.last) with hle | hgt
  · exact ⟨z.c.source.last, hbm, le_rfl, hle⟩
  · have hz_imm : z ∈ (readStage depth (prefixOf x (z.c.source.last + 1))).val.ledger.centers :=
      hreg x depth t z hz hmt
    let y : InfPath P := fun i => if i ≤ z.c.source.last then x i else x z.c.source.last
    have hpre_buy : prefixOf y (buy + 1) = prefixOf x (buy + 1) :=
      prefixOf_freeze_eq x z.c.source.last (buy + 1) (by omega)
    have hpre_m : prefixOf y (z.c.source.last + 1) = prefixOf x (z.c.source.last + 1) :=
      prefixOf_freeze_eq x z.c.source.last (z.c.source.last + 1) le_rfl
    have hbuy_y : buyNow (readStage depth (prefixOf y (buy + 1))).val := by
      rw [hpre_buy]; exact hbuy
    have hz_y : z ∈ (readStage depth (prefixOf y (z.c.source.last + 1))).val.ledger.centers := by
      rw [hpre_m]; exact hz_imm
    obtain ⟨exitTime, hexit_gt, hexit_le⟩ :=
      hunb y depth buy z.c.source.last hbm hbuy_y ⟨z, hz_y, hbm, le_rfl⟩
    have hbuy_le_m : buy ≤ z.c.source.last := Nat.le_of_lt hbm
    have hy_buy : y buy = x buy := by simp [y, hbuy_le_m]
    by_cases hexit_m : exitTime ≤ z.c.source.last
    · have hy_exit : y exitTime = x exitTime := by simp [y, hexit_m]
      rw [hy_buy, hy_exit] at hexit_le
      exact ⟨exitTime, hexit_gt, hexit_m, hexit_le⟩
    · have hy_exit : y exitTime = x z.c.source.last := by simp [y, hexit_m]
      rw [hy_buy, hy_exit] at hexit_le
      exact absurd hgt (not_lt_of_ge hexit_le)

private def maxRowLen {P : Type u} [LinearOrder P] {rule : BlockRule.{u}} {dir : CoarseDirPolicy}
    {extractBase : History P → AltSeq P}
    (towerOf : (h : History P) → LevelTower rule dir (extractBase h))
    (x : InfPath P) : Nat → Nat
  | 0 => 0
  | k + 1 => max (maxRowLen towerOf x k) (towerOf (prefixOf x (k + 1))).partition.rows.length

private theorem rowLen_le_maxRowLen {P : Type u} [LinearOrder P] {rule : BlockRule.{u}}
    {dir : CoarseDirPolicy} {extractBase : History P → AltSeq P}
    (towerOf : (h : History P) → LevelTower rule dir (extractBase h))
    (x : InfPath P) : ∀ {B m : Nat}, 0 < m → m ≤ B →
      (towerOf (prefixOf x m)).partition.rows.length ≤ maxRowLen towerOf x B
  | 0, m, hm, hle => by omega
  | k + 1, m, hm, hle => by
    by_cases hmk : m = k + 1
    · subst hmk
      exact le_max_right _ _
    · exact le_trans (rowLen_le_maxRowLen towerOf x hm (by omega)) (le_max_left _ _)

/-- 铁证 2：第 25 条完全不需要 `MinThree`、`hlen`、`hvalid` 或 `blocksOf row ≠ []`。
仅凭 `hcomp`、`hprom` 与 `hpend`，对固定路径 `x` 和固定常数 `B` 的有限前缀 `{1..B}` 取最大行高即证毕。 -/
theorem not_uniform_boundedTermination_without_minThree_hlen_hvalid
    {P : Type u} [LinearOrder P] {Id : Type*}
    (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P)
    (towerOf : (h : History P) → LevelTower rule dir (extractBase h))
    (readStage : StageReader P rule)
    (live : InfPath P → Prop)
    (pending complete promoted : Id → Decomposition P → Prop)
    (hcomp : ∀ h depth id, 0 < depth →
      complete id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row)
    (hprom : ∀ h depth id, 0 < depth →
      promoted id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row)
    (hpend : ∃ x, live x ∧ ∀ k, ∃ depth id, k ≤ depth ∧
      pending id (readStage depth (prefixOf x 0)).val) :
    ∀ B : Nat, ¬ BoundedTerminationSpec rule readStage live B pending complete promoted := by
  intro B hU
  obtain ⟨x, hlive, hx⟩ := hpend
  let M := maxRowLen towerOf x B
  obtain ⟨depth, id, hdep, hpend_d⟩ := hx (M + 1)
  have hdep_pos : 0 < depth := by omega
  obtain ⟨m, hm_pos, hm_le, hres⟩ := hU x hlive 0 depth id hpend_d
  have hm_le' : m ≤ B := by simpa using hm_le
  have hlen_le : (towerOf (prefixOf x m)).partition.rows.length ≤ M :=
    rowLen_le_maxRowLen towerOf x hm_pos hm_le'
  rcases hres with hc | ⟨higher, hgt, hp⟩
  · obtain ⟨row, hrow⟩ := hcomp (prefixOf x m) depth id hdep_pos hc
    have hlt : depth - 1 < (towerOf (prefixOf x m)).partition.rows.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrow
      cases hrow
    omega
  · have hhi_pos : 0 < higher := by omega
    obtain ⟨row, hrow⟩ := hprom (prefixOf x m) higher id hhi_pos hp
    have hlt : higher - 1 < (towerOf (prefixOf x m)).partition.rows.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hrow
      cases hrow
    omega

/-- 铁证 3a：真正依赖 `MinThree`、`hlen`、`hvalid` 的定量逐层下界定理。 -/
theorem three_pow_le_perLayer_of_minThree_tower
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
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row ∧ blocksOf row ≠ [])
    (hprom : ∀ h depth id, 0 < depth →
      promoted id (readStage depth h).val →
      ∃ row, (towerOf h).partition.rows[depth - 1]? = some row ∧ blocksOf row ≠ [])
    (hbt : BoundedTerminationPerLayer rule readStage live boundFn pending complete promoted)
    {depth : Nat} (hdep : 0 < depth)
    (hpend : ∃ x id, live x ∧ pending id (readStage depth (prefixOf x 0)).val) :
    3 ^ depth ≤ boundFn depth := by
  obtain ⟨x, id, hlive, hp0⟩ := hpend
  obtain ⟨m, _, hmle, hres⟩ := hbt x hlive 0 depth id hp0
  have hm_bound : m ≤ boundFn depth := by simpa using hmle
  have htf := valid_tower_threefold_and_base_width
    (towerOf (prefixOf x m)) (hvalid (prefixOf x m)) hmin
  have hlen_m : (extractBase (prefixOf x m)).items.length ≤ m := by
    have := hlen (prefixOf x m)
    simpa [prefixOf] using this
  rcases hres with hc | ⟨higher, hgt, hp⟩
  · obtain ⟨row, hrow, hne⟩ := hcomp (prefixOf x m) depth id hdep hc
    have hpow := threeFold_depth_bound (towerOf (prefixOf x m)).partition htf.1 htf.2 hrow hne
    have hidx : depth - 1 + 1 = depth := by omega
    rw [hidx] at hpow
    exact le_trans hpow (le_trans hlen_m hm_bound)
  · have hhi_pos : 0 < higher := by omega
    obtain ⟨row, hrow, hne⟩ := hprom (prefixOf x m) higher id hhi_pos hp
    have hpow := threeFold_depth_bound (towerOf (prefixOf x m)).partition htf.1 htf.2 hrow hne
    have hidx : higher - 1 + 1 = higher := by omega
    rw [hidx] at hpow
    have hmono : 3 ^ depth ≤ 3 ^ higher := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hgt)
    exact le_trans hmono (le_trans hpow (le_trans hlen_m hm_bound))

/-- 铁证 3b：`badNoLawsRule` 不满足 `MinThree`，且去掉 `hmin` 时定量下界 `3 ^ 1 ≤ boundFn 1` 确有反例（`boundFn 1 = 1`）。 -/
def oneSegBase : AltSeq Nat := ⟨prices [0, 2], by decide +kernel⟩
def emptyNatAlt : AltSeq Nat := ⟨[], by decide⟩
def oneSegRow : CutChain oneSegBase.items.length :=
  ⟨[0, 1], by decide +kernel, by decide +kernel, by decide +kernel⟩
def oneRowBadTower : LevelTower badNoLawsRule .firstSegment oneSegBase :=
  ⟨⟨[oneSegRow], by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

def oneOrEmptyBase : Bool → AltSeq Nat
  | true => oneSegBase
  | false => emptyNatAlt

def oneOrEmptyBadTower : (b : Bool) → LevelTower badNoLawsRule .firstSegment (oneOrEmptyBase b)
  | true => oneRowBadTower
  | false => emptyTower badNoLawsRule .firstSegment emptyNatAlt

def extractOneOrEmpty (h : History Nat) : AltSeq Nat := oneOrEmptyBase (decide (1 ≤ h.length))

def towerOneOrEmpty (h : History Nat) : LevelTower badNoLawsRule .firstSegment (extractOneOrEmpty h) :=
  oneOrEmptyBadTower (decide (1 ≤ h.length))

def emptyBadDecomp (depth : Nat) :
    {d : Decomposition Nat // d.rule = badNoLawsRule ∧ d.depth = depth} :=
  ⟨{
    depth := depth
    rule := badNoLawsRule
    steps := []
    marks := [0]
    closingDir? := fun _ => none
    closingAtBase := fun _ _ => rfl
    ledger := {
      validMarks := by decide
      price := fun i => Fin.elim0 i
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

def oneSegBadDecomp (depth : Nat) :
    {d : Decomposition Nat // d.rule = badNoLawsRule ∧ d.depth = depth} :=
  ⟨{
    depth := depth
    rule := badNoLawsRule
    steps := oneSegBase.items
    marks := [0]
    closingDir? := fun i => oneSegBase.items[i]?.map Seg.dir
    closingAtBase := fun _ _ => rfl
    ledger := {
      validMarks := by decide +kernel
      price := fun i => DirectedEndpoints.fromSeg oneSegBase.items[i.val]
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

def badLayer1Reader : StageReader Nat badNoLawsRule := fun depth h =>
  if depth = 1 ∧ 1 ≤ h.length then oneSegBadDecomp depth else emptyBadDecomp depth

def pendLayer1 (_ : Unit) (d : Decomposition Nat) : Prop := d.depth = 1
def compNonEmpty (_ : Unit) (d : Decomposition Nat) : Prop := d.steps ≠ []

theorem badNoLawsRule_not_minThree : ¬ MinThree badNoLawsRule := by
  intro h
  have hr : badNoLawsRule.rank 0 oneSegBase.items [] 0 1 = some 0 := by decide +kernel
  have h3 := h 0 oneSegBase.items [] 0 1 0 hr
  omega

theorem cex_three_pow_without_minThree :
    ¬ MinThree badNoLawsRule ∧
    (∀ h : History Nat, (extractOneOrEmpty h).items.length ≤ h.length) ∧
    (∀ h : History Nat, ValidDecomp (towerOneOrEmpty h) = true) ∧
    (∀ h depth id, 0 < depth →
      compNonEmpty id (badLayer1Reader depth h).val →
      ∃ row, (towerOneOrEmpty h).partition.rows[depth - 1]? = some row ∧ blocksOf row ≠ []) ∧
    BoundedTerminationPerLayer badNoLawsRule badLayer1Reader (fun _ => True) (fun _ => 1)
      pendLayer1 compNonEmpty (fun _ _ => False) ∧
    (∃ (x : InfPath Nat) (id : Unit), True ∧ pendLayer1 id (badLayer1Reader 1 (prefixOf x 0)).val) ∧
    ¬ (3 ^ 1 ≤ (fun _ : Nat => 1) 1) := by
  have hlen1 : oneSegBase.items.length = 1 := by decide +kernel
  have hval1 : ValidDecomp oneRowBadTower = true := by decide +kernel
  have hblk1 : blocksOf oneSegRow ≠ [] := by decide +kernel
  refine ⟨badNoLawsRule_not_minThree, ?_, ?_, ?_, ?_, ⟨fun _ => 0, (), trivial, ?_⟩, by decide⟩
  · intro h
    unfold extractOneOrEmpty
    cases hb : decide (1 ≤ h.length)
    · simp [oneOrEmptyBase, emptyNatAlt]
    · have h1 : 1 ≤ h.length := of_decide_eq_true hb
      simpa [oneOrEmptyBase, hlen1] using h1
  · intro h
    unfold towerOneOrEmpty extractOneOrEmpty
    cases decide (1 ≤ h.length)
    · exact validDecomp_emptyTower badNoLawsRule .firstSegment emptyNatAlt
    · exact hval1
  · intro h depth _ _ hcomp
    unfold compNonEmpty badLayer1Reader at hcomp
    split at hcomp
    · rename_i hcond
      obtain ⟨rfl, h1⟩ := hcond
      have hdec : decide (1 ≤ h.length) = true := decide_eq_true h1
      unfold towerOneOrEmpty extractOneOrEmpty
      rw [hdec]
      exact ⟨oneSegRow, rfl, hblk1⟩
    · simp [emptyBadDecomp] at hcomp
  · intro x _ n depth _ hpend
    have hdep : depth = 1 := by
      have h1 : (badLayer1Reader depth (prefixOf x n)).val.depth = 1 := hpend
      have h2 := (badLayer1Reader depth (prefixOf x n)).property.2
      omega
    subst hdep
    refine ⟨n + 1, Nat.lt_succ_self n, le_rfl, Or.inl ?_⟩
    have hlen_succ : 1 ≤ (prefixOf x (n + 1)).length := by simp [prefixOf]
    simp [compNonEmpty, badLayer1Reader, hlen_succ, oneSegBadDecomp, oneSegBase, prices]
  · exact (badLayer1Reader 1 (prefixOf (fun _ => 0) 0)).property.2

/-- 铁证 4：第 2 项更有内容候选陈述 B/C 在 `badNoLawsRule` + `oneSegBase` 上为假（任何有限塔均不满足 `TopZeroExhaust`）。 -/
private theorem mapM_option_length {α β : Type*} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp [List.mapM_nil] at h
    subst h; rfl
  | cons a tl ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases htl : tl.mapM f with
      | none => simp [hfa, htl] at h
      | some bs =>
        simp [hfa, htl] at h
        subst h
        simp [ih htl]

private theorem badNoLaws_ascend_keeps_len {s : Stage Nat} {row : List Nat} {lc : List Nat} {up : Stage Nat}
    (hs : s.ascend .firstSegment row = some (lc, up)) : 1 ≤ up.items.length := by
  unfold Stage.ascend at hs
  split at hs
  · contradiction
  · rename_i hgood
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', not_or, not_lt,
      Bool.not_eq_false] at hgood
    let cuts := row.map (fun j => s.raw.idxOf j)
    change ((cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen s.items p.1 p.2 .firstSegment)).bind
      (fun bs => some (cuts, Stage.mk bs row)) = some (lc, up) at hs
    cases hm : (cuts.zip cuts.tail).mapM (fun p => BlockRule.coarsen s.items p.1 p.2 .firstSegment) with
    | none => simp [hm] at hs
    | some bs =>
      simp [hm] at hs
      obtain ⟨_, rfl⟩ := hs
      have hlen_bs : bs.length = (cuts.zip cuts.tail).length := mapM_option_length hm
      have hlen_cuts : 2 ≤ cuts.length := by simpa [cuts] using hgood.1
      have hzip_len : (cuts.zip cuts.tail).length = cuts.length - 1 := by
        cases cuts with
        | nil => simp
        | cons _ _ => simp
      dsimp only
      omega

private theorem realize_keeps_nonempty {s top : Stage Nat} {rows : List (List Nat)}
    {lv : List (Stage Nat × List Nat)}
    (hne : 1 ≤ s.items.length)
    (hr : realize .firstSegment s rows = some (lv, top)) : 1 ≤ top.items.length := by
  induction rows generalizing s lv with
  | nil =>
    simp [realize] at hr
    obtain ⟨_, rfl⟩ := hr
    exact hne
  | cons row rest ih =>
    cases ha : s.ascend .firstSegment row with
    | none => simp [realize, ha] at hr
    | some p =>
      obtain ⟨lc, up⟩ := p
      cases hrest : realize .firstSegment up rest with
      | none => simp [realize, ha, hrest] at hr
      | some q =>
        obtain ⟨lv', top'⟩ := q
        simp [realize, ha, hrest] at hr
        obtain ⟨_, rfl⟩ := hr
        exact ih (badNoLaws_ascend_keeps_len ha) hrest

theorem badNoLaws_no_topZeroExhaust (t : LevelTower badNoLawsRule .firstSegment oneSegBase) :
    ¬ TopZeroExhaust t := by
  intro htz
  unfold TopZeroExhaust at htz
  cases hs : t.stages? with
  | none => rw [hs] at htz; exact htz
  | some p =>
    obtain ⟨lv, top⟩ := p
    rw [hs] at htz
    have hbase : 1 ≤ (Stage.bottom oneSegBase).items.length := by decide +kernel
    have htop : 1 ≤ top.items.length := realize_keeps_nonempty hbase hs
    have hmem : (1, 0) ∈ badNoLawsRule.ends lv.length top.items [] 0 := by
      apply ranked_mem badNoLawsRule (by omega) htop
      simp [badNoLawsRule, htop]
    rw [htz] at hmem
    cases hmem

#print axioms weakSafety_of_unbounded_of_immediate_registration_noBot
#print axioms not_uniform_boundedTermination_without_minThree_hlen_hvalid
#print axioms three_pow_le_perLayer_of_minThree_tower
#print axioms badNoLawsRule_not_minThree
#print axioms cex_three_pow_without_minThree
#print axioms badNoLaws_no_topZeroExhaust

end CexAuditFm50
