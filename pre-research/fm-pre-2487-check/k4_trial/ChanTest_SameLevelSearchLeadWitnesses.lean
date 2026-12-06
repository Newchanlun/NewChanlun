module

public import Chan.Proofs.SameLevelSearchLead
public import Chan.Defs.Level.NoCap

/-!
# 带前导搜索的同级别分解规则内核见证与最短分歧检验

本模块以内核可判定求值与完整规范塔构造，检验：
1. 票例 `1, 0, 3, 2, 3`（4 段共端交替折线）：目标深度 0 下 `sameLevelRule` 得空塔 `[]`，
   `sameLevelSearchLeadRule` 得单行塔 `[[0, 4]]`，与长度不超过 3 的一致域下界共同表明最短分歧为 4 段；
2. 去掉共端（跳空 5 段）或去掉交替（单调共端 4 段）的反例，说明 `zigzag_seed_or_next_seed` 两项前提均不可省略。
-/

@[expose] public section

namespace ChanTest.SameLevelSearchLeadWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.SameLevelSearchLead

/-- 由索引、方向与有序两端价构造段（入口价与出口价按方向取端点）。 -/
def mkSeg (idx : Nat) (d : Dir) (lo hi : Nat) (hle : lo ≤ hi) : Seg Nat :=
  let b : Bar Nat := ⟨lo, hi, hle⟩
  let sp : Span := ⟨idx, idx, Nat.le_refl idx⟩
  match d with
  | .up => ⟨.up, b, sp, lo, hi, ⟨Nat.le_refl lo, hle⟩, ⟨hle, Nat.le_refl hi⟩⟩
  | .down => ⟨.down, b, sp, hi, lo, ⟨hle, Nat.le_refl hi⟩, ⟨Nat.le_refl lo, hle⟩⟩

/-- 从自然数价格折线点列生成段列（带起始索引）。 -/
def segsOfPricesAux (idx : Nat) : List Nat → List (Seg Nat)
  | [] => []
  | [_] => []
  | a :: b :: rest =>
    let s : Seg Nat :=
      if h : a < b then mkSeg idx .up a b (Nat.le_of_lt h)
      else if h2 : b < a then mkSeg idx .down b a (Nat.le_of_lt h2)
      else mkSeg idx .up a a (Nat.le_refl a)
    s :: segsOfPricesAux (idx + 1) (b :: rest)

/-- 从自然数价格折线点列生成段列（索引自 0 起）。 -/
def segsOfPrices (ps : List Nat) : List (Seg Nat) :=
  segsOfPricesAux 0 ps

/-- 票例 `1, 0, 3, 2, 3` 对应的 4 段严格交替共端折线。 -/
def wLead4 : Zigzag Nat :=
  ⟨⟨segsOfPrices [1, 0, 3, 2, 3], by decide⟩, by decide⟩

/-- 构造空切点塔。 -/
def towerEmpty (r : BlockRule.{0}) (base : AltSeq Nat) :
    LevelTower r .firstSegment base where
  partition := ⟨[], by simp⟩
  anchored := by intro row h; simp at h
  realized := rfl

/-- 在票例 `1, 0, 3, 2, 3` 上构造单行切点塔 `[[0, 4]]`。 -/
def towerRow04 (r : BlockRule.{0}) :
    LevelTower r .firstSegment wLead4.val where
  partition := ⟨[⟨[0, 4], by decide, by decide, by decide⟩], by decide⟩
  anchored := by
    intro row h
    simp only [List.mem_singleton] at h
    subst h
    rfl
  realized := by decide

/-- 票例 `1, 0, 3, 2, 3` 分歧见证：目标深度 0 下 `sameLevelRule` 唯一规范切点表为 `[]`，
`sameLevelSearchLeadRule` 唯一规范切点表为 `[[0, 4]]`。 -/
theorem witness_lead4_divergence :
    wLead4.val.items.length = 4 ∧
    CanSeedCenter wLead4.val.items 0 = false ∧
    firstSeedFrom wLead4.val.items 0 = some 1 ∧
    (∃ tA : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .firstSegment wLead4.val,
      tA.val.cuts = []) ∧
    (∀ tA : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .firstSegment wLead4.val,
      tA.val.cuts = []) ∧
    (∃ tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wLead4.val,
      tB.val.cuts = [[0, 4]]) ∧
    (∀ tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wLead4.val,
      tB.val.cuts = [[0, 4]]) := by
  let tA0 : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .firstSegment wLead4.val :=
    ⟨towerEmpty _ wLead4.val, rfl, by decide⟩
  let tB0 : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wLead4.val :=
    ⟨towerRow04 _, rfl, rfl⟩
  have huA := localCanonical_sameLevel_zero_unique noCapRule
    (dir := .firstSegment) (base := wLead4.val)
  have huB := localCanonical_sameLevelSearchLead_zero_unique noCapRule
    (dir := .firstSegment) (base := wLead4.val)
  refine ⟨rfl, rfl, rfl, ⟨tA0, rfl⟩, ?_, ⟨tB0, rfl⟩, ?_⟩
  · intro tA
    obtain ⟨u, hu⟩ := huA
    exact (hu tA).symm.trans (hu tA0)
  · intro tB
    obtain ⟨u, hu⟩ := huB
    exact (hu tB).symm.trans (hu tB0)

/-- 去掉共端前提的反例：5 段严格交替但存在跳空的段列，首核位于位置 2。 -/
def wAltGap5 : List (Seg Nat) :=
  [ mkSeg 0 .down 0 1 (by decide),
    mkSeg 1 .up 2 3 (by decide),
    mkSeg 2 .down 4 6 (by decide),
    mkSeg 3 .up 4 6 (by decide),
    mkSeg 4 .down 4 6 (by decide) ]

/-- 去掉交替前提的反例：4 段共端单调上行折线，位置 0 与位置 1 均不成核。 -/
def wMonoJoined4 : List (Seg Nat) :=
  segsOfPrices [0, 1, 2, 3, 4]

/-- 核验 `zigzag_seed_or_next_seed` 与 `zigzag_firstSeedFrom_le_succ` 的两项前提反例。 -/
theorem witness_zigzag_premise_counterexamples :
    List.IsChain (fun a b => a.dir ≠ b.dir) wAltGap5 ∧
    CanSeedCenter wAltGap5 0 = false ∧
    CanSeedCenter wAltGap5 1 = false ∧
    firstSeedFrom wAltGap5 0 = some 2 ∧
    (∀ p ∈ wMonoJoined4.zip wMonoJoined4.tail, p.1.zigEnd = p.2.zigStart) ∧
    CanSeedCenter wMonoJoined4 0 = false ∧
    CanSeedCenter wMonoJoined4 1 = false ∧
    firstSeedFrom wMonoJoined4 0 = none := by
  decide

end ChanTest.SameLevelSearchLeadWitnesses
