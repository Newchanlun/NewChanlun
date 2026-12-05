import ChanExplore.NoCapUpperCandidates

namespace ChanExplore.NoCapUpper

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.Fm10bExpandBranch

section Builders

/-- 从折线顶点构造 `Zigzag Int`（同时带交替与共端证明）。 -/
def mkZigzag (ps : List Int)
    (halt : (polyI ps).IsChain (fun a b => a.dir ≠ b.dir))
    (hjoin : ∀ p ∈ (polyI ps).zip (polyI ps).tail, p.1.zigEnd = p.2.zigStart) :
    Zigzag Int :=
  ⟨⟨polyI ps, halt⟩, hjoin⟩

/-- 构造一条合法切点链。 -/
def mkCutChain (n : Nat) (ms : List Nat)
    (hne : ms ≠ []) (hinc : ms.IsChain (· < ·)) (hbnd : ∀ i ∈ ms, i ≤ n) :
    CutChain n :=
  ⟨ms, hne, hinc, hbnd⟩

/-- 构造单层切点塔（深度 1：底层 + 第 1 层粗化段列）。 -/
def mkTower1 (r : BlockRule.{0}) (base : AltSeq Int) (row0 : CutChain base.items.length)
    (hanch : row0.anchoredZero)
    (hreal : (realize .firstSegment (Stage.bottom base) [row0.marks]).isSome = true) :
    LevelTower r .firstSegment base :=
  ⟨⟨[row0], by intro p hp; simp at hp⟩,
   by intro row hrow; simp at hrow; rwa [hrow],
   hreal⟩

/-- 构造双层切点塔（深度 2：底层 + 第 1 层 + 第 2 层）。 -/
def mkTower2 (r : BlockRule.{0}) (base : AltSeq Int)
    (row0 row1 : CutChain base.items.length)
    (hnest : ∀ j ∈ row1.marks, j ∈ row0.marks)
    (hanch0 : row0.anchoredZero) (hanch1 : row1.anchoredZero)
    (hreal : (realize .firstSegment (Stage.bottom base) [row0.marks, row1.marks]).isSome = true) :
    LevelTower r .firstSegment base :=
  ⟨⟨[row0, row1], by
      intro p hp
      simp at hp
      subst hp
      exact hnest⟩,
   by
      intro row hrow
      simp at hrow
      rcases hrow with rfl | rfl
      · exact hanch0
      · exact hanch1,
   hreal⟩

/-- 从任意规范塔提取由 `BlockRule.coarsen` 产生的第 1 层粗化段列。 -/
def level1Of {r : BlockRule.{0}} {base : AltSeq Int} (t : LevelTower r .firstSegment base) :
    Option (List (Seg Int)) :=
  match t.stages? with
  | some ([_], top) => some top.items
  | some (_ :: (st1, _) :: _, _) => some st1.items
  | _ => none

/-- 简写当前三条现行规则。 -/
abbrev rCarryNine : BlockRule.{0} := carryNineRule CarryNineParams.default
abbrev rNoCap : BlockRule.{0} := noCapRule
abbrev rSameLevel0 : BlockRule.{0} := sameLevelRule 0 rCarryNine

/-- 离线读数摘要：`(k, cutEnd, hasExp, isExpand)`。 -/
abbrev HitSummary := Option (Nat × Nat × Bool × Bool)

/-- 在线读数摘要：`(tOnline, k, cutEnd, hasExp, isExpand)`。 -/
abbrev OnlineSummary := Option (Nat × Nat × Nat × Bool × Bool)

def summarizeHit (h : Option (ScanHit Int)) : HitSummary :=
  h.map fun x => (x.k, x.cutEnd, x.hasExp, x.branch == .viaExpand)

def summarizeOnline (h : Option (Nat × ScanHit Int)) : OnlineSummary :=
  h.map fun p => (p.1, p.2.k, p.2.cutEnd, p.2.hasExp, p.2.branch == .viaExpand)

/-- 按固定顺序求值 8 个候选离线读数：
    `[C0_base, C1_stop, C1_cut, C2_req3, C2_3fst, C3_same, C13_stS, C123_all]`。 -/
def evalAllCandidatesOffline (xs : List (Seg Int)) (seed : Nat) : List HitSummary :=
  [ summarizeHit (candBaseline xs seed false),
    summarizeHit (candC1Stop xs seed false),
    summarizeHit (candC1CutEnd xs seed false),
    summarizeHit (candC2ReqThird xs seed false),
    summarizeHit (candC2ThirdFirst xs seed false),
    summarizeHit (candC3SameSide xs seed false),
    summarizeHit (candC13StopSameSide xs seed false),
    summarizeHit (candC123All xs seed false) ]

/-- 按固定顺序求值 8 个候选在线读数。 -/
def evalAllCandidatesOnline (xs : List (Seg Int)) (seed : Nat) : List OnlineSummary :=
  [ summarizeOnline (onlineScanHitCand? .afterK .current false xs seed false),
    summarizeOnline (onlineScanHitCand? .fromStop .current false xs seed false),
    summarizeOnline (onlineScanHitCand? .fromCutEnd .current false xs seed false),
    summarizeOnline (onlineScanHitCand? .afterK .requireThird false xs seed false),
    summarizeOnline (onlineScanHitCand? .afterK .thirdFirst false xs seed false),
    summarizeOnline (onlineScanHitCand? .afterK .current true xs seed false),
    summarizeOnline (onlineScanHitCand? .fromStop .current true xs seed false),
    summarizeOnline (onlineScanHitCand? .fromStop .requireThird true xs seed false) ]

end Builders

/-! ## 第一层：任意段列 `List (Seg Int)` 上的内核见证 -/
section Layer1Witnesses

-- 行为 1（.viaExpand，严版跳完整中间枢）：复用 `Fm10bExpandBranch.ceAB_P1_joined`
theorem layer1_b1_strict_expand :
    (scanHitB? ceAB_P1_joined 0 false).any (fun h =>
      h.branch == .viaExpand && h.k == h.z.stop &&
      Center.CanSeedCenter ceAB_P1_joined h.z.stop &&
      firstSeedFrom ceAB_P1_joined (h.k + 1) == some 7 &&
      decide (h.z.stop + 3 ≤ 7)) = true := by
  decide +kernel

-- 行为 1（.viaThird 标志位，严版跳完整中间枢，9 段）
def wL1_b1_third : List (Seg Int) :=
  [ mkSegI .up 0 10 0, mkSegI .down 2 3 1, mkSegI .up 2 3 2,
    mkSegI .up 4 5 3, mkSegI .down 4 5 4, mkSegI .up 4 5 5,
    mkSegI .up 6 7 6, mkSegI .down 6 7 7, mkSegI .up 6 7 8 ]

theorem layer1_b1_strict_third :
    (scanHitB? wL1_b1_third 0 false).any (fun h =>
      h.branch == .viaThird && h.hasExp && h.k == h.z.stop &&
      Center.CanSeedCenter wL1_b1_third h.z.stop &&
      firstSeedFrom wL1_b1_third (h.k + 1) == some 6 &&
      decide (h.z.stop + 3 ≤ 6)) = true := by
  decide +kernel

-- 行为 2（dep = none，.viaExpand 闭合）：复用 `Fm10bExpandBranch.ceAll_P3P7`
theorem layer1_b2_dep_none :
    noCapDepOffline? ceAll_P3P7 0 = some 3 ∧
    noCapDepOnline? ceAll_P3P7 0 = some 3 ∧
    pullbackDep? ceAll_P3P7 0 = none := by
  decide +kernel

-- 行为 2（离线 dep = some 4 ≠ some 3，7 段）
def wL1_b2_some : List (Seg Int) :=
  [ mkSegI .up 0 6 0, mkSegI .down 2 3 1, mkSegI .up 2 3 2, mkSegI .up 1 4 3,
    mkSegI .up 5 6 4, mkSegI .down 5 6 5, mkSegI .up 5 6 6 ]

theorem layer1_b2_dep_some_offline :
    noCapDepOffline? wL1_b2_some 0 = some 3 ∧
    pullbackDep? wL1_b2_some 0 = some 4 ∧
    noCapDepOnline? wL1_b2_some 0 = some 4 := by
  decide +kernel

-- 行为 3（.viaExpand 闭合，异侧后枢）：复用 `Fm10bExpandBranch.ceAll_P3P7`
theorem layer1_b3_expand :
    (scanHitB? ceAll_P3P7 0 false).any (fun h =>
      h.branch == .viaExpand && h.hasExp &&
      !hasSameSideExpansionAfter ceAll_P3P7 h.z h.side h.k) = true := by
  decide +kernel

-- 行为 3（.viaThird 标志位，异侧后枢，8 段）
def wL1_b3_third : List (Seg Int) :=
  [ mkSegI .up 0 10 0, mkSegI .down 3 4 1, mkSegI .up 3 4 2, mkSegI .up 3 6 3,
    mkSegI .down 5 6 4, mkSegI .up 1 2 5, mkSegI .down 1 2 6, mkSegI .up 1 2 7 ]

theorem layer1_b3_third :
    (scanHitB? wL1_b3_third 0 false).any (fun h =>
      h.branch == .viaThird && h.hasExp &&
      !hasSameSideExpansionAfter wL1_b3_third h.z h.side h.k) = true := by
  decide +kernel

end Layer1Witnesses

/-! ## 第二层（规则 1：`sameLevelRule 0`）：规范塔第 1 层粗化段列见证 -/
section Layer2SameLevel0

-- SL0-1：21 段（22 顶点，0..3 最短）在线 + 离线行为 1（非严版 `n = 4`）+ 行为 2（`dep = none`）
def ps_SL0_b1_exp : List Int :=
  [2, 3, 2, 3, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1]

def zig_SL0_b1_exp : Zigzag Int :=
  mkZigzag ps_SL0_b1_exp (by decide +kernel) (by decide +kernel)

def tower_SL0_b1_exp : LevelTower rSameLevel0 .firstSegment zig_SL0_b1_exp.toAltSeq :=
  mkTower1 rSameLevel0 zig_SL0_b1_exp.toAltSeq
    (mkCutChain 21 [0, 3, 6, 9, 12, 15, 18, 21] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem wit_SL0_b1_exp_canonical :
    ValidDecomp tower_SL0_b1_exp = true ∧ IsLocalCanonical tower_SL0_b1_exp = true := by
  decide +kernel

theorem wit_SL0_b1_exp_behavior :
    (level1Of tower_SL0_b1_exp).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (onlineScanHitB? ys 0 false).any (fun p =>
        let pref := ys.take p.1
        p.1 == 7 && p.2.branch == .viaExpand && p.2.k == 3 && p.2.z.stop == 3 &&
        Center.CanSeedCenter pref 3 && firstSeedFrom pref 4 == some 4) &&
      pullbackDep? ys 0 == none) = true := by
  decide +kernel

theorem wit_SL0_b1_exp_cands :
    (level1Of tower_SL0_b1_exp).map (fun ys =>
      (evalAllCandidatesOffline ys 0, evalAllCandidatesOnline ys 0)) =
    some (
      [ some (3, 3, true, true), some (3, 3, true, true), some (3, 3, true, true),
        none, some (3, 3, true, true), some (3, 3, true, true),
        some (3, 3, true, true), none ],
      [ some (7, 3, 3, true, true), some (6, 3, 3, true, true), some (6, 3, 3, true, true),
        none, some (7, 3, 3, true, true), some (7, 3, 3, true, true),
        some (6, 3, 3, true, true), none ]) := by
  rfl

-- SL0-2：21 段（22 顶点，0..3 最短）在线 + 离线行为 2（`dep = none`）+ 行为 3（`.viaExpand` 异侧）
def ps_SL0_b2_b3_exp : List Int :=
  [0, 1, 0, 1, 0, 2, 1, 2, 1, 2, 0, 3, 2, 3, 2, 3, 0, 1, 0, 1, 0, 2]

def zig_SL0_b2_b3_exp : Zigzag Int :=
  mkZigzag ps_SL0_b2_b3_exp (by decide +kernel) (by decide +kernel)

def tower_SL0_b2_b3_exp : LevelTower rSameLevel0 .firstSegment zig_SL0_b2_b3_exp.toAltSeq :=
  mkTower1 rSameLevel0 zig_SL0_b2_b3_exp.toAltSeq
    (mkCutChain 21 [0, 3, 6, 9, 12, 15, 18, 21] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem wit_SL0_b2_b3_exp_canonical :
    ValidDecomp tower_SL0_b2_b3_exp = true ∧ IsLocalCanonical tower_SL0_b2_b3_exp = true := by
  decide +kernel

theorem wit_SL0_b2_b3_exp_behavior :
    (level1Of tower_SL0_b2_b3_exp).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (onlineScanHitB? ys 0 false).any (fun p =>
        let pref := ys.take p.1
        p.1 == 7 && p.2.branch == .viaExpand && p.2.k == 3 && p.2.z.stop == 4 &&
        !hasSameSideExpansionAfter pref p.2.z p.2.side p.2.k) &&
      pullbackDep? ys 0 == none) = true := by
  decide +kernel

theorem wit_SL0_b2_b3_exp_cands :
    (level1Of tower_SL0_b2_b3_exp).map (fun ys =>
      (evalAllCandidatesOffline ys 0, evalAllCandidatesOnline ys 0)) =
    some (
      [ some (3, 4, true, true), some (3, 4, true, true), some (3, 4, true, true),
        none, some (3, 4, true, true), none,
        some (4, 4, true, true), none ],
      [ some (7, 3, 4, true, true), some (7, 3, 4, true, true), some (7, 3, 4, true, true),
        none, some (7, 3, 4, true, true), none,
        some (7, 4, 4, true, true), none ]) := by
  rfl

-- SL0-3：21 段（22 顶点，0..3 最短）离线行为 2（`noCapDepOffline? = some 3` vs `pullbackDep? = some 4`）
def ps_SL0_b2_some : List Int :=
  [0, 1, 0, 1, 0, 2, 1, 2, 1, 2, 0, 3, 2, 3, 2, 3, 2, 3, 2, 3, 0, 2]

def zig_SL0_b2_some : Zigzag Int :=
  mkZigzag ps_SL0_b2_some (by decide +kernel) (by decide +kernel)

def tower_SL0_b2_some : LevelTower rSameLevel0 .firstSegment zig_SL0_b2_some.toAltSeq :=
  mkTower1 rSameLevel0 zig_SL0_b2_some.toAltSeq
    (mkCutChain 21 [0, 3, 6, 9, 12, 15, 18, 21] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem wit_SL0_b2_some_canonical :
    ValidDecomp tower_SL0_b2_some = true ∧ IsLocalCanonical tower_SL0_b2_some = true := by
  decide +kernel

theorem wit_SL0_b2_some_behavior :
    (level1Of tower_SL0_b2_some).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      noCapDepOffline? ys 0 == some 3 &&
      pullbackDep? ys 0 == some 4 &&
      noCapDepOnline? ys 0 == some 4) = true := by
  decide +kernel

theorem wit_SL0_b2_some_cands :
    (level1Of tower_SL0_b2_some).map (fun ys => evalAllCandidatesOffline ys 0) =
    some [ some (3, 4, true, true), some (3, 4, true, true), some (3, 4, true, true),
           some (4, 4, false, false), some (4, 4, false, false), some (4, 4, false, false),
           some (4, 4, true, false), some (4, 4, true, false) ] := by
  rfl

-- SL0-4：21 段（22 顶点）离线 `.viaThird` 标志位行为 1（非严版 `k = 3 = z.stop`, `n = 4`）
def ps_SL0_b1_third : List Int :=
  [5, 8, 5, 7, 5, 6, 0, 8, 3, 4, 1, 2, 1, 2, 1, 2, 0, 2, 0, 6, 0, 7]

def zig_SL0_b1_third : Zigzag Int :=
  mkZigzag ps_SL0_b1_third (by decide +kernel) (by decide +kernel)

def tower_SL0_b1_third : LevelTower rSameLevel0 .firstSegment zig_SL0_b1_third.toAltSeq :=
  mkTower1 rSameLevel0 zig_SL0_b1_third.toAltSeq
    (mkCutChain 21 [0, 3, 6, 9, 12, 15, 18, 21] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

theorem wit_SL0_b1_third_canonical :
    ValidDecomp tower_SL0_b1_third = true ∧ IsLocalCanonical tower_SL0_b1_third = true := by
  decide +kernel

theorem wit_SL0_b1_third_behavior :
    (level1Of tower_SL0_b1_third).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (scanHitB? ys 0 false).any (fun h =>
        h.branch == .viaThird && h.hasExp && h.k == 3 && h.z.stop == 3 &&
        Center.CanSeedCenter ys 3 && firstSeedFrom ys 4 == some 4)) = true := by
  decide +kernel

end Layer2SameLevel0

/-! ## 第二层（规则 2：`noCapRule`）：规范塔第 1 层粗化段列见证 -/
section Layer2NoCap

-- NC-1：44 段（45 顶点）在线 + 离线严版行为 1（`.viaExpand`, `k = 3 = z.stop`, `n = 6 ≥ z.stop + 3`）+ 行为 2 + 行为 3
def ps_NC_b1_strict_exp : List Int :=
  [11, 10, 13, 8, 13, 7, 23, 20, 22, 10, 20, 11, 16, 11, 12, 7, 9, 8, 9, 1, 2, 1, 5, 2, 11, 4, 11, 0, 15, 14, 16, 14, 15, 14, 31, 29, 30, 26, 37, 32, 36, 28, 46, 44, 46]

def zig_NC_b1_strict_exp : Zigzag Int :=
  mkZigzag ps_NC_b1_strict_exp (by decide +kernel) (by decide +kernel)

def tower_NC_b1_strict_exp : LevelTower rNoCap .firstSegment zig_NC_b1_strict_exp.toAltSeq :=
  mkTower2 rNoCap zig_NC_b1_strict_exp.toAltSeq
    (mkCutChain 44 [0, 6, 11, 15, 19, 24, 28, 34, 38, 42] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (mkCutChain 44 [0, 15] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wit_NC_b1_strict_exp_canonical :
    ValidDecomp tower_NC_b1_strict_exp = true ∧ IsLocalCanonical tower_NC_b1_strict_exp = true := by
  decide +kernel

theorem wit_NC_b1_strict_exp_behavior :
    (level1Of tower_NC_b1_strict_exp).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (onlineScanHitB? ys 0 false).any (fun p =>
        let pref := ys.take p.1
        p.1 == 9 && p.2.branch == .viaExpand && p.2.k == 3 && p.2.z.stop == 3 &&
        Center.CanSeedCenter pref 3 && firstSeedFrom pref 4 == some 6 &&
        !hasSameSideExpansionAfter pref p.2.z p.2.side p.2.k) &&
      pullbackDep? ys 0 == none) = true := by
  decide +kernel

theorem wit_NC_b1_strict_exp_cands :
    (level1Of tower_NC_b1_strict_exp).map (fun ys =>
      (evalAllCandidatesOffline ys 0, evalAllCandidatesOnline ys 0)) =
    some (
      [ some (3, 3, true, true), some (3, 3, true, true), some (3, 3, true, true),
        none, some (3, 3, true, true), none,
        some (3, 3, true, true), none ],
      [ some (9, 3, 3, true, true), some (6, 3, 3, true, true), some (6, 3, 3, true, true),
        none, some (9, 3, 3, true, true), none,
        some (6, 3, 3, true, true), none ]) := by
  rfl

-- NC-2：39 段（40 顶点，较短）在线 + 离线行为 1（`n = 4`）+ 行为 2（`dep = none`）
def ps_NC_b1_any_b2 : List Int :=
  [23, 24, 23, 25, 20, 24, 16, 20, 17, 25, 12, 16, 15, 16, 13, 14, 12, 14, 11, 13, 7, 12, 8, 13, 11, 16, 13, 15, 8, 13, 9, 10, 5, 9, 4, 5, 0, 5, 1, 5]

def zig_NC_b1_any_b2 : Zigzag Int :=
  mkZigzag ps_NC_b1_any_b2 (by decide +kernel) (by decide +kernel)

def tower_NC_b1_any_b2 : LevelTower rNoCap .firstSegment zig_NC_b1_any_b2.toAltSeq :=
  mkTower2 rNoCap zig_NC_b1_any_b2.toAltSeq
    (mkCutChain 39 [0, 6, 10, 14, 20, 25, 30, 34] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (mkCutChain 39 [0, 14] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wit_NC_b1_any_b2_canonical :
    ValidDecomp tower_NC_b1_any_b2 = true ∧ IsLocalCanonical tower_NC_b1_any_b2 = true := by
  decide +kernel

theorem wit_NC_b1_any_b2_behavior :
    (level1Of tower_NC_b1_any_b2).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      noCapDepOnline? ys 0 == some 3 &&
      pullbackDep? ys 0 == none) = true := by
  decide +kernel

-- NC-3：50 段（51 顶点）离线行为 2（`noCapDepOffline? = some 3` vs `pullbackDep? = some 4`）
def ps_NC_b2_some : List Int :=
  [5, 3, 7, 0, 8, 7, 10, 3, 7, 3, 10, 8, 12, 9, 10, 8, 16, 9, 15, 11, 19, 14, 16, 7, 15, 11, 17, 9, 14, 11, 13, 12, 18, 13, 16, 13, 14, 10, 19, 12, 15, 14, 18, 13, 18, 17, 19, 18, 23, 19, 22]

def zig_NC_b2_some : Zigzag Int :=
  mkZigzag ps_NC_b2_some (by decide +kernel) (by decide +kernel)

def tower_NC_b2_some : LevelTower rNoCap .firstSegment zig_NC_b2_some.toAltSeq :=
  mkTower2 rNoCap zig_NC_b2_some.toAltSeq
    (mkCutChain 50 [0, 4, 12, 18, 29, 40, 44, 48] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (mkCutChain 50 [0, 29] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wit_NC_b2_some_canonical :
    ValidDecomp tower_NC_b2_some = true ∧ IsLocalCanonical tower_NC_b2_some = true := by
  decide +kernel

theorem wit_NC_b2_some_behavior :
    (level1Of tower_NC_b2_some).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      noCapDepOffline? ys 0 == some 3 &&
      pullbackDep? ys 0 == some 4 &&
      noCapDepOnline? ys 0 == some 4) = true := by
  decide +kernel

theorem wit_NC_b2_some_cands :
    (level1Of tower_NC_b2_some).map (fun ys => evalAllCandidatesOffline ys 0) =
    some [ some (3, 4, true, true), some (3, 4, true, true), some (3, 4, true, true),
           some (4, 4, false, false), some (4, 4, false, false), some (4, 4, false, false),
           some (4, 4, true, false), some (4, 4, true, false) ] := by
  rfl

-- NC-4：63 段（64 顶点）离线 `.viaThird` 严版行为 1（`k = 3 = z.stop`, `n = 6`）
def ps_NC_b1_strict_third : List Int :=
  [38, 36, 38, 37, 38, 25, 28, 22, 24, 23, 24, 23, 24, 17, 19, 13, 19, 17, 25, 16, 23, 15, 23, 21, 24, 16, 24, 15, 20, 4, 7, 0, 11, 10, 21, 19, 22, 21, 35, 30, 35, 30, 49, 43, 50, 45, 56, 49, 56, 52, 53, 50, 54, 42, 47, 42, 48, 34, 37, 34, 35, 32, 34, 29]

def zig_NC_b1_strict_third : Zigzag Int :=
  mkZigzag ps_NC_b1_strict_third (by decide +kernel) (by decide +kernel)

def tower_NC_b1_strict_third : LevelTower rNoCap .firstSegment zig_NC_b1_strict_third.toAltSeq :=
  mkTower2 rNoCap zig_NC_b1_strict_third.toAltSeq
    (mkCutChain 63 [0, 5, 13, 22, 27, 32, 38, 42, 48, 53, 57] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (mkCutChain 63 [0, 22] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wit_NC_b1_strict_third_canonical :
    ValidDecomp tower_NC_b1_strict_third = true ∧ IsLocalCanonical tower_NC_b1_strict_third = true := by
  decide +kernel

theorem wit_NC_b1_strict_third_behavior :
    (level1Of tower_NC_b1_strict_third).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (scanHitB? ys 0 false).any (fun h =>
        h.branch == .viaThird && h.hasExp && h.k == 3 && h.z.stop == 3 &&
        Center.CanSeedCenter ys 3 && firstSeedFrom ys 4 == some 6)) = true := by
  decide +kernel

theorem wit_NC_b1_strict_third_cands :
    (level1Of tower_NC_b1_strict_third).map (fun ys => evalAllCandidatesOffline ys 0) =
    some [ some (3, 3, true, false), some (3, 3, true, false), some (3, 3, true, false),
           some (3, 3, true, false), some (3, 3, true, false), some (3, 3, false, false),
           some (3, 3, true, false), some (3, 3, true, false) ] := by
  rfl

-- NC-5：43 段（44 顶点）离线 `.viaThird` 行为 3（异侧后枢）
def ps_NC_b3_third : List Int :=
  [4, 0, 8, 3, 14, 12, 15, 14, 22, 20, 22, 19, 20, 14, 17, 13, 14, 3, 8, 0, 5, 4, 12, 6, 23, 21, 24, 18, 21, 13, 22, 14, 34, 33, 37, 28, 35, 22, 27, 26, 27, 21, 23, 17]

def zig_NC_b3_third : Zigzag Int :=
  mkZigzag ps_NC_b3_third (by decide +kernel) (by decide +kernel)

def tower_NC_b3_third : LevelTower rNoCap .firstSegment zig_NC_b3_third.toAltSeq :=
  mkTower2 rNoCap zig_NC_b3_third.toAltSeq
    (mkCutChain 43 [0, 4, 8, 13, 17, 22, 32, 37, 41] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (mkCutChain 43 [0, 17] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wit_NC_b3_third_canonical :
    ValidDecomp tower_NC_b3_third = true ∧ IsLocalCanonical tower_NC_b3_third = true := by
  decide +kernel

theorem wit_NC_b3_third_behavior :
    (level1Of tower_NC_b3_third).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (scanHitB? ys 0 false).any (fun h =>
        h.branch == .viaThird && h.hasExp &&
        !hasSameSideExpansionAfter ys h.z h.side h.k)) = true := by
  decide +kernel

theorem wit_NC_b3_third_cands :
    (level1Of tower_NC_b3_third).map (fun ys => evalAllCandidatesOffline ys 0) =
    some [ some (3, 4, true, false), some (3, 4, true, false), some (3, 4, true, false),
           some (3, 4, true, false), some (3, 4, true, false), some (3, 4, false, false),
           some (3, 4, false, false), some (3, 4, false, false) ] := by
  rfl

end Layer2NoCap

/-! ## 第二层（规则 3：`carryNineRule CarryNineParams.default`）：规范塔第 1 层粗化段列见证 -/
section Layer2CarryNine

-- C9-1：49 段（50 顶点）在线 + 离线严版行为 1（`.viaExpand`, `seed = 1`, `k = 4 = z.stop`, `n = 7`）+ 行为 2
def ps_C9_b1_strict_exp : List Int :=
  [44, 48, 42, 45, 43, 51, 45, 50, 39, 40, 38, 39, 25, 30, 29, 35, 24, 25, 22, 26, 24, 25, 13, 15, 12, 13, 0, 2, 1, 6, 5, 6, 5, 9, 8, 13, 12, 17, 14, 17, 13, 21, 18, 20, 19, 33, 23, 24, 17, 19]

def zig_C9_b1_strict_exp : Zigzag Int :=
  mkZigzag ps_C9_b1_strict_exp (by decide +kernel) (by decide +kernel)

def tower_C9_b1_strict_exp : LevelTower rCarryNine .firstSegment zig_C9_b1_strict_exp.toAltSeq :=
  mkTower2 rCarryNine zig_C9_b1_strict_exp.toAltSeq
    (mkCutChain 49 [0, 8, 12, 19, 22, 26, 29, 33, 37, 41, 48] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (mkCutChain 49 [0, 22, 33] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wit_C9_b1_strict_exp_canonical :
    ValidDecomp tower_C9_b1_strict_exp = true ∧ IsLocalCanonical tower_C9_b1_strict_exp = true := by
  decide +kernel

theorem wit_C9_b1_strict_exp_behavior :
    (level1Of tower_C9_b1_strict_exp).any (fun ys =>
      firstSeedFrom ys 0 == some 1 &&
      (onlineScanHitB? ys 1 false).any (fun p =>
        let pref := ys.take p.1
        p.1 == 10 && p.2.branch == .viaExpand && p.2.k == 4 && p.2.z.stop == 4 &&
        Center.CanSeedCenter pref 4 && firstSeedFrom pref 5 == some 7) &&
      pullbackDep? ys 1 == none) = true := by
  decide +kernel

theorem wit_C9_b1_strict_exp_cands :
    (level1Of tower_C9_b1_strict_exp).map (fun ys =>
      (evalAllCandidatesOffline ys 1, evalAllCandidatesOnline ys 1)) =
    some (
      [ some (4, 4, true, true), none, none,
        none, some (4, 4, true, true), some (4, 4, true, true),
        none, none ],
      [ some (10, 4, 4, true, true), none, none,
        none, some (10, 4, 4, true, true), some (10, 4, 4, true, true),
        none, none ]) := by
  rfl

-- C9-2：46 段（47 顶点）在线 + 离线行为 3（`.viaExpand` 异侧）+ 行为 2（`dep = none`）
def ps_C9_b3_exp : List Int :=
  [24, 20, 25, 24, 25, 16, 22, 19, 21, 17, 19, 17, 18, 14, 17, 12, 17, 9, 13, 12, 19, 16, 21, 16, 17, 11, 12, 2, 11, 0, 11, 6, 10, 4, 11, 6, 12, 7, 13, 5, 16, 15, 16, 11, 19, 17, 20]

def zig_C9_b3_exp : Zigzag Int :=
  mkZigzag ps_C9_b3_exp (by decide +kernel) (by decide +kernel)

def tower_C9_b3_exp : LevelTower rCarryNine .firstSegment zig_C9_b3_exp.toAltSeq :=
  mkTower2 rCarryNine zig_C9_b3_exp.toAltSeq
    (mkCutChain 46 [0, 8, 17, 20, 28, 37, 40, 44] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (mkCutChain 46 [0, 28] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wit_C9_b3_exp_canonical :
    ValidDecomp tower_C9_b3_exp = true ∧ IsLocalCanonical tower_C9_b3_exp = true := by
  decide +kernel

theorem wit_C9_b3_exp_behavior :
    (level1Of tower_C9_b3_exp).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (onlineScanHitB? ys 0 false).any (fun p =>
        let pref := ys.take p.1
        p.1 == 7 && p.2.branch == .viaExpand && p.2.k == 3 && p.2.z.stop == 4 &&
        !hasSameSideExpansionAfter pref p.2.z p.2.side p.2.k) &&
      pullbackDep? ys 0 == none) = true := by
  decide +kernel

theorem wit_C9_b3_exp_cands :
    (level1Of tower_C9_b3_exp).map (fun ys =>
      (evalAllCandidatesOffline ys 0, evalAllCandidatesOnline ys 0)) =
    some (
      [ some (3, 4, true, true), some (3, 4, true, true), some (3, 4, true, true),
        none, some (3, 4, true, true), none,
        some (4, 4, true, true), none ],
      [ some (7, 3, 4, true, true), some (7, 3, 4, true, true), some (7, 3, 4, true, true),
        none, some (7, 3, 4, true, true), none,
        some (7, 4, 4, true, true), none ]) := by
  rfl

-- C9-3：46 段（47 顶点）离线行为 2（`noCapDepOffline? = some 3` vs `pullbackDep? = some 4`）
def ps_C9_b2_some : List Int :=
  [16, 15, 20, 15, 19, 9, 13, 10, 14, 10, 12, 3, 8, 6, 8, 0, 6, 3, 9, 0, 8, 4, 9, 5, 10, 9, 11, 10, 11, 10, 15, 13, 17, 16, 17, 16, 20, 18, 19, 15, 17, 14, 21, 18, 20, 19, 23]

def zig_C9_b2_some : Zigzag Int :=
  mkZigzag ps_C9_b2_some (by decide +kernel) (by decide +kernel)

def tower_C9_b2_some : LevelTower rCarryNine .firstSegment zig_C9_b2_some.toAltSeq :=
  mkTower2 rCarryNine zig_C9_b2_some.toAltSeq
    (mkCutChain 46 [0, 8, 11, 20, 27, 30, 39, 42] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (mkCutChain 46 [0, 27] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wit_C9_b2_some_canonical :
    ValidDecomp tower_C9_b2_some = true ∧ IsLocalCanonical tower_C9_b2_some = true := by
  decide +kernel

theorem wit_C9_b2_some_behavior :
    (level1Of tower_C9_b2_some).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      noCapDepOffline? ys 0 == some 3 &&
      pullbackDep? ys 0 == some 4 &&
      noCapDepOnline? ys 0 == some 4) = true := by
  decide +kernel

theorem wit_C9_b2_some_cands :
    (level1Of tower_C9_b2_some).map (fun ys => evalAllCandidatesOffline ys 0) =
    some [ some (3, 4, true, true), some (3, 4, true, true), some (3, 4, true, true),
           some (4, 4, false, false), some (4, 4, false, false), some (4, 4, false, false),
           some (4, 4, true, false), some (4, 4, true, false) ] := by
  rfl

-- C9-4：62 段（63 顶点）离线 `.viaThird` 严版行为 1（`k = 3 = z.stop`, `n = 6`）
def ps_C9_b1_strict_third : List Int :=
  [1, 0, 5, 1, 2, 1, 17, 13, 14, 10, 22, 17, 19, 17, 19, 18, 23, 19, 26, 22, 26, 19, 24, 23, 30, 25, 28, 25, 33, 31, 33, 32, 33, 26, 28, 25, 29, 17, 20, 17, 21, 15, 16, 8, 9, 7, 11, 2, 9, 5, 7, 4, 6, 5, 13, 8, 14, 13, 16, 8, 11, 3, 14]

def zig_C9_b1_strict_third : Zigzag Int :=
  mkZigzag ps_C9_b1_strict_third (by decide +kernel) (by decide +kernel)

def tower_C9_b1_strict_third : LevelTower rCarryNine .firstSegment zig_C9_b1_strict_third.toAltSeq :=
  mkTower2 rCarryNine zig_C9_b1_strict_third.toAltSeq
    (mkCutChain 62 [0, 6, 13, 21, 24, 33, 37, 41, 52, 62] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (mkCutChain 62 [0, 62] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wit_C9_b1_strict_third_canonical :
    ValidDecomp tower_C9_b1_strict_third = true ∧ IsLocalCanonical tower_C9_b1_strict_third = true := by
  decide +kernel

theorem wit_C9_b1_strict_third_behavior :
    (level1Of tower_C9_b1_strict_third).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (scanHitB? ys 0 false).any (fun h =>
        h.branch == .viaThird && h.hasExp && h.k == 3 && h.z.stop == 3 &&
        Center.CanSeedCenter ys 3 && firstSeedFrom ys 4 == some 6)) = true := by
  decide +kernel

theorem wit_C9_b1_strict_third_cands :
    (level1Of tower_C9_b1_strict_third).map (fun ys => evalAllCandidatesOffline ys 0) =
    some [ some (3, 3, true, false), some (3, 3, true, false), some (3, 3, true, false),
           some (3, 3, true, false), some (3, 3, true, false), some (3, 3, false, false),
           some (3, 3, true, false), some (3, 3, true, false) ] := by
  rfl

-- C9-5：44 段（45 顶点）离线 `.viaThird` 行为 3（异侧后枢）
def ps_C9_b3_third : List Int :=
  [16, 14, 16, 11, 19, 10, 12, 10, 14, 9, 16, 9, 14, 13, 29, 26, 27, 17, 19, 18, 19, 1, 6, 0, 14, 11, 15, 14, 25, 23, 26, 25, 36, 34, 37, 31, 32, 20, 21, 18, 19, 12, 18, 12, 18]

def zig_C9_b3_third : Zigzag Int :=
  mkZigzag ps_C9_b3_third (by decide +kernel) (by decide +kernel)

def tower_C9_b3_third : LevelTower rCarryNine .firstSegment zig_C9_b3_third.toAltSeq :=
  mkTower2 rCarryNine zig_C9_b3_third.toAltSeq
    (mkCutChain 44 [0, 8, 14, 17, 21, 24, 28, 32, 35, 39] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (mkCutChain 44 [0, 39] (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem wit_C9_b3_third_canonical :
    ValidDecomp tower_C9_b3_third = true ∧ IsLocalCanonical tower_C9_b3_third = true := by
  decide +kernel

theorem wit_C9_b3_third_behavior :
    (level1Of tower_C9_b3_third).any (fun ys =>
      firstSeedFrom ys 0 == some 0 &&
      (scanHitB? ys 0 false).any (fun h =>
        h.branch == .viaThird && h.hasExp &&
        !hasSameSideExpansionAfter ys h.z h.side h.k)) = true := by
  decide +kernel

theorem wit_C9_b3_third_cands :
    (level1Of tower_C9_b3_third).map (fun ys => evalAllCandidatesOffline ys 0) =
    some [ some (3, 4, true, false), some (3, 4, true, false), some (3, 4, true, false),
           some (3, 4, true, false), some (3, 4, true, false), some (3, 4, false, false),
           some (3, 4, false, false), some (3, 4, false, false) ] := by
  rfl

end Layer2CarryNine

end ChanExplore.NoCapUpper
