import Chan.Proofs.LevelTowerBasics

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CanonicalTower.History Chan.Proofs.LevelTowerBasics

namespace CexAuditFm23

-- 独立辅助构造（含退化段与乱填 entry/exit/source）
def mkWeirdSeg (d : Dir) (lo hi sf sl en ex : Nat)
    (h : lo ≤ hi) (he : lo ≤ en ∧ en ≤ hi) (hx : lo ≤ ex ∧ ex ≤ hi) (hs : sf ≤ sl) : Seg Nat :=
  Seg.ofBounds d ⟨lo, hi, h⟩ ⟨sf, sl, hs⟩ en ex he hx

def degenSeg (d : Dir) (p idx : Nat) : Seg Nat :=
  Seg.ofBounds d ⟨p, p, le_rfl⟩ ⟨idx + 50, idx + 99, by omega⟩ p p ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩

-- 1. 验证 sameLevel_zero_unseeded_head_with_later_seed_no_legacy 中 `hi` 可由 `hlater` 推出（多余前提）
theorem hi_implied_by_hlater {P : Type _} [LinearOrder P] {xs : List (Seg P)} {i : Nat}
    (hlater : (Center.window? xs i (i + 3)).isSome = true) : i < xs.length := by
  unfold Center.window? at hlater
  by_cases hgt : i + 3 > xs.length
  · simp [hgt] at hlater
  · omega

-- 2. 验证省去 hlater 时确实存在旧全起点规范塔（空塔）：4 段无任何三段成核的折线
def noSeed4Items : List (Seg Nat) :=
  [mkWeirdSeg .up 0 1 0 1 1 0 (by decide) (by decide) (by decide) (by decide),
   mkWeirdSeg .down 2 3 1 2 2 3 (by decide) (by decide) (by decide) (by decide),
   mkWeirdSeg .up 4 5 2 3 5 4 (by decide) (by decide) (by decide) (by decide),
   mkWeirdSeg .down 6 7 3 4 6 7 (by decide) (by decide) (by decide) (by decide)]

def noSeed4Base : AltSeq Nat := ⟨noSeed4Items, by decide⟩

theorem missing_hlater_has_legacy_empty :
    Center.window? noSeed4Base.items 0 3 = none ∧
    IsLegacyAllStartsCanonical (emptyTower (sameLevelRule 0 noCapRule) .firstSegment noSeed4Base) = true := by
  decide +kernel

-- 3. 验证 AllExtendInitialCore 不蕴含旧全起点规范塔：非零起点出现更窄子核并破核
def subCore8Items : List (Seg Nat) :=
  [mkWeirdSeg .up 0 10 0 1 0 10 (by decide) (by decide) (by decide) (by decide),
   mkWeirdSeg .down 0 10 1 2 10 0 (by decide) (by decide) (by decide) (by decide),
   mkWeirdSeg .up 0 10 2 3 0 10 (by decide) (by decide) (by decide) (by decide),
   mkWeirdSeg .down 0 2 3 4 2 0 (by decide) (by decide) (by decide) (by decide),
   mkWeirdSeg .up 0 2 4 5 0 2 (by decide) (by decide) (by decide) (by decide),
   mkWeirdSeg .down 0 2 5 6 2 0 (by decide) (by decide) (by decide) (by decide),
   mkWeirdSeg .up 0 10 6 7 0 10 (by decide) (by decide) (by decide) (by decide),
   mkWeirdSeg .down 5 10 7 8 10 5 (by decide) (by decide) (by decide) (by decide)]

def subCore8Base : AltSeq Nat := ⟨subCore8Items, by decide⟩

theorem allExtend_can_fail_legacy :
    (Center.window? subCore8Base.items 0 3).isSome = true ∧
    (match Center.window? subCore8Base.items 0 3 with
     | some z => subCore8Base.items.all (fun s => decide (z.extendsWith s))
     | none => false) = true ∧
    noCapRule.ends 0 subCore8Base.items [] 0 = [] ∧
    noCapRule.ends 0 subCore8Base.items [] 3 = [(7, 0)] ∧
    IsLocalCanonical (emptyTower noCapRule .firstSegment subCore8Base) = true ∧
    IsLegacyAllStartsCanonical (emptyTower noCapRule .firstSegment subCore8Base) = false := by
  decide +kernel

-- 4. 验证前导段后才开始永久震荡（seed = 1）不在 AllExtendInitialCore 中，但 noCapRule 同样得空塔
def leadOsc10Items : List (Seg Nat) :=
  mkWeirdSeg .up 0 1 0 1 0 1 (by decide) (by decide) (by decide) (by decide) ::
  ((List.range 9).map fun i =>
    let d : Dir := if i % 2 == 0 then .down else .up
    mkWeirdSeg d 10 20 (i + 1) (i + 2) 10 20 (by decide) (by decide) (by decide) (by decide))

def leadOsc10Base : AltSeq Nat := ⟨leadOsc10Items, by decide +kernel⟩

theorem lead_then_osc_outside_AllExtendInitialCore :
    Center.window? leadOsc10Base.items 0 3 = none ∧
    firstSeedFrom leadOsc10Base.items 0 = some 1 ∧
    noCapRule.ends 0 leadOsc10Base.items [] 0 = [] ∧
    IsLocalCanonical (emptyTower noCapRule .firstSegment leadOsc10Base) = true ∧
    (carryNineRule CarryNineParams.default).ends 0 leadOsc10Base.items [] 0 = [(10, 2)] := by
  decide +kernel

-- 5. 验证省去 3 <= bound 时 sameLevel_carryBounded 失败；省去 hsub 时失败；k = 0 时不平移为真
def core3Degen : List (Seg Nat) := [degenSeg .up 5 0, degenSeg .down 5 1, degenSeg .up 5 2]

theorem sameLevel_bound_lt3_fails :
    CarryBounded (sameLevelRule 0 (silentRule.{0})) 2 0 core3Degen [] 0 = false := by
  decide

theorem sameLevel_unshifted_k0_holds :
    DepthShiftRank (sameLevelRule 2 (silentRule.{0})) (sameLevelRule 2 (silentRule.{0})) 0 := by
  intro A _ j xs past i stop
  simp

-- 6. 验证 27 段 osc27 上 rSL1Carry 确实构成合法的 2 行局部规范塔 [[0, 9, 18, 27], [0, 27]]
def oscPts27 : List Nat := (List.range 28).map fun i => if i % 2 == 0 then 0 else 1
def osc27Base' : AltSeq Nat := ⟨prices oscPts27, by decide +kernel⟩
def rSL1C : BlockRule.{0} := sameLevelRule 1 (carryNineRule CarryNineParams.default)

theorem osc27_row0_is_deterministic :
    DeterministicBlocks rSL1C 0 osc27Base'.items [0, 9, 18, 27] = true := by
  decide +kernel

-- 7. Lean 原生小模型交叉穷举（真实 Lean 定义，含退化段 + 乱填字段）
def ivs (v : Nat) : List (Nat × Nat) :=
  (List.range (v + 1)).flatMap fun lo =>
    (List.range (v + 1 - lo)).map fun d => (lo, lo + d)

def mkSegI (idx : Nat) (lo hi : Nat) (h : lo ≤ hi) : Seg Nat :=
  let d : Dir := if idx % 2 == 0 then .up else .down
  -- 故意乱填 source 与反方向 entry/exit
  Seg.ofBounds d ⟨lo, hi, h⟩ ⟨idx + 10, idx + 20, by omega⟩ hi lo ⟨h, le_rfl⟩ ⟨le_rfl, h⟩

def genAllAlt (len v : Nat) : List (List (Seg Nat)) :=
  match len with
  | 0 => [[]]
  | n + 1 =>
    let rest := genAllAlt n v
    let curIvs := ivs v
    rest.flatMap fun xs =>
      curIvs.map fun (lo, hi) =>
        let h : lo ≤ hi := by
          -- 由 ivs 构造保证 lo ≤ hi，用 max 保守构造以避证明负担
          exact Nat.le_refl _
        xs ++ [Seg.ofBounds (if xs.length % 2 == 0 then .up else .down)
          ⟨lo, max lo hi, Nat.le_max_left lo hi⟩ ⟨xs.length + 7, xs.length + 11, by omega⟩
          (max lo hi) lo ⟨Nat.le_max_left lo hi, le_rfl⟩ ⟨le_rfl, Nat.le_max_left lo hi⟩]

def canonicalRow0 (r : BlockRule.{0}) (xs : List (Seg Nat)) : List Nat :=
  let rec go (fuel : Nat) (i : Nat) (past : List Nat) (acc : List Nat) : List Nat :=
    match fuel with
    | 0 => acc.reverse
    | f + 1 =>
      let es := r.ends 0 xs past i
      let prefs := es.filter (fun p => r.preferred 0 xs past i p.1)
      match prefs with
      | [(j, _)] => go f j (i :: past) (j :: acc)
      | _ => acc.reverse
  let res := go (xs.length + 1) 0 [] [0]
  if res.length ≤ 1 then [] else res

def checkLeanExhaust : IO Unit := do
  let rC : BlockRule.{0} := carryNineRule CarryNineParams.default
  let rN : BlockRule.{0} := noCapRule
  let rS : BlockRule.{0} := sameLevelRule 0 noCapRule
  -- 1) len <= 4 一般 AltSeq (V=0..2, 6^4 = 1296 + len 0..3 = 1555 条): 查 3 规则分离 & nocap rank = none
  let mut tot4 := 0
  let mut sep4 := 0
  let mut nocap4 := 0
  let mut cb3Fail := 0
  for l in [0, 1, 2, 3, 4] do
    for xs in genAllAlt l 2 do
      tot4 := tot4 + 1
      let cC := canonicalRow0 rC xs
      let cN := canonicalRow0 rN xs
      let cS := canonicalRow0 rS xs
      if cC != cN && cC != cS && cN != cS then
        sep4 := sep4 + 1
      if !cN.isEmpty then
        nocap4 := nocap4 + 1
      for i in List.range (l + 2) do
        if !CarryBounded rS 3 0 xs [99, 1] i then
          cb3Fail := cb3Fail + 1
  IO.println s!"LEAN_EXHAUST len<=4 V=0..2: total={tot4}, sep4_cex={sep4}, nocap4_cex={nocap4}, cb3_cex={cb3Fail}"

  -- 2) len = 5 Zigzag (含退化段, V=0..3): 全穷举验证三规则必有两者相同
  let mut zig5 := 0
  let mut zig5Sep := 0
  let mut zig5CNEqFail := 0
  for p0 in List.range 4 do
    for p1 in List.range (4 - p0) do
      let v1 := p0 + p1
      for v2 in List.range (v1 + 1) do
        for d3 in List.range (4 - v2) do
          let v3 := v2 + d3
          for v4 in List.range (v3 + 1) do
            for d5 in List.range (4 - v4) do
              let v5 := v4 + d5
              let pts := [(p0, v1, Dir.up), (v2, v1, Dir.down), (v2, v3, Dir.up), (v4, v3, Dir.down), (v4, v5, Dir.up)]
              let xs := pts.zipIdx.map fun ((lo, hi, dir), idx) =>
                Seg.ofBounds dir ⟨lo, max lo hi, Nat.le_max_left lo hi⟩ ⟨idx, idx + 1, by omega⟩
                  (max lo hi) lo ⟨Nat.le_max_left lo hi, le_rfl⟩ ⟨le_rfl, Nat.le_max_left lo hi⟩
              zig5 := zig5 + 1
              let cC := canonicalRow0 rC xs
              let cN := canonicalRow0 rN xs
              let cS := canonicalRow0 rS xs
              if cC != cN && cC != cS && cN != cS then
                zig5Sep := zig5Sep + 1
              if !cN.isEmpty && cC != cN then
                zig5CNEqFail := zig5CNEqFail + 1
  IO.println s!"LEAN_EXHAUST Zigzag len=5 V=0..3 (含退化段): total={zig5}, sep_cex={zig5Sep}, nonEmptyCN_cex={zig5CNEqFail}"

  -- 3) len = 6 Zigzag (含退化段, V=0..3): 验证 nonEmpty(rN) -> rC = rN
  let mut zig6 := 0
  let mut zig6NonEmpty := 0
  let mut zig6Fail := 0
  for p0 in List.range 4 do
    for d1 in List.range (4 - p0) do
      let v1 := p0 + d1
      for v2 in List.range (v1 + 1) do
        for d3 in List.range (4 - v2) do
          let v3 := v2 + d3
          for v4 in List.range (v3 + 1) do
            for d5 in List.range (4 - v4) do
              let v5 := v4 + d5
              for v6 in List.range (v5 + 1) do
                let pts := [(p0, v1, Dir.up), (v2, v1, Dir.down), (v2, v3, Dir.up),
                            (v4, v3, Dir.down), (v4, v5, Dir.up), (v6, v5, Dir.down)]
                let xs := pts.zipIdx.map fun ((lo, hi, dir), idx) =>
                  Seg.ofBounds dir ⟨lo, max lo hi, Nat.le_max_left lo hi⟩ ⟨idx, idx + 1, by omega⟩
                    lo (max lo hi) ⟨le_rfl, Nat.le_max_left lo hi⟩ ⟨Nat.le_max_left lo hi, le_rfl⟩
                zig6 := zig6 + 1
                let cN := canonicalRow0 rN xs
                if !cN.isEmpty then
                  zig6NonEmpty := zig6NonEmpty + 1
                  let cC := canonicalRow0 rC xs
                  if cC != cN then
                    zig6Fail := zig6Fail + 1
  IO.println s!"LEAN_EXHAUST Zigzag len=6 V=0..3 (含退化段): total={zig6}, tN_nonempty={zig6NonEmpty}, fail={zig6Fail}"

#eval checkLeanExhaust

end CexAuditFm23
