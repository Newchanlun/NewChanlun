module

public import ChanLab.Proved.Signal.Certifier
public import Chan.Proofs.CanonicalTowerExistence

/-!
# 跨块一买代理与二买强弱分级

主线 `firstPoint` 要求单块内出现两个依次分离中枢且末枢早于块尾。在 `noCapRule`、`sameLevelRule 0`
以及 `R := carryNineRule CarryNineParams.default` 的 `.maxExt` 认证器下该定义恒假。
本文件在研究库中定义相邻完成块口径的跨块一买代理 `crossBlockFirstBuy` 与对应二买强弱分级
`crossBlockSecondStrength?`，并给出前缀稳定性定理与猜想 11(a)、11(b) 的最小核验判例。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Path Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower
open ChanLab.Tower

universe u

@[expose] public section

/-- 跨块一买代理详情（给定已认证的分解 `d` 与力度判据 `judge`）：
1. 存在相邻两已完成块 `(b1, b2)` 且 `b2.stop = cut`；
2. 前块末枢 `z1` 与末块首枢 `z2` 满足教义外缘严格下移 `gapDown z1.zZone.hull z2.zZone.hull`；
3. 末块离开段 `leaveIdx = cut - 1` 满足 `z2.start + 3 ≤ leaveIdx`、`leave.dir = .down`
   与 `firstExit z2 .down leave.exit`；
4. 存在连接段下标 `connIdx ∈ [max (z1.start + 3) (z1.stop - 1), z2.start)`，
   满足 `conn.dir = .down` 且 `judge d z2 connIdx leaveIdx = true`。 -/
def crossBlockFirstBuyDetail? {P : Type u} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) :
    Option (Center P × Center P × Nat × Nat) :=
  if cut < 1 then none else
  let blocks := d.ledger.completed
  match (blocks.zip blocks.tail).find? fun p => p.2.stop == cut with
  | none => none
  | some (b1, b2) =>
    match b1.centers.getLast?, b2.centers.head? with
    | some z1, some z2 =>
      if !(decide (gapDown z1.zZone.hull z2.zZone.hull)) then none else
      let leaveIdx := cut - 1
      let connLo := max (z1.start + 3) (z1.stop - 1)
      if leaveIdx < z2.start + 3 || !(connLo < z2.start) then none else
      match d.steps[leaveIdx]? with
      | none => none
      | some leave =>
        if !(leave.dir == .down && firstExit z2 .down leave.exit) then none else
        match ((List.range (z2.start - connLo)).map (connLo + ·)).find? fun i =>
            match d.steps[i]? with
            | some conn => conn.dir == .down && judge d z2 i leaveIdx
            | none => false with
        | none => none
        | some connIdx => some (z1, z2, connIdx, leaveIdx)
    | _, _ => none

/-- 跨块一买代理的布尔投影。 -/
def crossBlockFirstBuy {P : Type u} [LinearOrder P]
    (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) : Bool :=
  (crossBlockFirstBuyDetail? d judge cut).isSome

/-- 跨块二买强弱分级（与主线 `secondStrength?` 逐字对齐，仅把一买锚换为 `crossBlockFirstBuyDetail?`）：
在观察起点为 `cut - 2` 的分解 `dOrg` 上要求 `phaseAt dOrg cut = some .transition`，
反弹段 `cut - 2` 向上、回试段 `cut - 1` 向下，按回试段底边相对下跌末枢核上沿与一买价分级。 -/
def crossBlockSecondStrength? {P : Type u} [LinearOrder P]
    (d0 : Decomposition P) (judge : StrengthJudge P) (cut : Nat) : Option SecondStrength :=
  if cut < 3 then none else
  match crossBlockFirstBuyDetail? d0 judge (cut - 2), withOrigin? d0 (cut - 2) with
  | some (_, z2, _, _), some dOrg =>
    if phaseAt dOrg cut != some .transition then none else
    match dOrg.steps[cut - 2]?, dOrg.steps[cut - 1]?,
          dOrg.prices? (cut - 3), dOrg.prices? (cut - 1) with
    | some rebound, some test, some (_, firstPrice), some (_, secondPrice) =>
      if rebound.dir != .up || test.dir != .down then none
      else if ahead .up (edge .down test.range) (edge .up z2.core) then some .strongest
      else if ahead .up secondPrice firstPrice then some .intermediate
      else some .weak
    | _, _, _, _ => none
  | _, _ => none

/-- 9 段最小跨块一买基线折线：`[20, 24, 21, 25, 10, 15, 8, 12, 4, 7]`，
`R` 规范切点行 `[0, 4, 8]`，切点 `8` 成立跨块一买，一买价 `p1 = 4`，末枢核 `[10, 12]`、教义外缘 `[8, 15]`。 -/
def cbFirstBuyBase9 : Zigzag Nat :=
  ⟨⟨prices [20, 24, 21, 25, 10, 15, 8, 12, 4, 7], by decide +kernel⟩, by decide +kernel⟩

/-- 10 段「跌破但未撤销」见证：在 `cbFirstBuyBase9` 后追加向下段 `(7, 0)`，严格跌破一买价 `4`，
但规范切点行仍为 `[0, 4, 8]`，切点 `8` 的跨块一买保持为真。 -/
def cbBreakNoRev10 : Zigzag Nat :=
  ⟨⟨prices [20, 24, 21, 25, 10, 15, 8, 12, 4, 7, 0], by decide +kernel⟩, by decide +kernel⟩

/-- 11 段「未跌破却被撤销」见证：在 `cbFirstBuyBase9` 后追加 `(7, 5)` 与 `(5, 16)`，
所有新增端点均不低于一买价 `4`，却触发途径二扩张将切点行改写为 `[0, 4, 11]`，撤销切点 `8` 的一买。 -/
def cbRevNoBreak11 : Zigzag Nat :=
  ⟨⟨prices [20, 24, 21, 25, 10, 15, 8, 12, 4, 7, 5, 16], by decide +kernel⟩, by decide +kernel⟩

/-- 11 段「未回中枢先在下方成枢」见证：在 `cbFirstBuyBase9` 后追加 `(7, 5)` 与 `(5, 7)`，
不跌破一买价 `4`、一买未撤销，于 `[8, 11)` 形成首个后续同级中枢，其前无任何段触及 `[ZD, ZG] = [10, 12]`
甚至 `[DD, GG] = [8, 15]`。 -/
def cbNoReturn11 : Zigzag Nat :=
  ⟨⟨prices [20, 24, 21, 25, 10, 15, 8, 12, 4, 7, 5, 7], by decide +kernel⟩, by decide +kernel⟩

/-- 跨块一买前缀局部性：在幅度代理 `ampStrengthNat` 下，若两份深度 0 分解在 `cut` 之前段表一致，
且查到结束于 `cut` 的相邻块对相同（同一对 `(z1, z2)`），则两者在 `cut` 处的跨块一买判定一致。 -/
theorem crossBlockFirstBuy_eq_of_prefix_blocks
    (d1 d2 : Decomposition Nat) (cut : Nat)
    (hsteps : ∀ i, i < cut → d1.steps[i]? = d2.steps[i]?)
    (hpair : ((d1.ledger.completed.zip d1.ledger.completed.tail).find? (fun p => p.2.stop == cut)).map
        (fun p => (p.1.centers.getLast?, p.2.centers.head?)) =
      ((d2.ledger.completed.zip d2.ledger.completed.tail).find? (fun p => p.2.stop == cut)).map
        (fun p => (p.1.centers.getLast?, p.2.centers.head?))) :
    crossBlockFirstBuy d1 ampStrengthNat cut = crossBlockFirstBuy d2 ampStrengthNat cut := by
  unfold crossBlockFirstBuy crossBlockFirstBuyDetail?
  by_cases hlt : cut < 1
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    cases hf1 : (d1.ledger.completed.zip d1.ledger.completed.tail).find? (fun p => p.2.stop == cut) with
    | none =>
      cases hf2 : (d2.ledger.completed.zip d2.ledger.completed.tail).find? (fun p => p.2.stop == cut) with
      | none => rfl
      | some p2 => simp [hf1, hf2] at hpair
    | some p1 =>
      cases hf2 : (d2.ledger.completed.zip d2.ledger.completed.tail).find? (fun p => p.2.stop == cut) with
      | none => simp [hf1, hf2] at hpair
      | some p2 =>
        rcases p1 with ⟨b1, b2⟩
        rcases p2 with ⟨b1', b2'⟩
        simp only [hf1, hf2, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpair
        obtain ⟨hlast, hhead⟩ := hpair
        dsimp only
        rw [hlast, hhead]
        cases hz1 : b1'.centers.getLast? with
        | none => rfl
        | some z1 =>
          cases hz2 : b2'.centers.head? with
          | none => rfl
          | some z2 =>
            dsimp only
            by_cases hgap : gapDown z1.zZone.hull z2.zZone.hull
            · simp only [hgap, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              by_cases hord : cut - 1 < z2.start + 3 || !(max (z1.start + 3) (z1.stop - 1) < z2.start)
              · simp only [hord, ↓reduceIte]
              · simp only [hord, Bool.false_eq_true, ↓reduceIte]
                have hleave_eq : d1.steps[cut - 1]? = d2.steps[cut - 1]? := hsteps (cut - 1) (by omega)
                rw [hleave_eq]
                cases hlv : d2.steps[cut - 1]? with
                | none => rfl
                | some leave =>
                  dsimp only
                  by_cases hok : leave.dir == .down && firstExit z2 .down leave.exit
                  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    have hpt : ∀ i ∈ (List.range (z2.start - max (z1.start + 3) (z1.stop - 1))).map
                          (max (z1.start + 3) (z1.stop - 1) + ·),
                        i < cut := by
                      intro i hi
                      simp only [List.mem_map, List.mem_range] at hi
                      obtain ⟨k, hk, rfl⟩ := hi
                      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                        decide_eq_false_iff_not, not_or, not_lt] at hord
                      omega
                    split
                    · rename_i h1
                      split
                      · rfl
                      · rename_i c h2
                        exfalso
                        have hmem := List.mem_of_find?_eq_some h2
                        have htrue := List.find?_some h2
                        have hfalse := List.find?_eq_none.mp h1 c hmem
                        have hsc := hsteps c (hpt c hmem)
                        rw [hsc] at hfalse
                        cases hconn : d2.steps[c]? with
                        | none => rw [hconn] at htrue; cases htrue
                        | some conn =>
                          rw [hconn] at htrue hfalse
                          unfold ampStrengthNat at htrue hfalse
                          rw [hsc, hleave_eq] at hfalse
                          rw [htrue] at hfalse; exact hfalse rfl
                    · rename_i c h1
                      split
                      · rename_i h2
                        exfalso
                        have hmem := List.mem_of_find?_eq_some h1
                        have htrue := List.find?_some h1
                        have hfalse := List.find?_eq_none.mp h2 c hmem
                        have hsc := hsteps c (hpt c hmem)
                        rw [hsc] at htrue
                        cases hconn : d2.steps[c]? with
                        | none => rw [hconn] at htrue; cases htrue
                        | some conn =>
                          rw [hconn] at htrue hfalse
                          unfold ampStrengthNat at htrue hfalse
                          rw [hsc, hleave_eq] at htrue
                          rw [htrue] at hfalse; exact hfalse rfl
                      · rfl
                  · simp [hok]
            · simp [hgap]

/-- 内核判例：9 段折线 `cbFirstBuyBase9` 在 `R` 的 `.maxExt` 认证器下于切点 `8` 成立跨块一买，
一买价 `4`，末枢核 `[10, 12]`，教义外缘 `[8, 15]`。 -/
theorem crossBlockFirstBuy_witness9_ok :
    (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 cbFirstBuyBase9.toAltSeq.items with
    | some d =>
      decide (d.marks = [0, 4, 8]) &&
      crossBlockFirstBuy d ampStrengthNat 8 &&
      decide (d.prices? 7 = some (12, 4)) &&
      match crossBlockFirstBuyDetail? d ampStrengthNat 8 with
      | some (_, z2, _, _) =>
        decide (z2.core.lo = 10 ∧ z2.core.hi = 12 ∧ z2.zZone.hull.lo = 8 ∧ z2.zZone.hull.hi = 15)
      | none => false
    | none => false) = true := by
  decide +kernel

/-- 内核判例（11a 跌破未撤销）：`cbBreakNoRev10` 是 `cbFirstBuyBase9` 的延长，第 10 段低点 `0 < 4`
严格跌破一买价，但切点 `8` 的跨块一买未被撤销。 -/
theorem crossBlockFirstBuy_break_no_revoke_witness :
    cbBreakNoRev10.toAltSeq.items.take cbFirstBuyBase9.toAltSeq.items.length = cbFirstBuyBase9.toAltSeq.items ∧
    (∃ i, cbFirstBuyBase9.toAltSeq.items.length ≤ i ∧
      (cbBreakNoRev10.toAltSeq.items[i]?).any (fun s => decide (s.range.lo < 4)) = true) ∧
    (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 cbFirstBuyBase9.toAltSeq.items,
           decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 cbBreakNoRev10.toAltSeq.items with
    | some d0, some d1 =>
      crossBlockFirstBuy d0 ampStrengthNat 8 && crossBlockFirstBuy d1 ampStrengthNat 8
    | _, _ => false) = true := by
  refine ⟨by decide +kernel, ⟨9, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

/-- 内核判例（11a 撤销未跌破）：`cbRevNoBreak11` 是 `cbFirstBuyBase9` 的延长，新增各段端点均 `≥ 4`
从未跌破一买价，但切点行改写为 `[0, 4, 11]`，切点 `8` 的跨块一买被撤销。 -/
theorem crossBlockFirstBuy_revoke_no_break_witness :
    cbRevNoBreak11.toAltSeq.items.take cbFirstBuyBase9.toAltSeq.items.length = cbFirstBuyBase9.toAltSeq.items ∧
    (∀ i, cbFirstBuyBase9.toAltSeq.items.length ≤ i →
      (cbRevNoBreak11.toAltSeq.items[i]?).all (fun s => decide (4 ≤ s.range.lo)) = true) ∧
    (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 cbFirstBuyBase9.toAltSeq.items,
           decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 cbRevNoBreak11.toAltSeq.items with
    | some d0, some d1 =>
      crossBlockFirstBuy d0 ampStrengthNat 8 &&
      decide (d1.marks = [0, 4, 11]) &&
      !crossBlockFirstBuy d1 ampStrengthNat 8
    | _, _ => false) = true := by
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  intro i hi
  have hlen : cbFirstBuyBase9.toAltSeq.items.length = 9 := by decide +kernel
  have hlen11 : cbRevNoBreak11.toAltSeq.items.length = 11 := by decide +kernel
  by_cases h1 : i = 9
  · subst h1; decide +kernel
  · by_cases h2 : i = 10
    · subst h2; decide +kernel
    · have hge : cbRevNoBreak11.toAltSeq.items.length ≤ i := by omega
      simp [List.getElem?_eq_none hge]

/-- 内核判例（11b 未回中枢先成枢）：`cbNoReturn11` 上切点 `8` 成立跨块一买（`p1 = 4`），
其后各段均未跌破 `4`，在 `[8, 11)` 形成首个后续同级中枢，且该中枢成核前无任何段触及下跌末枢
`[ZD, ZG] = [10, 12]` 甚至教义外缘 `[DD, GG] = [8, 15]`。 -/
theorem crossBlockFirstBuy_no_return_before_next_center_witness :
    (match decompAtDepth0? .maxExt (carryNineRule CarryNineParams.default) 0 cbNoReturn11.toAltSeq.items with
    | some d =>
      decide ((d.prices? 7).map Prod.snd = some 4) &&
      match crossBlockFirstBuyDetail? d ampStrengthNat 8,
            d.ledger.centers.find? (fun c => 8 ≤ c.start) with
      | some (_, z2, _, _), some zNew =>
        decide (zNew.start = 8) &&
        (List.range (zNew.start + 3 - 8)).all (fun k =>
          match d.steps[8 + k]? with
          | some s => decide (4 ≤ s.range.lo ∧ ¬ overlaps z2.core s.range ∧ ¬ overlaps z2.zZone.hull s.range)
          | none => false)
      | _, _ => false
    | none => false) = true := by
  decide +kernel

end

end ChanLab.Signal
