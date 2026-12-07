module

public import Chan.Proofs.DirectionReadersStructure

/-!
# 方向读取的跨读点互斥与塔接缝耦合定理（#2555，Refs #2570）

本模块收纳票 #2555 研究稿 `Consistency.lean` 中的八条一般性定理：

1. **相位与买卖侧互斥**（不依赖塔提取，对任意分解与对应读取器成立）：
   - `Chan.Proofs.DirectionReadersCoupling.firstPoint_oscillation_disjoint`：
     同一切点不可能同时使一类点与震荡点为真；
   - `Chan.Proofs.DirectionReadersCoupling.oscillation_buy_sell_disjoint`：
     单一触边读取器下，同一切点不可能同时为震荡买点与震荡卖点；
   - `Chan.Proofs.DirectionReadersCoupling.firstPoint_buy_sell_disjoint`：
     同一组离开与连接读取器及力度判定下，同一切点不可能同时为一买与一卖。
2. **塔接缝耦合**（均以正深度 `n + 1` 经 `Chan.Defs.Signal.Decomposition.ofTowerStage?` 成功提取分解为前提；
   索引式要求后继存在，切点式另有 `0 < cut < d.steps.length`）：
   - `Chan.Proofs.DirectionReadersCoupling.tower_even_next_open_eq`：
     若段 `i` 起收不同且 `i + 1 < d.steps.length`，则后继段 `i + 1` 起笔与段 `i` 起笔同向；
   - `Chan.Proofs.DirectionReadersCoupling.oscillation_open_blocks_confirmation_on_even`：
     触边块起收不同且有后继段时，在线起笔震荡点为真推出即时后继起笔方向门
     `(d.steps[cut]?).any (fun s => s.dir == side)` 为 `false`（从而该切点上现行确认版
     `Chan.Defs.Signal.isConfirmedOscillationBuy` 或 `Chan.Defs.Signal.isConfirmedOscillationSell` 为 `false`；
     本定理固定当前塔、切点与后继起笔门，不对改读后继或走势延拓作断言，
     改读后继可恢复确认的 23 段规范塔见证见 `ChanTest.Fm2555CouplingWitnesses.osc_next_restore_23segs`）；
   - `Chan.Proofs.DirectionReadersCoupling.oscillation_close_guarantees_confirmation`：
     触边改读收笔且存在后继段时，在线为真即自动使即时后继起笔方向门为 `true`（代价是该门不再独立筛选）；
   - `Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_open_blocks_rebound_on_even`：
     离开块起收不同且存在后继段时，离开段改读起笔的一类点为真会令后继反弹段的起笔方向门为 `false`；
   - `Chan.Proofs.DirectionReadersCoupling.firstPoint_leave_close_guarantees_rebound`：
     离开段按既有裁定（#2320 裁定四）读收笔且存在后继段时，一类点为真自动保证后继反弹段起笔方向门为 `true`
     （仅断言该方向门，不保证整套 `secondStrength?` 成立）。
-/

@[expose] public section

namespace Chan.Proofs.DirectionReadersCoupling

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.DirectionReadersDefs Chan.Proofs.DirectionReadersStructure

universe u

section Disjointness

variable {P : Type u} [LinearOrder P]

/-- 来源研究稿 `Research2555/Consistency.lean`（`firstPoint_oscillation_disjoint`）。
同一切点不可能同时为一类点与中枢震荡点（对任意读取器成立）。 -/
theorem firstPoint_oscillation_disjoint
    (rL rC rT : DirReader P) (d : Decomposition P) (judge : StrengthJudge P)
    (s1 s2 : Dir) (cut : Nat)
    (hf : firstPointWith rL rC d judge s1 cut = true) :
    oscillationPointWith rT d s2 cut = false := by
  unfold firstPointWith at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  unfold oscillationPointWith
  rw [hf.1.2]
  simp

/-- 来源研究稿 `Research2555/Consistency.lean`（`oscillation_buy_sell_disjoint`）。
单一触边段读取器下，同一切点不可能同时为震荡买点与震荡卖点。 -/
theorem oscillation_buy_sell_disjoint
    (rT : DirReader P) (d : Decomposition P) (cut : Nat)
    (hbuy : oscillationPointWith rT d .up cut = true) :
    oscillationPointWith rT d .down cut = false := by
  unfold oscillationPointWith at hbuy ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbuy
  cases hr : d.recent d.origin cut with
  | none => simp [hr] at hbuy
  | some z =>
    cases ha : d.steps[cut - 1]? with
    | none => simp [hr, ha] at hbuy
    | some a =>
      cases hp : d.prices? (cut - 1) with
      | none => simp [hr, ha, hp] at hbuy
      | some pr =>
        simp only [hr, ha, hp, Bool.and_eq_true, decide_eq_true_eq] at hbuy ⊢
        have hdir : rT d (cut - 1) = some .down := hbuy.2.1.1
        rw [hdir]
        simp [Dir.flip]

/-- 来源研究稿 `Research2555/Consistency.lean`（`firstPoint_buy_sell_disjoint`）。
同一组离开与连接读取器及力度判定下，同一切点不可能同时为一买与一卖。 -/
theorem firstPoint_buy_sell_disjoint
    (rL rC : DirReader P) (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat)
    (hbuy : firstPointWith rL rC d judge .up cut = true) :
    firstPointWith rL rC d judge .down cut = false := by
  unfold firstPointWith at hbuy ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbuy
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hbuy.2
  cases hcs : b.centers.reverse with
  | nil => simp [hcs] at hb
  | cons z rest =>
    cases rest with
    | nil => simp [hcs] at hb
    | cons prev tail =>
      cases hrl : rL d (cut - 1) with
      | none => simp [hcs, hrl] at hb
      | some closing =>
        cases hp : d.prices? (cut - 1) with
        | none => simp [hcs, hrl, hp] at hb
        | some pr =>
          simp only [hcs, hrl, hp, Bool.and_eq_true, decide_eq_true_eq] at hb
          have hcl : closing = .down := hb.2.1.1.2.2
          dsimp only
          rw [hcl, Bool.and_eq_false_iff]
          right
          rw [List.any_eq_false]
          intro b' _
          cases b'.centers.reverse with
          | nil => simp
          | cons z' rest' =>
            cases rest' with
            | nil => simp
            | cons prev' tail' =>
              simp [Dir.flip]

end Disjointness

section SeamCoupling

variable {P : Type u} [LinearOrder P]

/-- 来源研究稿 `Research2555/Consistency.lean`（`tower_even_next_open_eq`）。
深度 `n + 1` 经塔提取的分解上，若段 `i` 与段 `i + 1` 均在界内，且段 `i` 起收不同
（`readOpen d i ≠ readClose d i`），则相邻后继段起笔与本段起笔同向（`readOpen d (i + 1) = readOpen d i`）。 -/
theorem tower_even_next_open_eq {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) (n : Nat) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t (n + 1) cert = some d)
    {i : Nat} (hi1 : i + 1 < d.steps.length)
    (hne : readOpen d i ≠ readClose d i) :
    readOpen d (i + 1) = readOpen d i := by
  have hseam := tower_seam_alternates t n cert d hext hi1
  have hi : i < d.steps.length := by omega
  have ho : readOpen d i = some (d.steps[i]'hi).dir := by
    simp [readOpen, List.getElem?_eq_getElem hi]
  have ho1 : readOpen d (i + 1) = some (d.steps[i + 1]'hi1).dir := by
    simp [readOpen, List.getElem?_eq_getElem hi1]
  rw [ho1] at hseam
  simp only [Option.map_some] at hseam
  rw [ho, hseam] at hne
  rw [ho1, ho]
  cases h0 : (d.steps[i]'hi).dir <;> cases h1 : (d.steps[i + 1]'hi1).dir <;> simp_all [Dir.flip]

/-- 来源研究稿 `Research2555/Consistency.lean`（`oscillation_open_blocks_confirmation_on_even`）。
在正深度 `n + 1` 经塔提取的分解上，若 `0 < cut < d.steps.length`、触边段 `cut - 1` 起收不同
（偶数块），且在线起笔震荡点 `oscillationPoint_open d side cut = true`，
则即时后继段起笔方向门 `(d.steps[cut]?).any (fun s => s.dir == side)` 必为 `false`
（从而固定该塔、切点与后继起笔门时，主干确认版震荡点为 `false`）。
该矛盾可从触边段或后继段任一头消除，原文未定，并列登记。 -/
theorem oscillation_open_blocks_confirmation_on_even {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) (n : Nat) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t (n + 1) cert = some d)
    {side : Dir} {cut : Nat} (hpos : 0 < cut) (hcut : cut < d.steps.length)
    (hne : readOpen d (cut - 1) ≠ readClose d (cut - 1))
    (hosc : oscillationPoint_open d side cut = true) :
    (d.steps[cut]?).any (fun s => s.dir == side) = false := by
  have hi1 : (cut - 1) + 1 < d.steps.length := by omega
  have hnext := tower_even_next_open_eq t n cert d hext hi1 hne
  have hidx : (cut - 1) + 1 = cut := by omega
  rw [hidx] at hnext
  unfold oscillationPoint_open oscillationPointWith at hosc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hosc
  cases hr : d.recent d.origin cut with
  | none => simp [hr] at hosc
  | some z =>
    cases ha : d.steps[cut - 1]? with
    | none => simp [hr, ha] at hosc
    | some a =>
      cases hp : d.prices? (cut - 1) with
      | none => simp [hr, ha, hp] at hosc
      | some pr =>
        simp only [hr, ha, hp, Bool.and_eq_true, decide_eq_true_eq] at hosc
        have hdir : readOpen d (cut - 1) = some side.flip := hosc.2.1.1
        rw [hdir] at hnext
        unfold readOpen at hnext
        rw [List.getElem?_eq_getElem hcut] at hnext ⊢
        simp only [Option.map_some, Option.some.injEq] at hnext
        simp only [Option.any_some, hnext]
        cases side <;> rfl

/-- 来源研究稿 `Research2555/Consistency.lean`（`oscillation_close_guarantees_confirmation`）。
在正深度 `n + 1` 经塔提取的分解上，若 `0 < cut < d.steps.length` 且 `oscillationPoint_close d side cut = true`，
则由塔接缝交替律，即时后继段起笔方向门 `(d.steps[cut]?).any (fun s => s.dir == side)` 自动为 `true`
（该方向门在有后继时不再提供独立筛选）。 -/
theorem oscillation_close_guarantees_confirmation {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) (n : Nat) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t (n + 1) cert = some d)
    {side : Dir} {cut : Nat} (hpos : 0 < cut) (hcut : cut < d.steps.length)
    (hosc : oscillationPoint_close d side cut = true) :
    (d.steps[cut]?).any (fun s => s.dir == side) = true := by
  have hi1 : (cut - 1) + 1 < d.steps.length := by omega
  have hseam := tower_seam_alternates t n cert d hext hi1
  have hidx : (cut - 1) + 1 = cut := by omega
  rw [hidx] at hseam
  unfold oscillationPoint_close oscillationPointWith at hosc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hosc
  cases hr : d.recent d.origin cut with
  | none => simp [hr] at hosc
  | some z =>
    cases ha : d.steps[cut - 1]? with
    | none => simp [hr, ha] at hosc
    | some a =>
      cases hp : d.prices? (cut - 1) with
      | none => simp [hr, ha, hp] at hosc
      | some pr =>
        simp only [hr, ha, hp, Bool.and_eq_true, decide_eq_true_eq] at hosc
        have hdir : readClose d (cut - 1) = some side.flip := hosc.2.1.1
        rw [hdir] at hseam
        unfold readOpen at hseam
        rw [List.getElem?_eq_getElem hcut] at hseam ⊢
        simp only [Option.map_some, Option.some.injEq] at hseam
        have hdir_eq : (d.steps[cut]'hcut).dir = side := by
          cases h : (d.steps[cut]'hcut).dir <;> cases side <;> simp_all [Dir.flip]
        simp only [Option.any_some, beq_iff_eq]
        exact hdir_eq

/-- 来源研究稿 `Research2555/Consistency.lean`（`firstPoint_leave_open_blocks_rebound_on_even`）。
在正深度 `n + 1` 经塔提取的分解上，若 `0 < cut < d.steps.length`、离开段 `cut - 1` 起收不同
（偶数块），且离开段改读起笔的 `firstPointWith readOpen rC d judge side cut = true`，
则即时后继反弹段的起笔方向门 `(d.steps[cut]?).any (fun s => s.dir == side)` 为 `false`。 -/
theorem firstPoint_leave_open_blocks_rebound_on_even {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) (n : Nat) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t (n + 1) cert = some d)
    (rC : DirReader P) (judge : StrengthJudge P)
    {side : Dir} {cut : Nat} (hpos : 0 < cut) (hcut : cut < d.steps.length)
    (hne : readOpen d (cut - 1) ≠ readClose d (cut - 1))
    (hf : firstPointWith readOpen rC d judge side cut = true) :
    (d.steps[cut]?).any (fun s => s.dir == side) = false := by
  have hi1 : (cut - 1) + 1 < d.steps.length := by omega
  have hnext := tower_even_next_open_eq t n cert d hext hi1 hne
  have hidx : (cut - 1) + 1 = cut := by omega
  rw [hidx] at hnext
  unfold firstPointWith at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hf.2
  cases hcs : b.centers.reverse with
  | nil => simp [hcs] at hb
  | cons z rest =>
    cases rest with
    | nil => simp [hcs] at hb
    | cons prev tail =>
      cases hro : readOpen d (cut - 1) with
      | none => simp [hcs, hro] at hb
      | some closing =>
        cases hp : d.prices? (cut - 1) with
        | none => simp [hcs, hro, hp] at hb
        | some pr =>
          simp only [hcs, hro, hp, Bool.and_eq_true, decide_eq_true_eq] at hb
          have hcl : closing = side.flip := hb.2.1.1.2.2
          rw [hro, hcl] at hnext
          unfold readOpen at hnext
          rw [List.getElem?_eq_getElem hcut] at hnext ⊢
          simp only [Option.map_some, Option.some.injEq] at hnext
          simp only [Option.any_some, hnext]
          cases side <;> rfl

/-- 来源研究稿 `Research2555/Consistency.lean`（`firstPoint_leave_close_guarantees_rebound`）。
在正深度 `n + 1` 经塔提取的分解上，若 `0 < cut < d.steps.length` 且离开段按现行收笔读法的
`firstPointWith readClose rC d judge side cut = true`，则后继反弹段的起笔方向门
`(d.steps[cut]?).any (fun s => s.dir == side)` 自动为 `true`（不保证整套 `secondStrength?` 成立）。 -/
theorem firstPoint_leave_close_guarantees_rebound {r : BlockRule.{u}} {base : AltSeq P}
    (t : LevelTower r .firstSegment base) (n : Nat) (cert) (d : Decomposition P)
    (hext : Decomposition.ofTowerStage? t (n + 1) cert = some d)
    (rC : DirReader P) (judge : StrengthJudge P)
    {side : Dir} {cut : Nat} (hpos : 0 < cut) (hcut : cut < d.steps.length)
    (hf : firstPointWith readClose rC d judge side cut = true) :
    (d.steps[cut]?).any (fun s => s.dir == side) = true := by
  have hi1 : (cut - 1) + 1 < d.steps.length := by omega
  have hseam := tower_seam_alternates t n cert d hext hi1
  have hidx : (cut - 1) + 1 = cut := by omega
  rw [hidx] at hseam
  unfold firstPointWith at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hf.2
  cases hcs : b.centers.reverse with
  | nil => simp [hcs] at hb
  | cons z rest =>
    cases rest with
    | nil => simp [hcs] at hb
    | cons prev tail =>
      cases hrc : readClose d (cut - 1) with
      | none => simp [hcs, hrc] at hb
      | some closing =>
        cases hp : d.prices? (cut - 1) with
        | none => simp [hcs, hrc, hp] at hb
        | some pr =>
          simp only [hcs, hrc, hp, Bool.and_eq_true, decide_eq_true_eq] at hb
          have hcl : closing = side.flip := hb.2.1.1.2.2
          rw [hrc, hcl] at hseam
          unfold readOpen at hseam
          rw [List.getElem?_eq_getElem hcut] at hseam ⊢
          simp only [Option.map_some, Option.some.injEq] at hseam
          have hdir_eq : (d.steps[cut]'hcut).dir = side := by
            cases h : (d.steps[cut]'hcut).dir <;> cases side <;> simp_all [Dir.flip]
          simp only [Option.any_some, beq_iff_eq]
          exact hdir_eq

end SeamCoupling

end Chan.Proofs.DirectionReadersCoupling
