import Chan.Defs.Level.CarryNine
import Chan.Defs.Level.Canonical
import Chan.Defs.Dynamics.Divergence
import Research2555.Defs
import Research2555.Structure
import Research2555.Reachability

namespace Research2555.Consistency

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
open Research2555 Research2555.Structure Research2555.Reachability

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

universe u

/-! ### 1. 全局互斥定理（跨读点、跨买卖侧） -/

section Disjointness

variable {P : Type u} [LinearOrder P]

/-- 跨读点互斥 1：同一切点不可能同时为一类点与中枢震荡点（对任意读取器成立）。 -/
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

/-- 同读点买卖互斥 2：单一触边段读取器下，同一切点不可能同时为震荡买点与震荡卖点。 -/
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

/-- 同读点买卖互斥 3：单一离开段读取器下，同一切点不可能同时为一买与一卖。 -/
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
          rw [hrl, hcl, hp]
          have hnone : d.ledger.completed.any (fun b' =>
              decide (b'.stop = cut ∧ classifyTrend b' = some .uptrend) &&
                match b'.centers.reverse, some Dir.down, some pr with
                | z' :: prev' :: _, some cl', some (_, lp') =>
                  decide (z'.stop < cut ∧ prev'.stop < z'.start ∧ cl' = Dir.down.flip) &&
                    firstExit z' Dir.down.flip lp' &&
                    (List.range (z'.start - prev'.stop)).any fun n =>
                      (d.steps[prev'.stop + n]?).any fun _ =>
                        decide (rC d (prev'.stop + n) = some cl') && judge d z' (prev'.stop + n) (cut - 1)
                | _, _, _ => false) = false := by
            rw [List.any_eq_false]
            intro b' _
            cases b'.centers.reverse with
            | nil => simp
            | cons z' rest' =>
              cases rest' with
              | nil => simp
              | cons prev' tail' =>
                simp [Dir.flip]
          rw [hnone]
          simp

end Disjointness

/-! ### 2. 塔接缝耦合定理（触边段 vs 确认版震荡点，离开段 vs 二类点反弹段） -/

section SeamCoupling

variable {P : Type u} [LinearOrder P]

/-- 辅助：深度 `n + 1` 的塔分解上，若段 `i` 与段 `i + 1` 均在界内，且段 `i` 为偶数块
（`readOpen d i ≠ readClose d i`），则 `readOpen d (i + 1) = readOpen d i`（两相邻粗段起笔同向）。 -/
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

/-- 关键定理 A1（触边段起笔读法在偶数块上结构性阻塞确认版震荡点）：
在任意深度 `n + 1` 的塔分解上，若触边段 `cut - 1` 为偶数基底块（`readOpen ≠ readClose`），
则只要主干在线版 `oscillationPoint_open d side cut = true`，后继段 `d.steps[cut]` 的起笔方向
必然等于 `side.flip ≠ side`，故主干确认版 `isConfirmedOscillationBuy`/`Sell` 恒为 `false`。 -/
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

/-- 关键定理 A2（触边段收笔读法自动保证确认版后继方向一致）：
在任意深度 `n + 1` 的塔分解上，若 `oscillationPoint_close d side cut = true` 且后继段 `cut` 存在，
则由塔接缝交替定理，后继段 `d.steps[cut].dir` 必然等于 `side`，确认版自动成立。 -/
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

/-- 关键定理 B1（离开段改用起笔读法在偶数离开块上结构性阻塞二类点反弹段）：
在任意深度 `n + 1` 的塔分解上，若离开段 `cut - 1` 为偶数块，则 `firstPointWith readOpen rC` 成立时，
后继反弹段 `d.steps[cut]` 的方向必为 `side.flip ≠ side`，使主干 `secondStrength?` 的
`rebound.dir == side` 门恒无法通过。 -/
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

/-- 关键定理 B2（离开段采用收笔读法自动保证反弹段起笔方向等于 `side`）：
在任意深度 `n + 1` 的塔分解上，若 `firstPointWith readClose rC` 成立且后继段 `cut` 存在，
则由塔接缝交替定理，`d.steps[cut].dir = side` 恒成立，与 `secondStrength?` 门无缝对齐。 -/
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

/-! ### 3. 跨读点一致性与冲突的具体规范塔见证 -/

section ConsistencyWitnesses

private def mkSegInt (i : Nat) (a b : Int) : Seg Int :=
  ⟨if a < b then .up else .down,
   ⟨min a b, max a b, le_trans (min_le_left ..) (le_max_left ..)⟩,
   ⟨i, i, le_rfl⟩, a, b,
   ⟨min_le_left .., le_max_left ..⟩,
   ⟨min_le_right .., le_max_right ..⟩⟩

private def segsInt (path : List Int) : List (Seg Int) :=
  (path.zip path.tail).zipIdx.map fun ((a, b), i) => mkSegInt i a b

private def mkSegRat (i : Nat) (a b : ℚ) : Seg ℚ :=
  ⟨if a < b then .up else .down,
   ⟨min a b, max a b, le_trans (min_le_left ..) (le_max_left ..)⟩,
   ⟨i, i, le_rfl⟩, a, b,
   ⟨min_le_left .., le_max_left ..⟩,
   ⟨min_le_right .., le_max_right ..⟩⟩

private def segsRat (path : List ℚ) : List (Seg ℚ) :=
  (path.zip path.tail).zipIdx.map fun ((a, b), i) => mkSegRat i a b

private def trueJudgeInt : StrengthJudge Int := fun _ _ _ _ => true

private theorem win_ss_local {P : Type u} [LinearOrder P] {xs : List (Seg P)} {s j : Nat} {z : Center P}
    (h : Center.window? xs s j = some z) :
    z.start = s ∧ z.stop = j ∧ xs.extract s j = z.cover ∧ j ≤ xs.length := by
  have hwf := Chan.Proofs.CanonicalTower.win_fields h
  have hstart : z.start = s := by
    unfold Center.window? at h
    split at h
    · contradiction
    · cases hex : xs.extract s j with
      | nil => simp [hex] at h
      | cons a l1 =>
        cases l1 with
        | nil => simp [hex] at h
        | cons b l2 =>
          cases l2 with
          | nil => simp [hex] at h
          | cons c tail =>
            simp only [hex] at h
            split at h
            · split at h
              · simp at h; subst h; rfl
              · contradiction
            · contradiction
  have hstop : z.stop = j := by
    have hlen := congrArg List.length hwf.1
    simp only [List.extract, List.length_take, List.length_drop, Center.stop, hstart] at hlen ⊢
    omega
  exact ⟨hstart, hstop, hwf.1, hwf.2.2⟩

private def mkOsc4Decomp (r : BlockRule.{0}) (base : AltSeq Int)
    (t : LevelTower r .firstSegment base)
    (hs : t.stages?.isSome = true)
    (hz : (Center.window? ((t.stages?).get hs).2.items 0 3).isSome = true) :
    Option (Decomposition Int) :=
  let xs := ((t.stages?).get hs).2.items
  let z := (Center.window? xs 0 3).get hz
  have hw := win_ss_local (Option.get_mem hz)
  let led : StageLedger r 1 xs [0] := {
    validMarks := by simp
    price := fun i => DirectedEndpoints.fromSeg xs[i.val]
    legal := by simp
    completed := []
    aligned := by simp
    centers := [z]
    chronological := by simp
    actual := by
      intro c hc; simp at hc; subst hc
      exact ⟨hw.2.1.symm ▸ hw.2.2.2, hw.1.symm ▸ hw.2.1.symm ▸ hw.2.2.1⟩
    respectsCuts := by
      intro c hc j hj; simp at hc hj; subst hc; subst hj
      exact Or.inl (Nat.zero_le _)
    accounts := by simp
    origin := 0
    originBounded := Nat.zero_le _
  }
  Decomposition.ofTowerStage? t 1 fun ys ms =>
    if h1 : ys = xs then if h2 : ms = [0] then some (h1 ▸ h2 ▸ led) else none else none

/-! #### 3.1 见证 1（在线震荡买 vs 确认版震荡买）：18 段规范塔上主干在线为真而确认版被接缝挡死 -/

def pathOscBlock : List Int :=
  [ 40, 28, 36, 22,
    25, 20, 38,
    26, 34, 28, 32, 18, 24, 16, 21,
    19, 24, 16,
    17 ]

def baseOscBlock : AltSeq Int := ⟨segsInt pathOscBlock, by decide⟩
def zigOscBlock : Zigzag Int := ⟨baseOscBlock, by decide⟩
def rowOscBlock : CutChain baseOscBlock.items.length := ⟨[0, 3, 6, 14, 17], by decide, by decide, by decide⟩
def tOscBlock : LevelTower rCN_cb_may_t .firstSegment baseOscBlock :=
  ⟨⟨[rowOscBlock], by decide⟩, by decide, by decide⟩
def dOscBlock : Decomposition Int :=
  (mkOsc4Decomp rCN_cb_may_t baseOscBlock tOscBlock (by decide) (by decide)).get (by decide)

def pathOscConfirm : List Int :=
  [ 10, 18, 14, 22,
    20, 21, 10,
    18, 12, 16, 13, 20, 17, 21, 6,
    10, 8, 12,
    11 ]

def baseOscConfirm : AltSeq Int := ⟨segsInt pathOscConfirm, by decide⟩
def zigOscConfirm : Zigzag Int := ⟨baseOscConfirm, by decide⟩
def rowOscConfirm : CutChain baseOscConfirm.items.length := ⟨[0, 3, 6, 14, 17], by decide, by decide, by decide⟩
def tOscConfirm : LevelTower rCN_cb_may_t .firstSegment baseOscConfirm :=
  ⟨⟨[rowOscConfirm], by decide⟩, by decide, by decide⟩
def dOscConfirm : Decomposition Int :=
  (mkOsc4Decomp rCN_cb_may_t baseOscConfirm tOscConfirm (by decide) (by decide)).get (by decide)

theorem osc_open_blocks_confirmed_witness :
    -- 见证 1a：主干在线震荡买为真、后继段存在，但主干确认版被接缝方向挡死
    (baseOscBlock.items.length = 18 ∧
      ValidDecomp tOscBlock = true ∧ IsCanonical tOscBlock = true ∧
      readOpen dOscBlock 2 = some .down ∧ readClose dOscBlock 2 = some .up ∧
      readPrice dOscBlock 2 = some .down ∧ readOpen dOscBlock 3 = some .down ∧
      isOscillationBuy dOscBlock 3 = true ∧
      (dOscBlock.steps[3]?).isSome = true ∧
      isConfirmedOscillationBuy dOscBlock 3 = false ∧
      oscillationPoint_close dOscBlock .up 3 = false) ∧
    -- 见证 1b：对照（收笔与净价在线为真且确认版同步通过，主干起笔漏报）
    (baseOscConfirm.items.length = 18 ∧
      ValidDecomp tOscConfirm = true ∧ IsCanonical tOscConfirm = true ∧
      readOpen dOscConfirm 2 = some .up ∧ readClose dOscConfirm 2 = some .down ∧
      readPrice dOscConfirm 2 = some .down ∧ readOpen dOscConfirm 3 = some .up ∧
      isOscillationBuy dOscConfirm 3 = false ∧
      oscillationPoint_close dOscConfirm .up 3 = true ∧
      confirmedOscBuyWith readClose readOpen dOscConfirm 3 = true ∧
      confirmedOscBuyWith readPrice readOpen dOscConfirm 3 = true) := by decide

/-! #### 3.2 见证 2（一类点连接段反方向分歧）：49 段规范塔上 `readOpen` 与 `readPrice` 为真而 `readClose` 为假 -/

-- 49 段折线规范塔（carryNineRule.default），深度 1 含 10 粗段：
-- cA = [0, 4)（hull=[440,560]），连接段为段 4（9 段奇数块 open=U, close=U, price=U）
-- 与段 5（8 段偶数块 open=D, close=U, price=D），cB = [6, 9)（hull=[140,210] < 440），离开段 9（close=D）。
-- 结果：firstPoint_open = true、firstPoint_price = true，但 firstPoint_close = false（两连接段收笔全向上！），
-- 且所有含收笔的组合读法 C4/C6/C7 全为 false！
def pathConnOpenOnly : List Int :=
  [ 500, 560, 510, 550, 448,
    480, 456, 490,
    484, 488, 448,
    460, 450, 456, 440,
    445, 350, 442, 355, 441, 358, 440, 360, 441,
    340, 420, 360, 400, 200, 280, 180, 210,
    208, 209, 140,
    152, 144, 150, 146, 162, 154, 164, 142,
    148, 143, 176,
    160, 445, 80,
    100 ]

def baseConnOpenOnly : AltSeq Int := ⟨segsInt pathConnOpenOnly, by decide⟩
def zigConnOpenOnly : Zigzag Int := ⟨baseConnOpenOnly, by decide⟩
def rowConnOpenOnly_0 : CutChain baseConnOpenOnly.items.length :=
  ⟨[0, 4, 7, 10, 14, 23, 31, 34, 42, 45, 48], by decide, by decide, by decide⟩
def rowConnOpenOnly_1 : CutChain baseConnOpenOnly.items.length :=
  ⟨[0, 48], by decide, by decide, by decide⟩
def tConnOpenOnly : LevelTower rCN_cb_may_t .firstSegment baseConnOpenOnly :=
  ⟨⟨[rowConnOpenOnly_0, rowConnOpenOnly_1], by decide⟩, by decide, by decide⟩

private def mkFP10Int (t : LevelTower rCN_cb_may_t .firstSegment baseConnOpenOnly)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (rCN_cb_may_t.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 10).isSome = true) :
    Option (Decomposition Int) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  if ha : (Center.window? xs 0 4).isSome ∧ (Center.window? xs 6 9).isSome then
    let cA := (Center.window? xs 0 4).get ha.1
    let cB := (Center.window? xs 6 9).get ha.2
    if hfin : (0 < 10 ∧ 10 ≤ xs.length) ∧
        (∀ z ∈ [cA, cB], 0 ≤ z.start ∧ z.stop ≤ 10 ∧ xs.extract z.start z.stop = z.cover) ∧
        ([cA, cB] : List (Center Int)).Pairwise (fun a b => a.stop ≤ b.start) ∧
        (∀ i ∈ List.range 10, 0 ≤ i → i + 3 ≤ 10 → CanSeedCenter xs i = true →
          ([cA, cB] : List (Center Int)).any (fun z => decide (i < z.stop ∧ z.start < i + 3)) = true) then
      let f : Finished xs := ⟨0, 10, hfin.1, [cA, cB], hfin.2.1, hfin.2.2.1, hfin.2.2.2⟩
      let led : StageLedger rCN_cb_may_t 1 xs [0, 10] := {
        validMarks := ⟨by simp, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
        price := fun i => DirectedEndpoints.fromSeg xs[i.val]
        legal := by
          intro p hp
          have heq : p = ((0, 10), 0) := by simpa using hp
          subst heq; simpa using hleg
        completed := [f]
        aligned := by simp [f]
        centers := [cA, cB]
        chronological := hfin.2.2.1
        actual := by
          intro z hz
          have h := hfin.2.1 z hz
          exact ⟨le_trans h.2.1 hfin.1.2, h.2.2⟩
        respectsCuts := by
          intro z hz j hj
          have h := hfin.2.1 z hz
          simp at hj
          rcases hj with rfl | rfl
          · exact Or.inl h.1
          · exact Or.inr h.2.1
        accounts := by
          intro b hb
          simp at hb; subst hb
          have h1 := hfin.2.1 cA (by simp)
          have h2 := hfin.2.1 cB (by simp)
          simp [f, h1.2.1, h2.2.1]
        origin := 10
        originBounded := hfin.1.2
      }
      Decomposition.ofTowerStage? t 1 fun ys ms =>
        if h1 : ys = xs then if h2 : ms = [0, 10] then some (h1 ▸ h2 ▸ led) else none else none
    else none
  else none

def dConnOpenOnly := (mkFP10Int tConnOpenOnly (by decide) (by decide) (by decide)).get (by decide)

theorem conn_open_price_vs_close_witness :
    baseConnOpenOnly.items.length = 49 ∧
    ValidDecomp tConnOpenOnly = true ∧ IsCanonical tConnOpenOnly = true ∧
    -- 连接段 4：open=U, close=U, price=U；连接段 5：open=D, close=U, price=D
    readOpen dConnOpenOnly 4 = some .up ∧ readClose dConnOpenOnly 4 = some .up ∧ readPrice dConnOpenOnly 4 = some .up ∧
    readOpen dConnOpenOnly 5 = some .down ∧ readClose dConnOpenOnly 5 = some .up ∧ readPrice dConnOpenOnly 5 = some .down ∧
    -- 结果：open 与 price 均接受一买，close（及含 close 的组合 C4/C6/C7）全部拒绝！
    firstPoint_open dConnOpenOnly trueJudgeInt .up 10 = true ∧
    firstPoint_close dConnOpenOnly trueJudgeInt .up 10 = false ∧
    firstPoint_price dConnOpenOnly trueJudgeInt .up 10 = true ∧
    firstPoint_openClose dConnOpenOnly trueJudgeInt .up 10 = false ∧
    firstPoint_openPrice dConnOpenOnly trueJudgeInt .up 10 = true ∧
    firstPoint_closePrice dConnOpenOnly trueJudgeInt .up 10 = false ∧
    firstPoint_allThree dConnOpenOnly trueJudgeInt .up 10 = false ∧
    firstPoint_noConnDir dConnOpenOnly trueJudgeInt .up 10 = true := by decide +kernel

/-! #### 3.3 见证 3（离开段读法 vs `divJudge` 极性反转）：56 段规范塔上 `readOpen` 离开段被顶背驰放行一买 -/

private def pricePot : CausalPotential := ⟨fun _ x => x⟩
private def dispRecipe : ForceRecipe := ⟨pricePot, .endpointDiff, .interiorOnly⟩

def pathLeavePolQ : List ℚ :=
  [ 500, 560, 510, 550, 448,
    480, 456, 490,
    484, 488, 448,
    460, 450, 456, 440,
    445, 350, 442, 355, 441, 358, 440, 360, 441,
    340, 420, 360, 400, 200, 280, 180, 210,
    208, 209, 165,
    171, 166, 170, 167, 177, 172, 179, 142,
    170, 144, 168, 145, 166, 146, 164, 147, 158,
    154, 445, 80, 160,
    159 ]

def baseLeavePolQ : AltSeq ℚ := ⟨segsRat pathLeavePolQ, by decide⟩
def rowLeavePol_0 : CutChain baseLeavePolQ.items.length :=
  ⟨[0, 4, 7, 10, 14, 23, 31, 34, 42, 51, 55], by decide, by decide, by decide⟩
def rowLeavePol_1 : CutChain baseLeavePolQ.items.length :=
  ⟨[0, 55], by decide, by decide, by decide⟩
def rCN_Q : BlockRule.{0} := carryNineRule CarryNineParams.default
def tLeavePolQ : LevelTower rCN_Q .firstSegment baseLeavePolQ :=
  ⟨⟨[rowLeavePol_0, rowLeavePol_1], by decide⟩, by decide, by decide⟩

private def mkFP10Q (t : LevelTower rCN_Q .firstSegment baseLeavePolQ)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (rCN_Q.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 10).isSome = true) :
    Option (Decomposition ℚ) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  if ha : (Center.window? xs 0 4).isSome ∧ (Center.window? xs 6 9).isSome then
    let cA := (Center.window? xs 0 4).get ha.1
    let cB := (Center.window? xs 6 9).get ha.2
    if hfin : (0 < 10 ∧ 10 ≤ xs.length) ∧
        (∀ z ∈ [cA, cB], 0 ≤ z.start ∧ z.stop ≤ 10 ∧ xs.extract z.start z.stop = z.cover) ∧
        ([cA, cB] : List (Center ℚ)).Pairwise (fun a b => a.stop ≤ b.start) ∧
        (∀ i ∈ List.range 10, 0 ≤ i → i + 3 ≤ 10 → CanSeedCenter xs i = true →
          ([cA, cB] : List (Center ℚ)).any (fun z => decide (i < z.stop ∧ z.start < i + 3)) = true) then
      let f : Finished xs := ⟨0, 10, hfin.1, [cA, cB], hfin.2.1, hfin.2.2.1, hfin.2.2.2⟩
      let led : StageLedger rCN_Q 1 xs [0, 10] := {
        validMarks := ⟨by simp, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
        price := fun i => DirectedEndpoints.fromSeg xs[i.val]
        legal := by
          intro p hp
          have heq : p = ((0, 10), 0) := by simpa using hp
          subst heq; simpa using hleg
        completed := [f]
        aligned := by simp [f]
        centers := [cA, cB]
        chronological := hfin.2.2.1
        actual := by
          intro z hz
          have h := hfin.2.1 z hz
          exact ⟨le_trans h.2.1 hfin.1.2, h.2.2⟩
        respectsCuts := by
          intro z hz j hj
          have h := hfin.2.1 z hz
          simp at hj
          rcases hj with rfl | rfl
          · exact Or.inl h.1
          · exact Or.inr h.2.1
        accounts := by
          intro b hb
          simp at hb; subst hb
          have h1 := hfin.2.1 cA (by simp)
          have h2 := hfin.2.1 cB (by simp)
          simp [f, h1.2.1, h2.2.1]
        origin := 10
        originBounded := hfin.1.2
      }
      Decomposition.ofTowerStage? t 1 fun ys ms =>
        if h1 : ys = xs then if h2 : ms = [0, 10] then some (h1 ▸ h2 ▸ led) else none else none
    else none
  else none

def dLeavePolQ := (mkFP10Q tLeavePolQ (by decide) (by decide) (by decide)).get (by decide)

-- 构造满足顶背驰（side = .up）但不满足底背驰（side = .down）的价表 hPol（长度 56）：
-- b 跨度 = [14, 30]（blk 4 + blk 5）：h[14] = 100, h[15..29] = 150, h[30] = 300（max=300, min=100, 上涨位移=+200）；
-- c 跨度 = [51, 54]（blk 9）：h[51] = 300, h[52] = 350, h[53] = 320, h[54] = 330（max=350 > 300 创新高, min=300 不创新低, 上涨位移=+30 < +200）。
def hPol : List ℚ :=
  List.replicate 14 100 ++
  [100] ++ List.replicate 15 150 ++ [300] ++
  List.replicate 20 200 ++
  [300, 350, 320, 330, 330]

theorem leave_open_vs_divJudge_polarity_witness :
    baseLeavePolQ.items.length = 56 ∧
    ValidDecomp tLeavePolQ = true ∧ IsCanonical tLeavePolQ = true ∧
    -- 离开段 9：open = .down, close = .up
    readOpen dLeavePolQ 9 = some .down ∧
    dLeavePolQ.closingDir? 9 = some .up ∧
    -- 若 firstPoint 离开段误用 readOpen，而 divJudge 按主干读 d.closingDir?（=.up 顶背驰），
    -- 则一买竟被顶背驰（MakesNewExtreme .up = true, MakesNewExtreme .down = false）放行！
    firstPointWith readOpen readOpen dLeavePolQ (divJudge dispRecipe .strict hPol) .up 10 = true ∧
    firstPoint_open dLeavePolQ (divJudge dispRecipe .strict hPol) .up 10 = false := by decide +kernel

end ConsistencyWitnesses

#print axioms firstPoint_oscillation_disjoint
#print axioms oscillation_buy_sell_disjoint
#print axioms firstPoint_buy_sell_disjoint
#print axioms tower_even_next_open_eq
#print axioms oscillation_open_blocks_confirmation_on_even
#print axioms oscillation_close_guarantees_confirmation
#print axioms firstPoint_leave_open_blocks_rebound_on_even
#print axioms firstPoint_leave_close_guarantees_rebound
#print axioms osc_open_blocks_confirmed_witness
#print axioms conn_open_price_vs_close_witness
#print axioms leave_open_vs_divJudge_polarity_witness

end Research2555.Consistency
