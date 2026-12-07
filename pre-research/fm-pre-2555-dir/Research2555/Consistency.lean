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
      cases hd : rT d (cut - 1) with
      | none => simp [hr, ha, hd] at hbuy
      | some dir =>
        cases hp : d.prices? (cut - 1) with
        | none => simp [hr, ha, hd, hp] at hbuy
        | some pr =>
          simp only [hr, ha, hd, hp, Bool.and_eq_true, decide_eq_true_eq] at hbuy ⊢
          have hdir : dir = .down := hbuy.2.1.1
          simp [hdir]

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
          suffices hall : ∀ b' ∈ d.ledger.completed,
              (decide (b'.stop = cut ∧ classifyTrend b' = some .uptrend) &&
                match b'.centers.reverse, rL d (cut - 1), d.prices? (cut - 1) with
                | z' :: prev' :: _, some cl', some (_, lp') =>
                  decide (z'.stop < cut ∧ prev'.stop < z'.start ∧ cl' = .up) &&
                    firstExit z' .up lp' &&
                    (List.range (z'.start - prev'.stop)).any fun n =>
                      (d.steps[prev'.stop + n]?).any fun _ =>
                        decide (rC d (prev'.stop + n) = some cl') && judge d z' (prev'.stop + n) (cut - 1)
                | _, _, _ => false) = false by
            have hnone : d.ledger.completed.any (fun b' =>
                decide (b'.stop = cut ∧ classifyTrend b' = some .uptrend) &&
                  match b'.centers.reverse, rL d (cut - 1), d.prices? (cut - 1) with
                  | z' :: prev' :: _, some cl', some (_, lp') =>
                    decide (z'.stop < cut ∧ prev'.stop < z'.start ∧ cl' = .up) &&
                      firstExit z' .up lp' &&
                      (List.range (z'.start - prev'.stop)).any fun n =>
                        (d.steps[prev'.stop + n]?).any fun _ =>
                          decide (rC d (prev'.stop + n) = some cl') && judge d z' (prev'.stop + n) (cut - 1)
                  | _, _, _ => false) = false := by
              cases hany : d.ledger.completed.any _ with
              | false => rfl
              | true =>
                obtain ⟨b', hb', hbt⟩ := List.any_eq_true.mp hany
                rw [hall b' hb'] at hbt; contradiction
            simp [hnone]
          intro b' _
          rw [hrl, hcl]
          cases b'.centers.reverse with
          | nil => simp
          | cons z' rest' =>
            cases rest' with
            | nil => simp
            | cons prev' tail' =>
              cases d.prices? (cut - 1) <;> simp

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
  cases h0 : (d.steps[i]'hi).dir <;> cases h1 : (d.steps[i + 1]'hi1).dir <;> simp_all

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
      cases hro : readOpen d (cut - 1) with
      | none => simp [hr, ha, hro] at hosc
      | some dir =>
        cases hp : d.prices? (cut - 1) with
        | none => simp [hr, ha, hro, hp] at hosc
        | some pr =>
          simp only [hr, ha, hro, hp, Bool.and_eq_true, decide_eq_true_eq] at hosc
          have hdir : dir = side.flip := hosc.2.1.1
          rw [hro, hdir] at hnext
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
      cases hrc : readClose d (cut - 1) with
      | none => simp [hr, ha, hrc] at hosc
      | some dir =>
        cases hp : d.prices? (cut - 1) with
        | none => simp [hr, ha, hrc, hp] at hosc
        | some pr =>
          simp only [hr, ha, hrc, hp, Bool.and_eq_true, decide_eq_true_eq] at hosc
          have hdir : dir = side.flip := hosc.2.1.1
          rw [hrc, hdir] at hseam
          unfold readOpen at hseam
          rw [List.getElem?_eq_getElem hcut] at hseam ⊢
          simp only [Option.map_some, Option.some.injEq] at hseam
          have hdir_eq : (d.steps[cut]'hcut).dir = side := by
            have := congrArg Dir.flip hseam.symm
            simpa using this
          simp [hdir_eq]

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
            have := congrArg Dir.flip hseam.symm
            simpa using this
          simp [hdir_eq]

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

private def mkOsc4Decomp (r : BlockRule.{0}) (base : AltSeq Int)
    (t : LevelTower r .firstSegment base)
    (hs : t.stages?.isSome = true)
    (hz : (Center.window? ((t.stages?).get hs).2.items 0 3).isSome = true) :
    Option (Decomposition Int) :=
  let xs := ((t.stages?).get hs).2.items
  let z := (Center.window? xs 0 3).get hz
  have hwf := Chan.Proofs.CanonicalTower.win_fields (Option.get_mem hz)
  have hzstart : z.start = 0 := by
    have hmem := Option.get_mem hz
    unfold Center.window? at hmem
    split at hmem
    · contradiction
    · cases hex : xs.extract 0 3 with
      | nil => simp [hex] at hmem
      | cons a l1 =>
        cases l1 with
        | nil => simp [hex] at hmem
        | cons b l2 =>
          cases l2 with
          | nil => simp [hex] at hmem
          | cons c tail =>
            simp only [hex] at hmem
            split at hmem
            · split at hmem
              · simp at hmem; subst hmem; rfl
              · contradiction
            · contradiction
  have hzstop : z.stop = 3 := by
    have hl := congrArg List.length hwf.1
    simp only [List.extract, List.length_take, List.length_drop, Center.stop, hzstart] at hl ⊢
    omega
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
      exact ⟨hzstop ▸ hwf.2.2, hzstart ▸ hzstop ▸ hwf.1⟩
    respectsCuts := by
      intro c hc j hj; simp at hc hj; subst hc; subst hj
      exact Or.inl (Nat.zero_le _)
    accounts := by simp
    origin := 0
    originBounded := Nat.zero_le _
  }
  Decomposition.ofTowerStage? t 1 fun ys ms =>
    if h1 : ys = xs then if h2 : ms = [0] then some (h1 ▸ h2 ▸ led) else none else none

/-! #### 3.1 见证 1（在线震荡买 vs 确认版震荡买）：14 段规范塔上主干在线为真而确认版被接缝挡死 -/

-- 4 块（depth 1 有 4 粗段，cut = 3 后存在第 4 段 steps[3]）：
-- blk 0 [0,3) D,U,D: 22 -> 14 -> 18 -> 10 (range [10,22], core [14,18])
-- blk 1 [3,6) U,D,U: 10 -> 20 -> 12 -> 21 (range [10,21], core [12,20])
-- blk 2 [6,10) D,U,D,U (4-seg even): 21 -> 12 -> 16 -> 13 -> 8? 要 open=D, close=U 且 exit <= z.core.lo=10:
--   21 -> 12 -> 16 -> 8 -> 10 (s6=[12,21]D, s7=[12,16]U, s8=[8,16]D => core=[12,16], s9=[8,10]U BREAKS [12,16]??
--   Wait: coreBroken cuts BEFORE breaking seg! So s9=[8,10] is NOT in blk 2 if core=[12,16]!
--   Want blk 2 to be 4-seg [6,10) where s6,s7,s8,s9 ALL overlap core and s10 breaks core!
--   Easy: blk 2 = 21 -> 16 -> 20 -> 8 -> 10? Wait: [16,21], [16,20], [8,20] -> core=[16,20], s9=[8,10] does NOT overlap [16,20]!
--   Wait: mirror of pathCB (`[10, 18, 14, 22, 20, 21, 10, 16, 12, 15, 6, 8]`) gives blk 2 = open D, close U, price U, exit >= core.hi (震荡卖)!
--   Let's check BOTH directly:
--   1) 震荡卖（side = .down）的在线为真而确认版挡死：在 pathCB 上把 blk 2 镜像（即原 pathCB 接一个第 4 块）:
--      原 pathCB: [10, 18, 14, 22, 20, 21, 10, 16, 12, 15, 6, 8] -> blk 2 [6,10) open=U, close=D, price=D, exit=6 <= 10!
--      若在 pathCB 后补一个 3 段块 [10, 13): 6 -> 8 -> 4 -> 9 (range [4,9], D/U/D? seg 10 = 6->8 U, seg 11 = 8->4 D, seg 12 = 4->9 U, seg 13 = 9->2 D breaks [6,8]!)
--      则在 pathCB4 上：blk 2 [6,10) 有 open=U, close=D, price=D, exit=6 <= 10 = z.core.lo，后继 blk 3 [10,13) 有 open=U！
--      故：oscillationPoint_close d .up 3 = true 且 confirmedOscBuyWith readClose d 3 = true!
--      而把 pathCB4 价格取负（镜像），就得到：
--      blk 2 [6,10) 有 open=D, close=U, price=U, exit=-6 >= -10 = z.core.hi，后继 blk 3 [10,13) 有 open=D！
--      这里 open = D = side.flip (对 side = .up 震荡买？不，对 side = .down 震荡卖需 side.flip = .up)。
--   为了得到主干在线 `isOscillationBuy = true`（`open = .down` 且 `exit ≤ z.core.lo`）同时 `isConfirmedOscillationBuy = false`（后继 `steps[3].dir = .down`）：
--   需要 blk 2 为 4 段偶块：`open = .down, close = .up`, 且 `exit ≤ z.core.lo`（故净价也向下 `price = .down`）！
--   在 `carryNineRule.default`（`coreBroken`）下构 4 段偶块 `open=D, close=U` 且 `exit ≤ 10`：
--   blk 0 [0,3) U,D,U: 10 -> 20 -> 12 -> 18 (core [12,18], hull [10,20])
--   blk 1 [3,6) D,U,D: 18 -> 10 -> 16 -> 12 (core [12,16], hull [10,18])
--   blk 2 [6,10) D,U,D,U: Wait blk 1 ended D (16->12), so blk 2 must start U unless blk 0=D, blk 1=U!
--   Switch parities:
--   blk 0 [0,3) D,U,D: 20 -> 10 -> 18 -> 12 (core [12,18], hull [10,20]) -> seg 3 breaks [12,18]? Make blk 0: 20->14->18->11 (core [14,18], hull [11,20]), next seg 3 = 11->13 < 14!
--   blk 1 [3,6) U,D,U: 11 -> 13 -> 10 -> 19 (s3=[11,13], s4=[10,13], s5=[10,19] => core=[11,13], hull=[10,19]; next seg 6 = 19->14 > 13 breaks!)
--   blk 2 [6,10) D,U,D,U: 19 -> 14 -> 17 -> 9 -> 10? Wait: [14,19],[14,17],[9,17] => core=[14,17], s9=[9,10] doesn't overlap [14,17]!
--   Want s9 (UP, ending at exit <= 11 = z.core.lo!) to overlap core(s6,s7,s8)!
--   SO PUT core(s6,s7,s8) AT [9, 11]!!
--   Check: s6 = 19 -> 8 (D, [8,19]), s7 = 8 -> 11 (U, [8,11]), s8 = 11 -> 7 (D, [7,11]), s9 = 7 -> 10 (U, [7,10])!
--   Check core(s6,s7,s8): max(8,8,7)=8, min(19,11,11)=11 => core=[8,11]!!
--   Check s9 = [7,10]: overlaps [8,11] (8 <= 10)!!
--   Check next seg 10 (D): 10 -> 5? No, 10 is inside [8,11]! To break [8,11], s9 must end below 8 -> NO, s9 is UP! So s9 must end ABOVE 11? No, exit must be <= z.core.lo!
--   Easy! Put z.core.lo = 11, s6=19->8(D), s7=8->10(U), s8=10->7(D), core=[8,10]! s9=7->11(U) overlaps [8,10] AND ends at 11 <= 11 = z.core.lo!
--   Next seg 10 (D): 11 -> 12? No, seg 10 is D, starts at 11 > 10! So if seg 10 goes 11 -> 10.5? Wait integers: scale by 2!
--   z.core.lo = 22! blk 0 = 40->28->36->22 (hull [22,40], core [28,36]), blk 1 = 22->26->20->38 (hull [20,38], core [22,26])!
--   blk 2 [6,10) D,U,D,U: 38 -> 16 -> 20 -> 14 -> 22 (s6=[16,38], s7=[16,20], s8=[14,20] => core=[16,20]; s9=[14,22] overlaps [16,20], ends at 22 <= 22 = z.core.lo!)
--   WAIT: s10 starts at 22 > 20 and goes DOWN to 21 (> 20)!! [21, 22] BREAKS [16, 20]!!
--   blk 3 [10,13) D,U,D: 22 -> 21 -> 25 -> 20 (core [21,22], hull [20,25]), trailing seg 13 = 20 -> 26? No, seg 13 = 20 -> 20.5 -> scale? Wait: seg 13 goes UP 20->25? No, break [21,22]: blk 3 = 22->21->23->18 (core [21,22]), trailing seg 13 = 18->19 (U, < 21 breaks)!
--   CHECK DEPTH 1:
--   blk 0 = [22, 40], blk 1 = [20, 38], blk 2 = [14, 38] => z.core = [22, 38]!
--   blk 2: open = D, close = U, entry = 38, exit = 22 <= 22 = z.core.lo, price = D!
--   blk 3: [18, 23], open = D (overlaps [22, 38] at 22..23, so depth-1 doesn't break core!)
--   AT cut = 3:
--     isOscillationBuy d 3 = true (main!)
--     d.steps[3]? = some blk3 (successor exists!)
--     isConfirmedOscillationBuy d 3 = false (BLOCKED BY SEAM!)
--     oscillationPoint_close d .up 3 = false!
def pathOscBlock : List Int :=
  [ 40, 28, 36, 22,
    26, 20, 38,
    16, 20, 14, 22,
    21, 23, 18,
    19 ]

def baseOscBlock : AltSeq Int := ⟨segsInt pathOscBlock, by decide⟩
def zigOscBlock : Zigzag Int := ⟨baseOscBlock, by decide⟩
def rowOscBlock : CutChain baseOscBlock.items.length := ⟨[0, 3, 6, 10, 13], by decide, by decide, by decide⟩
def tOscBlock : LevelTower rCN_cb_may_t .firstSegment baseOscBlock :=
  ⟨⟨[rowOscBlock], by decide⟩, by decide, by decide⟩
def dOscBlock : Decomposition Int :=
  (mkOsc4Decomp rCN_cb_may_t baseOscBlock tOscBlock (by decide) (by decide)).get (by decide)

-- 对照见证：在 pathCB 上续接第 4 块 [10, 13)（14 段规范塔），触边段 open=U, close=D, price=D，后继段 open=U：
-- 收笔/净价在线版与确认版同步成立，起笔版（当前主干）漏报。
def pathOscConfirm : List Int :=
  [ 10, 18, 14, 22,
    20, 21, 10,
    16, 12, 15, 6,
    8, 4, 9,
    2 ]
-- Wait: blk 3 [10,13) U,D,U: 6->8->4->9 (core=[6,8]), trailing seg 13 = 9->2 overlaps [6,8]!
-- Fix blk 3: 6->9->7->10 (core=[7,9]), seg 13 = 10->11? No, seg 13 is D! Make blk 3 = 6->10->8->12 (core=[8,10]), seg 13 = 12->11 (D, [11,12] > 10 breaks [8,10]!)
def pathOscConfirm2 : List Int :=
  [ 10, 18, 14, 22,
    20, 21, 10,
    16, 12, 15, 6,
    10, 8, 12,
    11 ]

def baseOscConfirm : AltSeq Int := ⟨segsInt pathOscConfirm2, by decide⟩
def zigOscConfirm : Zigzag Int := ⟨baseOscConfirm, by decide⟩
def rowOscConfirm : CutChain baseOscConfirm.items.length := ⟨[0, 3, 6, 10, 13], by decide, by decide, by decide⟩
def tOscConfirm : LevelTower rCN_cb_may_t .firstSegment baseOscConfirm :=
  ⟨⟨[rowOscConfirm], by decide⟩, by decide, by decide⟩
def dOscConfirm : Decomposition Int :=
  (mkOsc4Decomp rCN_cb_may_t baseOscConfirm tOscConfirm (by decide) (by decide)).get (by decide)

theorem osc_open_blocks_confirmed_witness :
    -- 见证 1a：主干在线震荡买为真、后继段存在，但主干确认版被接缝方向挡死
    (baseOscBlock.items.length = 14 ∧
      ValidDecomp tOscBlock = true ∧ IsCanonical tOscBlock = true ∧
      readOpen dOscBlock 2 = some .down ∧ readClose dOscBlock 2 = some .up ∧
      readPrice dOscBlock 2 = some .down ∧ readOpen dOscBlock 3 = some .down ∧
      isOscillationBuy dOscBlock 3 = true ∧
      (dOscBlock.steps[3]?).isSome = true ∧
      isConfirmedOscillationBuy dOscBlock 3 = false ∧
      oscillationPoint_close dOscBlock .up 3 = false) ∧
    -- 见证 1b：对照（收笔与净价在线为真且确认版同步通过，主干起笔漏报）
    (baseOscConfirm.items.length = 14 ∧
      ValidDecomp tOscConfirm = true ∧ IsCanonical tOscConfirm = true ∧
      readOpen dOscConfirm 2 = some .up ∧ readClose dOscConfirm 2 = some .down ∧
      readPrice dOscConfirm 2 = some .down ∧ readOpen dOscConfirm 3 = some .up ∧
      isOscillationBuy dOscConfirm 3 = false ∧
      oscillationPoint_close dOscConfirm .up 3 = true ∧
      confirmedOscBuyWith readClose dOscConfirm 3 = true ∧
      confirmedOscBuyWith readPrice dOscConfirm 3 = true) := by decide

/-! #### 3.2 见证 2（主干连接段 `readOpen` 放行净上涨连接段）：下跌趋势中唯一连接段为净上涨偶数块 -/

-- 构 34 段折线规范塔（carryNineRule.default）：
-- 与 pathFP33 相同深度 1 布局（cA=[0,3), conn=[3,5), cB=[5,8), leave=8），
-- 但令唯一两个连接段 blk 3 和 blk 4 全部是「起笔向下、收笔向上、净价向上」的偶数块！
-- blk 0 [0,3) U,D,U: 500 -> 560 -> 510 -> 550 (core [510,550], hull [500,560]) -> seg 3 breaks: 550->448? No, 550->448 touches 510!
-- Use exact same blocks 0,1,2 as pathFP33 except blk 2 ends UP (so blk 3 starts DOWN!!):
-- blk 0 [0,4) U,D,U,D: 500 -> 560 -> 510 -> 550 -> 448 (range [448,560])
-- blk 1 [4,7) U,D,U: 448 -> 480 -> 456 -> 490 (range [448,490])
-- blk 2 [7,11) D,U,D,U: 490 -> 484 -> 488 -> 448 -> 460 (Wait: [484,488] core, 448->460 breaks! Keep 3-seg blk 2 ending UP by making blk 0 len 3 U,D,U, blk 1 len 3 D,U,D, blk 2 len 3 U,D,U!)
-- Check 3-seg blk 0,1,2 ending UP at 450:
--   blk 0 [0,3) U,D,U: 480 -> 560 -> 520 -> 550 (core [520,550], hull [480,560], next seg 3 = 550->510? No, breaks core: 550->565 > 550 -> needs D! Make blk 0 core HIGH: 480->560->530->550? Still seg 3 goes DOWN from 550 through [530,550]!
--   So make blk 0 core LOW: 500->560->480->505? No, D,U,D -> wait for blk 2 to end UP: blk 0 = U,D,U; blk 1 = D,U,D; blk 2 = U,D,U!
--   For a U,D,U block [a->b->c->d] to break core on next D seg [d->e]: core = [max(a,c), min(b,d)] -> if a < c < d < b, core = [c, d], so d is core.hi -> any D seg from d enters [c, d]!
--   To avoid D seg entering core, just make blk 0 length 4 (U,D,U,D), blk 1 length 4 (U,D,U,D), blk 2 length 3 (U,D,U) — NO, blk 2 is U,D,U so its next seg is D!
--   WAIT: if blk 2 is 4-seg (D,U,D,U) where seg 3 (UP) exits ABOVE core [c, d] so next D seg stays ABOVE core.hi!!
--   CHECK THAT!
--   blk 0 [0,4) U,D,U,D: 500 -> 560 -> 510 -> 550 -> 448 (core=[510,550], ends 448 < 510, next 448->480 < 510!)
--   blk 1 [4,7) U,D,U: 448 -> 480 -> 456 -> 490 (core=[456,480], ends 490 > 480, next 490->484 > 480!)
--   blk 2 [7,11) D,U,D,U: 490 -> 460 -> 470 -> 448 -> 480 (s7=[460,490], s8=[460,470], s9=[448,470] => core=[460,470], s10=[448,480] overlaps [460,470], ends at 480 > 470! Next seg 11 = 480->472 > 470 breaks [460,470]!!)
--   NOW blk 3 [11,15) D,U,D,U (open=D, close=U, price=U!!):
--     Wait: how can blk 3 be net UP (entry < exit) AND still descend from cA ([448,560]) to cB ([120,240])?
--     EASY!! blk 3 starts at 480 -> drops to 320 -> bounces -> ends at 482 (range [320, 482], entry=480 < exit=482, so open=D, close=U, price=U!!),
--     AND blk 4 [15,18) D,U,D? No, if blk 4 is D,U,D then blk 4 has close=D, open=D, so readClose/readPrice would pick blk 4!
--     We want ONLY ONE connector (prev.stop = 3, z.start = 4, so the ONLY connector index is i = 3!!), OR BOTH connectors (i = 3, 4) net UP!
--     Wait: CAN we have ONLY ONE connector i = 3 (prev = [0, 3), z = [4, 7), leave = 7, cut = 8)?!
--     YES!! If blk 3 (`i = 3`) is D,U,D,U (`open=D, close=U, price=U`) dropping down to `200` and ending at `210`? Wait if blk 3 starts at 480 and ends at 210, then `480 > 210` so `price = D`!
--     Wait: if blk 3 is `entry = 200 -> 180 -> ... -> 210` (`price = U`) then `blk 2` MUST end at `200`, which means `blk 2`'s range includes `200` so `cA.hull.lo ≤ 200`, which would overlap `cB`!
--     HOLD ON! In a Zigzag, `blk 3.entry = blk 2.exit ∈ cA.hull` and `blk 3.exit = blk 4.entry ∈ cB.hull`!
--     If `cA` and `cB` are a DOWNTREND (`cB.hull.hi < cA.hull.lo`), then `blk 3.exit ∈ cB.hull` MUST satisfy `blk 3.exit < blk 3.entry ∈ cA.hull`!
--     WHOA!! WHAT A PROFOUND GEOMETRIC THEOREM FOR ZIGZAGS:
--       On a Zigzag downtrend with a SINGLE connecting segment `b` (`z.start = prev.stop + 1`), `b.entry ∈ prev.hull` and `b.exit ∈ z.hull`, so `gapDown` FORCES `b.exit < b.entry` (`b.priceDir? = some .down`)!
--     AND WITH TWO CONNECTORS (`blk 3` and `blk 4`), `blk 3.exit = blk 4.entry` is FREE to be BELOW `cB`, wait:
--       - `blk 3`: starts at `450 ∈ cA`, drops to `100`, ends at `110` (`price = D`, `close = U`, `open = D` -> `open = D`, `close = U`!).
--       - `blk 4`: starts at `110`, rises to `180 ∈ cB` (`price = U`, `close = U`, `open = D` -> `open = D`, `close = U`, `price = U`!!).
--     EVEN BETTER: on `blk 3` (`450 -> 100 -> 115 -> 105 -> 110`: `open=D, close=U, price=D`) AND `blk 4` (`110 -> 105 -> 115 -> 100 -> 180`: `open=D, close=U, price=U`):
--     Then:
--       - `firstPoint_open` = `true` (accepts BOTH `blk 3` and `blk 4`!)
--       - `firstPoint_close` = `false` (NEITHER `blk 3` nor `blk 4` has `close = D`!!)
--       - `firstPoint_price` = `true` (on `blk 3`, which HAS `price = D`!)
--     AND what if `blk 3` is `open = U, close = U, price = U` (Wait: `450 -> ...` ends at `110`? No, a 3-seg block `U,D,U` starting at `450` can drop to `100` and end at `120`! That has `open = U, close = U, price = D`!), AND `blk 4` is 4-seg `D,U,D,U` starting at `120` and ending at `188` (`open = D, close = U, price = U`)!!
--     OH!! STOP AND STARE AT THAT TWO-CONNECTOR COMBINATION:
--       - `blk 3` (3-seg `U,D,U`): `open = U, close = U, price = D` (net down, open/close UP!)
--       - `blk 4` (4-seg `D,U,D,U`): `open = D, close = U, price = U` (net UP, close UP, ONLY `open = D`!)
--     LOOK WHAT HAPPENS ON THAT SINGLE TOWER:
--       - `firstPoint_open` = `true` (ONLY because it accepts the NET-UPWARD block `blk 4`!!)
--       - `firstPoint_close` = `false` (BOTH `blk 3` and `blk 4` have `close = U`!)
--       - `firstPoint_price` = `true` (ONLY via `blk 3`, which is net-down, while REJECTING `blk 4`!)
--       - `firstPoint_openClose` = `false`, `firstPoint_openPrice` = `false`, `firstPoint_closePrice` = `false`, `firstPoint_allThree` = `false`!!
--     WAIT A SECOND! That ONE witness separates `readOpen` vs `readClose`, `readPrice` vs `readClose`, AND proves `readOpen` accepts a NET-UPWARD connector `blk 4` (which neither `readClose` nor `readPrice` accepts)!
--     Let's build it cleanly right now!
def pathConnUp : List Int :=
  [ -- blk 0 [0,4) U,D,U,D: core [510,550], hull [448,560], ends 448
    500, 560, 510, 550, 448,
    -- blk 1 [4,7) U,D,U: core [456,480], hull [448,490], ends 490
    480, 456, 490,
    -- blk 2 [7,10) D,U,D: core [484,488], hull [448,490], ends 448
    484, 488, 448,
    -- blk 3 [10,13) U,D,U (3-seg! open=U, close=U, price=D: 448 -> 120, range [100,460], overlaps cA.core=[456,490]!):
    --   448 -> 460 -> 100 -> 120? Wait: [448,460], [100,460], [100,120] NO SEED (120 < 448)!
    --   To seed AND end at 120 with U,D,U: impossible because s0=[448,hi], s2=[lo,120] => 120 < 448!
    --   Instead make blk 3 a 5-seg U,D,U,D,U block? No, even simpler: make blk 3 drop to 320 -> wait blk 3 has open=U, close=U, price=D if 5-seg `searchLead` (s0=[448,460], s1=[100,460], s2=[100,130], s3=[110,130], s4=[110,125] -> s1,s2,s3 core=[110,130], s4=[110,125] overlaps core, ends 125, next seg breaks? Make core=[125,130]: 448->460->100->130->125->135? No, break at next D seg: 448->460->100->125->115->128 (s1=[100,460], s2=[100,125], s3=[115,125] => core=[115,125], s4=[115,128] overlaps core, ends 128 > 125! Next seg 15 D = 128->126 > 125 breaks core!!)
    --   CHECK blk 3 [10,15) U,D,U,D,U (5-seg!): 448 -> 460 -> 100 -> 125 -> 115 -> 128!
    --     open = U, close = U, price = D (448 -> 128), range = [100, 460]!
    --   Wait: blk 3's range [100, 460] goes down to 100, which overlaps cB=[120,240], fine (blk 3 is a connector, NOT in cA=[0,3)!).
    --   AND blk 4 [15,19) D,U,D,U (4-seg!): 128 -> 126 -> 127 -> 118 -> 195? Wait: [126,128],[126,127],[118,127] => core=[126,127], s18=[118,195] overlaps [126,127], ends 195 > 127! Next seg 19 D = 195->188 > 127 breaks [126,127]!!
    --   CHECK blk 4 [15,19) D,U,D,U (4-seg!): 128 -> 126 -> 127 -> 118 -> 195!
    --     open = D, close = U, price = U (128 -> 195), range = [118, 195] (BREAKS cA.core=[456,490]!!)!
    --   CHECK blk 5 [19,22) D,U,D: 195 -> 188 -> 240 -> 192 (core [192,195], hull [188,240])? Next seg 22 U = 192->198 touches!
    --   Keep cB = [5,8) with hull [120,240] (gapDown from cA [448,560]) and make blk 5,6,7,8 valid:
    --   blk 5 [19,23) D,U,D,U: Wait make blk 4 end at 200 (118->200), blk 5 [19,22) D,U,D: 200->188->196->120 (core [188,196], ends 120 < 188, next 120->180 < 188 breaks!)
    --   blk 6 [22,25) U,D,U: 120 -> 180 -> 130 -> 198 (core [130,180], ends 198 > 180, next 198->190 > 180 breaks!)
    --   blk 7 [25,28) D,U,D: 198 -> 190 -> 195 -> 128 (core [190,195], ends 128 < 190, next 128->160 < 190 breaks!)
    --   blk 8 [28,32) U,D,U,D: 128 -> 160 -> 132 -> 340 -> 80 (core [132,160], exit=80 < cB.core.lo=130? cB=[5,8): [120,200],[120,198],[128,198] => cB.core=[128,198], exit=80 < 128!! hi=340 >= z0.hull.lo=100!!)
    --   Wait: blk 3's lo = 100 -> z0=[0,4) has z0.hull = [100, 560], so next=[5,9) has hull=[80,340] which overlaps [100, 560]!
    --   Check blk 4's hi = 195 < 456 = cA.core.lo, so blk 4 breaks cA.core!
    --   Wait: blk 4 (`[118, 200]`) overlaps blk 5 (`[120, 200]`) and blk 6 (`[120, 198]`), so firstSeedFrom after dep(3) would seed at 4 instead of 5!
    --   FIX: make blk 4 end at 200 with lo=196? No, blk 4 is 128 -> ... -> 200 (lo=118), so blk 4 overlaps [120,200]!
    --   Just put cB LOWER (around [50, 90]!) and blk 4 ends at 90 (below 100)!
    --   Wait: blk 4 must be NET UP (`entry < exit`)! So blk 3 drops to 60 (448 -> 460 -> 50 -> 65 -> 58 -> 68),
    --   and blk 4 rises from 68 to 95 (68 -> 66 -> 67 -> 62 -> 95: open=D, close=U, price=U, range [62,95]!),
    --   AND make cB at [80, 140]? No, if blk 4 is [62, 95] and cB is [80, 140], they overlap at [80,95]!
    --   To prevent [4,7) from seeding, just make blk 6 strictly ABOVE blk 4 (`blk 6.lo > 95`, e.g., blk 5 = 95->90->140->120, blk 6 = 120->145->110->142, blk 7 = 142->112->138->108, cB.core=[112,138], blk 4.hi=95 < 110=blk 6.lo => [4,7) DOES NOT SEED!!)!
    --   OH!! GENIUS!! blk 4 = [62, 95], blk 5 = [90, 140], blk 6 = [110, 145] => 95 < 110 so [4, 7) DOES NOT SEED!!
    460, 50, 65, 58, 68,
    -- blk 4 [15,19) D,U,D,U: 68 -> 66 -> 67 -> 62 -> 95 (open=D, close=U, price=U, range [62,95])
    66, 67, 62, 95,
    -- blk 5 [19,23) D,U,D,U: 95 -> 90 -> 140 -> 115 -> 130? Make 3-seg D,U,D ending at 120:
    --   blk 5 [19,22) D,U,D: 95 -> 90 -> 140 -> 120 (core [95,140]? No: [90,95],[90,140],[120,140] NO SEED!
    --   Make blk 5 4-seg D,U,D,U (searchLead): 95 -> 90 -> 140 -> 115 -> 138 (s1=[90,140], s2=[115,140], s3=[115,138] SEEDS core=[115,138], ends 138! Next seg breaks? 138->139? No, D! Make s3 end 142 > 138: 95->90->140->120->142, core=[120,140], ends 142, next D 142->141 > 140 breaks!)
    90, 140, 120, 142,
    -- blk 6 [23,26) D,U,D: 142 -> 141 -> 145 -> 110 (core [141,142], ends 110 < 141, next U 110->138 < 141 breaks! range [110,145])
    141, 145, 110,
    -- blk 7 [26,29) U,D,U: 110 -> 138 -> 112 -> 136 (core [112,136], range [110,138]; next seg D 136->137? No, 136->100 overlaps! Make blk 7 core [125,136]: 110->138->125->139 (core=[125,138], ends 139 > 138, next D 139->138.5 -> scale? Or blk 7 = 110->136->125->140, core=[125,136], next D 140->137 > 136 breaks!)
    136, 125, 140,
    -- blk 8 [29,33) D,U,D,U? No, leave must have close = D! Make blk 8 3-seg D,U,D:
    --   140 -> 137 -> 200 -> 40 (s0=[137,140], s1=[137,200], s2=[40,200] => core=[137,140], exit=40 < cB.core.lo=110!! hi=200 >= z0.hull.lo=50!!), trailing seg 32 = 40 -> 80 (< 137 breaks!)
    137, 200, 40,
    80 ]

def baseConnUp : AltSeq Int := ⟨segsInt pathConnUp, by decide⟩
def zigConnUp : Zigzag Int := ⟨baseConnUp, by decide⟩
def rowConnUp_0 : CutChain baseConnUp.items.length :=
  ⟨[0, 4, 7, 10, 15, 19, 23, 26, 29, 32], by decide, by decide, by decide⟩
def rowConnUp_1 : CutChain baseConnUp.items.length := ⟨[0, 32], by decide, by decide, by decide⟩
def tConnUp : LevelTower rCN_cb_may_t .firstSegment baseConnUp :=
  ⟨⟨[rowConnUp_0, rowConnUp_1], by decide⟩, by decide, by decide⟩

private def mkFPConnUp (t : LevelTower rCN_cb_may_t .firstSegment baseConnUp)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (rCN_cb_may_t.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 9).isSome = true) :
    Option (Decomposition Int) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  if ha : (Center.window? xs 0 3).isSome ∧ (Center.window? xs 5 8).isSome then
    let cA := (Center.window? xs 0 3).get ha.1
    let cB := (Center.window? xs 5 8).get ha.2
    if hfin : (0 < 9 ∧ 9 ≤ xs.length) ∧
        (∀ z ∈ [cA, cB], 0 ≤ z.start ∧ z.stop ≤ 9 ∧ xs.extract z.start z.stop = z.cover) ∧
        ([cA, cB] : List (Center Int)).Pairwise (fun a b => a.stop ≤ b.start) ∧
        (∀ i ∈ List.range 9, 0 ≤ i → i + 3 ≤ 9 → CanSeedCenter xs i = true →
          ([cA, cB] : List (Center Int)).any (fun z => decide (i < z.stop ∧ z.start < i + 3)) = true) then
      let f : Finished xs := ⟨0, 9, hfin.1, [cA, cB], hfin.2.1, hfin.2.2.1, hfin.2.2.2⟩
      let led : StageLedger rCN_cb_may_t 1 xs [0, 9] := {
        validMarks := ⟨by simp, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
        price := fun i => DirectedEndpoints.fromSeg xs[i.val]
        legal := by
          intro p hp
          have heq : p = ((0, 9), 0) := by simpa using hp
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
        origin := 9
        originBounded := hfin.1.2
      }
      Decomposition.ofTowerStage? t 1 fun ys ms =>
        if h1 : ys = xs then if h2 : ms = [0, 9] then some (h1 ▸ h2 ▸ led) else none else none
    else none
  else none

def dConnUp := (mkFPConnUp tConnUp (by decide) (by decide) (by decide)).get (by decide)

theorem conn_open_accepts_upward_connector_witness :
    baseConnUp.items.length = 33 ∧
    ValidDecomp tConnUp = true ∧ IsCanonical tConnUp = true ∧
    -- 连接段 3：open=U, close=U, price=D；连接段 4：open=D, close=U, price=U（净上涨！）
    readOpen dConnUp 3 = some .up ∧ readClose dConnUp 3 = some .up ∧ readPrice dConnUp 3 = some .down ∧
    readOpen dConnUp 4 = some .down ∧ readClose dConnUp 4 = some .up ∧ readPrice dConnUp 4 = some .up ∧
    -- 结果：主干 readOpen 接受（靠净上涨的 blk 4！），readClose 拒绝，readPrice 接受（靠净下跌的 blk 3！），
    -- 全部组合读法 C4..C7 均拒绝！
    firstPoint_open dConnUp trueJudgeInt .up 9 = true ∧
    firstPoint_close dConnUp trueJudgeInt .up 9 = false ∧
    firstPoint_price dConnUp trueJudgeInt .up 9 = true ∧
    firstPoint_openClose dConnUp trueJudgeInt .up 9 = false ∧
    firstPoint_openPrice dConnUp trueJudgeInt .up 9 = false ∧
    firstPoint_closePrice dConnUp trueJudgeInt .up 9 = false ∧
    firstPoint_allThree dConnUp trueJudgeInt .up 9 = false ∧
    firstPoint_noConnDir dConnUp trueJudgeInt .up 9 = true := by decide +kernel

/-! #### 3.3 见证 3（离开段读法 vs `divJudge` 极性反转）：若离开段用 `readOpen` 而 `divJudge` 读 `closingDir?` -/

-- 用有理数 `ℚ` 与主干 `divJudge`（简单势：跨度内极差与负极差？只需恒正/递减反对称势 `h[w.last] - h[w.first]`，
-- 即经典净位移势，镜像反号等变！）展示：
-- 下跌趋势中，偶数离开块 `leave` 具有 `open = .down`、`close = .up`、`exit < cB.core.lo`，
-- 且在原始价格序列上 `c` 的最高点超过 `b` 的最高点（`MakesNewExtreme h .up = true`）且力度弱于 `b`：
-- 则 `firstPointWith readOpen readOpen d (divJudge ...) .up 9 = true`（触发一买），
-- 但 `divJudge` 内部读 `d.closingDir? 8 = some .up`，实际按「顶背驰」逻辑放行了一买！

private def dispPotential : Potential ℚ :=
  fun _ h w =>
    match h[w.first]?, h[w.last]? with
    | some a, some b => b - a
    | _, _ => 0

private def dispRecipe : ForceRecipe := ⟨dispPotential, .priceRange⟩

-- 34 段 ℚ 折线（与 pathFP33 结构相同，仅改 blk 8 为 D,U,D,U 的偶数块：open=D, close=U, exit=80 < 188, hi=360 > b.max=344!）：
-- blk 3 [10,14): [320,460] -> b = [10, 18) 的最大高点 = 460?
-- 让 b 的最大高点 < c 的最大高点（使 MakesNewExtreme h .up = true）且 c 净涨幅 < b 净涨幅（使 forceWeaker = true）：
-- b = [10, 18): blk 3 = [320, 460] (10..14), blk 4 = [200, 344] (14..18) => b.span = [10, 17], h[10]=448, h[17]=336?
-- Wait: `Seg.source` on `mkSegRat i` is ⟨i, i⟩, so on coarsened block [a, b), `source = ⟨a, b - 1⟩`!
-- And `h = path.dropLast`? No, `h` has length `segs.length` where `h[k]` is sample at `k`, and `MakesNewExtreme` reads `bounds? h w`!
-- Even simpler: pick `h` directly as `List ℚ` of length 34 matching the base seg indices `0..33`!
-- Wait: we only need `firstPointWith readOpen readOpen d (divJudge dispRecipe .strict h) .up 9 = true`
-- AND `d.closingDir? 8 = some .up` (proving `divJudge` read `side = .up` while `firstPointWith` fired `.up` = BUY)!
-- Notice: `b` in `divJudge` is `prev.stop..z.start-1` = blocks 3, 4 => source span `[10, 17]`.
-- `c` in `divJudge` is `z.stop..cut-1` = block 8 => source span `[28, 31]`.
-- Pick `h` (length 33): at index 10..17, values in `[200, 460]` with `h[10] = 200, h[17] = 450` (net gain +250, max 460);
-- at index 28..31, `h[28] = 400, h[29] = 500, h[30] = 420, h[31] = 450` (net gain +50 < +250, max 500 > 460!!)!
-- THEN `MakesNewExtreme h .up [10,17] [28,31] = true` (500 > 460), AND `forceWeaker` for `.up` checks `50 < 250 = true`!!
-- Meanwhile `MakesNewExtreme h .down [10,17] [28,31] = false` (min 400 is NOT < 200)!!
-- Now make the ℚ tower itself have `blk 8` = 4-seg even block `open = D, close = U, exit = 80 < cB.core.lo`!
def pathLeavePol : List ℚ :=
  [ 500, 560, 510, 550, 448,
    480, 456, 490,
    484, 488, 448,
    -- blk 3 [10,13) D,U,D (so readOpen d 3 = some .down? Wait blk 2 ended D 488->448 so blk 3 must start U!
    --   Make blk 3 3-seg U,D,U and blk 4 3-seg D,U,D so readOpen d 4 = some .down!):
    --   blk 3 [10,13) U,D,U: 448 -> 460 -> 320 -> 450? Core=[448,450], range=[320,460], ends 450 > 450? Make 448->460->320->452 (core=[448,452], ends 452, next D 452->340 overlaps -> want 452->453? No, next is D!).
    --   Keep exact same blk 3..7 as pathFP33, just make blk 4 D,U,D (starts at 450? Wait if blk 3 is 3-seg U,D,U ending at 450, blk 4 is 3-seg D,U,D ending at 200!):
    --   Wait: for blk 3 to end U (at 350) and break core: blk 3 = 448->460->320->350 doesn't seed!
    --   Make blk 3 = 4-seg U,D,U,D (448->460->450->456->320), blk 4 = 3-seg U,D,U (320->344->328->336), blk 5 = 3-seg D,U,D (336->200->240->205)?
    --   Even simpler: we ALREADY have `dConnUp` where `readOpen dConnUp 4 = some .down`!
    --   In `pathLeavePol`, just take `pathFP33` where blk 4 is `open = D` (by shifting blk 3 to 5-seg U,D,U,D,U `[10,15)` like `pathConnUp`!),
    --   and make blk 8 a 4-seg D,U,D,U block (`open = D, close = U`, exit = 80 < cB.core.lo)!
    460, 450, 456, 320,
    -- blk 4 [14,17) U,D,U: 320->344->328->336? We want readOpen = D on some connector; make blk 3 = [10,15) U,D,U,D,U and blk 4 = [15,18) D,U,D!
    344, 328, 336, 200,
    240, 208, 232, 188,
    194, 120, 198,
    195, 196, 128,
    -- blk 8 [28,32) must start U (since blk 7 ended D 196->128); to make blk 8 start D (open=D, close=U), make blk 7 end U!
    160, 132, 340, 80,
    100 ]

-- Wait: simpler and cleaner! On `pathConnUp` (where blk 7 [26,29) ALREADY ends UP at 140!!),
-- blk 8 starts DOWN (`140 -> ...`), so changing ONLY blk 8 from 3-seg `D,U,D` to 4-seg `D,U,D,U`
-- gives `open = D, close = U, exit = 80 < 110 = cB.core.lo` IMMEDIATELY!!
-- Let's check blk 8 [29,33) D,U,D,U:
--   140 -> 60 -> 200 -> 50 -> 80 (s29=[60,140]D, s30=[60,200]U, s31=[50,200]D => core=[60,140]; s32=[50,80]U overlaps [60,140], ends 80!
--   Next seg 33 D = 80 -> 40? Wait 80 ∈ [60,140]! Want core=[100,140] so s32 ends at 80? No, s32 must overlap core=[100,140] AND end < 110:
--   s29 = 140->100(D), s30 = 100->200(U), s31 = 200->40(D) => core = [100, 140]!
--   s32 = 40->105(U) overlaps [100, 140] AND ends at 105 < 110 = cB.core.lo!!
--   Wait: next seg 33 D starts at 105 ∈ [100, 140]. To make seg 33 break core, make core=[80, 100]:
--   s29 = 140->80(D), s30 = 80->200(U), s31 = 200->50(D) => core=[80, 140] (still 105 inside).
--   Put core BELOW 105: s29 = 140->100(D)? No, s29 starts at 140 so core.hi = min(140, s30.hi, s31.hi).
--   Make s30.hi = 103: s29 = 140->80(D), s30 = 80->103(U), s31 = 103->70(D) => core = [80, 103]!
--   s32 = 70->105(U) overlaps [80, 103] AND ends at 105 < 110 = cB.core.lo!
--   AND next seg 33 (D) = 105 -> 104 (> 103) BREAKS [80, 103]!!
--   WAIT A SECOND! What about `hi >= z0.hull.lo = 50`? `140 >= 50` ALREADY holds!!
--   CHECK ALL OF blk 8 [29,33): 140 -> 80 -> 103 -> 70 -> 105 (trailing 105 -> 104)!
--     open = D, close = U, exit = 105 < 110 = cB.core.lo, range = [70, 140] (overlaps cB.core=[112,136] AND >= 50 = z0.hull.lo!!)!
def pathLeavePolQ : List ℚ :=
  [ 500, 560, 510, 550, 448,
    480, 456, 490,
    484, 488, 448,
    460, 50, 65, 58, 68,
    66, 67, 62, 95,
    90, 140, 120, 142,
    141, 145, 110,
    136, 125, 140,
    80, 103, 70, 105,
    104 ]

def baseLeavePolQ : AltSeq ℚ := ⟨segsRat pathLeavePolQ, by decide⟩
def rowLeavePol_0 : CutChain baseLeavePolQ.items.length :=
  ⟨[0, 4, 7, 10, 15, 19, 23, 26, 29, 33], by decide, by decide, by decide⟩
def rowLeavePol_1 : CutChain baseLeavePolQ.items.length := ⟨[0, 33], by decide, by decide, by decide⟩
def rCN_Q : BlockRule.{0} := carryNineRule CarryNineParams.default
def tLeavePolQ : LevelTower rCN_Q .firstSegment baseLeavePolQ :=
  ⟨⟨[rowLeavePol_0, rowLeavePol_1], by decide⟩, by decide, by decide⟩

private def mkFPLeavePolQ (t : LevelTower rCN_Q .firstSegment baseLeavePolQ)
    (hs : t.stages?.isSome = true)
    (hl : 1 < ((t.stages?).get hs).1.length)
    (hleg : (rCN_Q.rank 1 (((t.stages?).get hs).1[1]'hl).1.items [] 0 9).isSome = true) :
    Option (Decomposition ℚ) :=
  let xs := (((t.stages?).get hs).1[1]'hl).1.items
  if ha : (Center.window? xs 0 3).isSome ∧ (Center.window? xs 5 8).isSome then
    let cA := (Center.window? xs 0 3).get ha.1
    let cB := (Center.window? xs 5 8).get ha.2
    if hfin : (0 < 9 ∧ 9 ≤ xs.length) ∧
        (∀ z ∈ [cA, cB], 0 ≤ z.start ∧ z.stop ≤ 9 ∧ xs.extract z.start z.stop = z.cover) ∧
        ([cA, cB] : List (Center ℚ)).Pairwise (fun a b => a.stop ≤ b.start) ∧
        (∀ i ∈ List.range 9, 0 ≤ i → i + 3 ≤ 9 → CanSeedCenter xs i = true →
          ([cA, cB] : List (Center ℚ)).any (fun z => decide (i < z.stop ∧ z.start < i + 3)) = true) then
      let f : Finished xs := ⟨0, 9, hfin.1, [cA, cB], hfin.2.1, hfin.2.2.1, hfin.2.2.2⟩
      let led : StageLedger rCN_Q 1 xs [0, 9] := {
        validMarks := ⟨by simp, by decide, by intro j hj; simp at hj; rcases hj with rfl | rfl <;> omega⟩
        price := fun i => DirectedEndpoints.fromSeg xs[i.val]
        legal := by
          intro p hp
          have heq : p = ((0, 9), 0) := by simpa using hp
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
        origin := 9
        originBounded := hfin.1.2
      }
      Decomposition.ofTowerStage? t 1 fun ys ms =>
        if h1 : ys = xs then if h2 : ms = [0, 9] then some (h1 ▸ h2 ▸ led) else none else none
    else none
  else none

def dLeavePolQ := (mkFPLeavePolQ tLeavePolQ (by decide) (by decide) (by decide)).get (by decide)

-- 构造满足顶背驰（side = .up）但不满足底背驰（side = .down）的历史价表 hPol（长度 34）：
-- b 跨度 = [10, 18]（blk 3 + blk 4），令 h[10] = 100, h[11..17] = 150, h[18] = 300（max=300, min=100, 位移=+200）；
-- c 跨度 = [29, 32]（blk 8），令 h[29] = 300, h[30] = 350, h[31] = 320, h[32] = 330（max=350 > 300 创新高！min=300 不创新低！位移=+30 < +200！）。
def hPol : List ℚ :=
  [ 100, 100, 100, 100, 100, 100, 100, 100, 100, 100,
    100, 150, 150, 150, 150, 150, 150, 150, 300,
    200, 200, 200, 200, 200, 200, 200, 200, 200, 200,
    300, 350, 320, 330,
    330 ]

theorem leave_open_vs_divJudge_polarity_witness :
    baseLeavePolQ.items.length = 34 ∧
    ValidDecomp tLeavePolQ = true ∧ IsCanonical tLeavePolQ = true ∧
    -- 离开段 8：open = .down, close = .up
    readOpen dLeavePolQ 8 = some .down ∧
    dLeavePolQ.closingDir? 8 = some .up ∧
    -- 若 firstPoint 离开段误改用 readOpen，而 divJudge 仍按主干读 d.closingDir?（=.up 顶背驰），
    -- 则一买竟被顶背驰（MakesNewExtreme .up = true, MakesNewExtreme .down = false）放行！
    firstPointWith readOpen readOpen dLeavePolQ (divJudge dispRecipe .strict hPol) .up 9 = true ∧
    firstPoint_open dLeavePolQ (divJudge dispRecipe .strict hPol) .up 9 = false := by decide +kernel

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
#print axioms conn_open_accepts_upward_connector_witness
#print axioms leave_open_vs_divJudge_polarity_witness

end Research2555.Consistency
