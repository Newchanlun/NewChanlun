module

public import Chan.Proofs.RealEndpoints
public import Chan.Proofs.CanonicalTowerExistence

/-!
# `#2500` 首尾端价内核见证与构帧验证

本模块在 `.firstSegment` 起笔方向策略与段内两价 `Seg.entry`/`Seg.exit`（`Seg.priceDir?`）下，
对以下样本给出内核验证（`decide +kernel`，不使用 `sorry`、`admit`、`native_decide` 或新增公理）：

1. 通用历史绑定引理：`pricesQ_historyBoundContig`（自然数折线）与
   `quadSegsQ_historyBoundContig`（满足 `validRawTuple` 校验的 4 点展开样本）。
2. `wit_D4_realEndpoints_divFrame`（5 段逆向块见证 `D4`，仅核验所给的 5 段例子）：
   第 1 层块 `#0` 保持起笔方向 `.up`，同时记录端价 `(1, 0)` 与净方向 `some .down`，
   第 0、1 层均可构造绑定对应折线历史 `hD4` 的 `DivFrame`。
3. `wit_flat_realEndpoints_divFrame`（5 段平端块见证，仅核验所给的 5 段例子）：
   第 1 层块 `#0` 保持起笔方向 `.up` 且 `entry = exit = 4`、`priceDir? = none`，
   背驰离开段判定 `DivGeometry.leaveAt` 在两侧均返回 `false`，且第 0、1 层均可构造 `DivFrame`。
4. `wit_A6_realEndpoints_divFrame`（34 段完整折线见证 `A6`）：
   验证完整 34 段折线的 `.firstSegment` 规范塔、第 1 层存在逆向块及各已实现层可构造 `DivFrame`，
   不是旧的点位判定或旧的前缀窗口判定结果。
5. `wit_A7_realEndpoints_divFrame`（36 段完整折线见证 `A7`）：
   验证完整 36 段折线的 `.firstSegment` 规范塔、第 1 层存在逆向块及各已实现层可构造 `DivFrame`，
   不是旧的点位判定或旧的前缀窗口判定结果。
6. `wit_BTC_realEndpoints_canonical_and_divFrame`（行情秩编码 126 个段摘要 `btcRaw`）：
   在 `.firstSegment` 下对切点 `c0BTC` 与 `c1BTC = [0, 79, 103]` 满足规范塔条件，
   第 1 层块 `#0` 为 `(.up, some .down, 110, 107)`，第 0、1、2 层均可构造绑定 504 点合成历史
   `hBTC`（按每段入口、最低、最高、出口构造，不声称盘中先低后高）的 `DivFrame`。

限定：构出帧不等于接通背驰信号；帧用的是指定段表，不保证是该层的规范切点或完成块账本；
全层真实端点的共端以基底真实共端为前提。
-/

@[expose] public section

namespace ChanTest.Fm2500RealEndpoints

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Proofs.CanonicalTower Chan.Proofs.RealEndpoints
open DivGeometry

/-- 自然数到有理数的严格保序嵌入。 -/
def natToRatEmb : OrderEmb Nat ℚ := ⟨Nat.cast, fun _ _ => Rat.natCast_le_natCast⟩

/-- 默认九段规则（`Type 0`）。 -/
abbrev rC9 : BlockRule.{0} := carryNineRule CarryNineParams.default

private theorem emb_min {P Q : Type _} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (a b : P) :
    f.apply (min a b) = min (f.apply a) (f.apply b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left ((f.le_iff a b).mpr h)]
  · rw [min_eq_right h, min_eq_right ((f.le_iff b a).mpr h)]

private theorem emb_max {P Q : Type _} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (a b : P) :
    f.apply (max a b) = max (f.apply a) (f.apply b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right ((f.le_iff a b).mpr h)]
  · rw [max_eq_left h, max_eq_left ((f.le_iff b a).mpr h)]

private theorem samples_nonempty_local {h : List ℚ} {w : Span} (hl : w.last < h.length) :
    samples h w ≠ [] := by
  intro hem
  have hlen : (samples h w).length = w.last + 1 - w.first := by
    simp [samples, List.extract]
    have := w.ordered
    omega
  rw [hem] at hlen
  have := w.ordered
  simp at hlen
  omega

private theorem bounds_eq_some_iff_local {h : List ℚ} {w : Span} {lo hi : ℚ}
    (hl : w.last < h.length) :
    bounds? h w = some (lo, hi) ↔
      (lo ∈ samples h w ∧ ∀ x ∈ samples h w, lo ≤ x) ∧
      (hi ∈ samples h w ∧ ∀ x ∈ samples h w, x ≤ hi) := by
  unfold bounds?
  have hnot : ¬ (w.last ≥ h.length) := by omega
  simp only [hnot, ↓reduceIte, bind, Option.bind, pure]
  cases hmn : (samples h w).min? with
  | none =>
    exact False.elim (samples_nonempty_local hl (List.min?_eq_none_iff.mp hmn))
  | some m =>
    cases hmx : (samples h w).max? with
    | none =>
      exact False.elim (samples_nonempty_local hl (List.max?_eq_none_iff.mp hmx))
    | some M =>
      have hm_spec := List.min?_eq_some_iff.mp hmn
      have hM_spec := List.max?_eq_some_iff.mp hmx
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨hm_spec, hM_spec⟩
      · rintro ⟨⟨hm_in, hm_le⟩, ⟨hM_in, hM_ge⟩⟩
        exact ⟨le_antisymm (hm_spec.2 lo hm_in) (hm_le m hm_spec.1),
               le_antisymm (hM_ge M hM_spec.1) (hM_spec.2 hi hM_in)⟩

/-- 将自然数折线转为 `Seg ℚ` 列表（每段 `source = ⟨i, i + 1⟩`）。 -/
def pricesQ (ps : List Nat) : List (Seg ℚ) :=
  (prices ps).map (Seg.mapEmb natToRatEmb)

private theorem prices_length (ps : List Nat) : (prices ps).length = ps.length - 1 := by
  simp [prices, List.length_zip, List.length_tail]

private theorem prices_getElem (ps : List Nat) {k : Nat} (hk : k + 1 < ps.length) :
    let a := ps[k]'(by omega)
    let b := ps[k + 1]'hk
    let s := (prices ps)[k]'(by rw [prices_length]; omega)
    s.source = ⟨k, k + 1, Nat.le_succ k⟩ ∧
    s.range.lo = min a b ∧ s.range.hi = max a b ∧
    s.entry = a ∧ s.exit = b := by
  have hget : ((ps.zip ps.tail).zipIdx)[k]'(by simp [List.length_zip, List.length_tail]; omega) =
      ((ps[k]'(by omega), ps[k + 1]'hk), k) := by
    simp [List.getElem_zipIdx, List.getElem_zip, List.getElem_tail]
  have hps : (prices ps)[k]'(by rw [prices_length]; omega) =
      (fun ((a, b), i) =>
        (⟨if a < b then .up else .down,
          ⟨min a b, max a b, (min_le_left _ _).trans (le_max_left _ _)⟩,
          ⟨i, i + 1, by omega⟩,
          a, b,
          ⟨min_le_left a b, le_max_left a b⟩,
          ⟨min_le_right a b, le_max_right a b⟩⟩ : Seg Nat))
        ((ps[k]'(by omega), ps[k + 1]'hk), k) := by
    unfold prices Seg.ofBounds
    rw [List.getElem_map, hget]
  dsimp only
  rw [hps]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 任意自然数折线 `ps` 对应的 `pricesQ ps` 对历史 `ps.map (↑· : ℚ)` 满足 `HistoryBoundContig`。 -/
theorem pricesQ_historyBoundContig (ps : List Nat) :
    HistoryBoundContig (ps.map (fun n : Nat => (n : ℚ))) (pricesQ ps) := by
  set h : List ℚ := ps.map (fun n : Nat => (n : ℚ))
  have hlen_q : (pricesQ ps).length = ps.length - 1 := by
    simp [pricesQ, prices_length]
  have hget_q : ∀ (k : Nat) (hk : k < (pricesQ ps).length),
      let a : ℚ := (ps[k]'(by omega) : ℚ)
      let b : ℚ := (ps[k + 1]'(by omega) : ℚ)
      let s := (pricesQ ps)[k]'hk
      s.source = ⟨k, k + 1, Nat.le_succ k⟩ ∧
      s.range.lo = min a b ∧ s.range.hi = max a b ∧
      s.entry = a ∧ s.exit = b := by
    intro k hk
    have hk' : k + 1 < ps.length := by omega
    have hg := prices_getElem ps hk'
    have hmap : (pricesQ ps)[k]'hk =
        ((prices ps)[k]'(by rw [prices_length]; omega)).mapEmb natToRatEmb := by
      simp [pricesQ]
    rw [hmap]
    refine ⟨hg.1, ?_, ?_, ?_, ?_⟩
    · simp only [Seg.mapEmb, mapBarEmb, hg.2.1]; exact emb_min natToRatEmb _ _
    · simp only [Seg.mapEmb, mapBarEmb, hg.2.2.1]; exact emb_max natToRatEmb _ _
    · simp only [Seg.mapEmb, natToRatEmb, hg.2.2.2.1]
    · simp only [Seg.mapEmb, natToRatEmb, hg.2.2.2.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' := (hget_q i hi).1
    have hj' := (hget_q j hj).1
    rw [hi', hj']
    dsimp only
    omega
  · rw [List.isChain_iff_getElem]
    intro k hk
    have h0 := (hget_q k (by omega)).1
    have h1 := (hget_q (k + 1) hk).1
    rw [h0, h1]
    dsimp only
    omega
  · intro s hs
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
    have hk' : k + 1 < ps.length := by omega
    obtain ⟨hsrc, hlo, hhi, hen, hex⟩ := hget_q k hk
    have hlast_lt : (pricesQ ps)[k].source.last < h.length := by
      rw [hsrc]; simp [h]; omega
    have hfk : h[k]? = some (ps[k]'(by omega) : ℚ) := by
      simp [h, List.getElem?_eq_getElem (by omega : k < ps.length)]
    have hfk1 : h[k + 1]? = some (ps[k + 1]'hk' : ℚ) := by
      simp [h, List.getElem?_eq_getElem hk']
    have hsamp : samples h (pricesQ ps)[k].source =
        [(ps[k]'(by omega) : ℚ), (ps[k + 1]'hk' : ℚ)] := by
      rw [hsrc]
      apply List.ext_getElem
      · simp [samples, List.extract, h]; omega
      · intro m hm _
        simp only [samples, List.extract, List.length_take, List.length_drop, h, List.length_map] at hm
        have hm2 : m = 0 ∨ m = 1 := by omega
        rcases hm2 with rfl | rfl <;> simp [samples, List.extract, h]
    refine ⟨hlast_lt, ?_, ?_, ?_⟩
    · refine (bounds_eq_some_iff_local hlast_lt).mpr ?_
      rw [hsamp, hlo, hhi]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rcases min_choice (ps[k]'(by omega) : ℚ) (ps[k + 1]'hk' : ℚ) with hmin | hmin <;> simp [hmin]
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _
      · rcases max_choice (ps[k]'(by omega) : ℚ) (ps[k + 1]'hk' : ℚ) with hmax | hmax <;> simp [hmax]
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
    · rw [hsrc, hen]; exact hfk
    · rw [hsrc, hex]; exact hfk1

/-- 构造两层塔的辅助函数（`.firstSegment`）。 -/
def mkTwoRowTower {P : Type} [LinearOrder P] (r : BlockRule.{0}) (b : AltSeq P)
    (c0 c1 : CutChain b.items.length)
    (hnest : ∀ j ∈ c1.marks, j ∈ c0.marks)
    (hanch0 : c0.anchoredZero) (hanch1 : c1.anchoredZero)
    (hreal : (realize .firstSegment (Stage.bottom b) [c0.marks, c1.marks]).isSome = true) :
    LevelTower r .firstSegment b :=
  ⟨⟨[c0, c1], by intro p hp; simp at hp; subst hp; exact hnest⟩,
   by intro row hrow; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl; exact hanch0; exact hanch1,
   hreal⟩

/-- 构造一层塔的辅助函数（`.firstSegment`）。 -/
def mkOneRowTower {P : Type} [LinearOrder P] (r : BlockRule.{0}) (b : AltSeq P)
    (c0 : CutChain b.items.length)
    (hanch0 : c0.anchoredZero)
    (hreal : (realize .firstSegment (Stage.bottom b) [c0.marks]).isSome = true) :
    LevelTower r .firstSegment b :=
  ⟨⟨[c0], by simp⟩,
   by intro row hrow; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
      subst hrow; exact hanch0,
   hreal⟩

/-- 取出塔第 1 层段表（若有第 1 层则取 `levels[1]`，若塔深恰为 1 则取 `top`）。 -/
def level1Of {r : BlockRule.{0}} {base : AltSeq Nat} (t : LevelTower r .firstSegment base) :
    List (Seg Nat) :=
  match t.stages? with
  | none => []
  | some (levels, top) =>
    match levels[1]? with
    | some (st, _) => st.items
    | none => if levels.length == 1 then top.items else []

section ConflictAndFlatWitnesses

/-! ### 见证 D4（5 段逆向块例子） -/

def psD4 : List Nat := [1, 3, 2, 3, 0, 1]
def hD4 : List ℚ := psD4.map (fun n : Nat => (n : ℚ))
def altD4 : AltSeq Nat := ⟨prices psD4, by decide +kernel⟩
def altD4Q : AltSeq ℚ := altD4.mapEmb natToRatEmb
def c0D4 : CutChain altD4.items.length :=
  ⟨[0, 4], by decide +kernel, by decide +kernel, by decide +kernel⟩
def towerD4 : LevelTower rC9 .firstSegment altD4 :=
  mkOneRowTower rC9 altD4 c0D4 (by decide +kernel) (by decide +kernel)
def c0D4Q : CutChain altD4Q.items.length :=
  ⟨[0, 4], by decide +kernel, by decide +kernel, by decide +kernel⟩
def towerD4Q : LevelTower rC9 .firstSegment altD4Q :=
  mkOneRowTower rC9 altD4Q c0D4Q (by decide +kernel) (by decide +kernel)

/-- 5 段逆向块见证 `D4`（仅核验所给的 5 段例子）：在 `.firstSegment` 规范塔下，块 `#0 [0, 4)`
保持起笔方向 `.up`，同时记录端价 `(1, 0)` 与净方向 `some .down`，第 0、1 层均可构造绑定折线历史 `hD4` 的
`DivFrame`（构出帧不等于接通背驰信号，帧用指定段表，不保证是规范切点或完成块账本）。 -/
theorem wit_D4_realEndpoints_divFrame :
    ValidDecomp towerD4 = true ∧
    IsLocalCanonical towerD4 = true ∧
    (level1Of towerD4).map (fun s => (s.dir, s.priceDir?, s.entry, s.exit)) =
      [(.up, some .down, 1, 0)] ∧
    ∃ (levels : List (Stage ℚ × List Nat)) (top : Stage ℚ),
      towerD4Q.stages? = some (levels, top) ∧
      levels.length = 1 ∧
      (∀ d st marks, levels[d]? = some (st, marks) →
        ∃ f : DivFrame rC9 d hD4, f.stage.steps = st.items) ∧
      (∃ f : DivFrame rC9 1 hD4, f.stage.steps = top.items) := by
  have hv : ValidDecomp towerD4 = true := by decide +kernel
  have hc : IsLocalCanonical towerD4 = true := by decide +kernel
  have h1 : (level1Of towerD4).map (fun s => (s.dir, s.priceDir?, s.entry, s.exit)) =
      [(.up, some .down, 1, 0)] := by decide +kernel
  obtain ⟨⟨levels, top⟩, hst⟩ := Option.isSome_iff_exists.mp towerD4Q.realized
  have hlen : levels.length = 1 := by
    have hcheck : (towerD4Q.stages?.map fun q => q.1.length) = some 1 := by decide +kernel
    unfold LevelTower.stages? LevelTower.cuts at hcheck
    rw [hst] at hcheck
    exact Option.some.inj hcheck
  have hbase : HistoryBoundContig hD4 altD4Q.items := pricesQ_historyBoundContig psD4
  obtain ⟨hlev, htop⟩ := tower_allStages_divFrame_exists hbase towerD4Q hst
  rw [hlen] at htop
  exact ⟨hv, hc, h1, levels, top, hst, hlen, hlev, htop⟩

/-! ### 平端见证（5 段平端块 `entry = exit` 例子） -/

def psFlat : List Nat := [4, 8, 6, 8, 4, 5]
def hFlat : List ℚ := psFlat.map (fun n : Nat => (n : ℚ))
def altFlat : AltSeq Nat := ⟨prices psFlat, by decide +kernel⟩
def altFlatQ : AltSeq ℚ := altFlat.mapEmb natToRatEmb
def c0Flat : CutChain altFlat.items.length :=
  ⟨[0, 4], by decide +kernel, by decide +kernel, by decide +kernel⟩
def towerFlat : LevelTower rC9 .firstSegment altFlat :=
  mkOneRowTower rC9 altFlat c0Flat (by decide +kernel) (by decide +kernel)
def c0FlatQ : CutChain altFlatQ.items.length :=
  ⟨[0, 4], by decide +kernel, by decide +kernel, by decide +kernel⟩
def towerFlatQ : LevelTower rC9 .firstSegment altFlatQ :=
  mkOneRowTower rC9 altFlatQ c0FlatQ (by decide +kernel) (by decide +kernel)

/-- 5 段平端块见证（仅核验所给的 5 段例子）：在 `.firstSegment` 规范塔下，块 `#0 [0, 4)`
保持起笔方向 `.up`，端价 `entry = exit = 4`、`priceDir? = none`；第 0、1 层均可构造绑定折线历史 `hFlat`
的 `DivFrame`，且在第 1 层 `DivFrame` 上 `DivGeometry.leaveAt` 对任意中枢和任意方向均返回 `false`
（构出帧不等于接通背驰信号，帧用指定段表，不保证是规范切点或完成块账本）。 -/
theorem wit_flat_realEndpoints_divFrame :
    ValidDecomp towerFlat = true ∧
    IsLocalCanonical towerFlat = true ∧
    (level1Of towerFlat).map (fun s => (s.dir, s.priceDir?, s.entry, s.exit)) =
      [(.up, none, 4, 4)] ∧
    ∃ (levels : List (Stage ℚ × List Nat)) (top : Stage ℚ),
      towerFlatQ.stages? = some (levels, top) ∧
      levels.length = 1 ∧
      (∀ d st marks, levels[d]? = some (st, marks) →
        ∃ f : DivFrame rC9 d hFlat, f.stage.steps = st.items) ∧
      (∃ f : DivFrame rC9 1 hFlat, f.stage.steps = top.items ∧
        ∀ (z : Center ℚ) (side : Dir), DivGeometry.leaveAt f.stage z side 0 = false) := by
  have hv : ValidDecomp towerFlat = true := by decide +kernel
  have hc : IsLocalCanonical towerFlat = true := by decide +kernel
  have h1 : (level1Of towerFlat).map (fun s => (s.dir, s.priceDir?, s.entry, s.exit)) =
      [(.up, none, 4, 4)] := by decide +kernel
  obtain ⟨⟨levels, top⟩, hst⟩ := Option.isSome_iff_exists.mp towerFlatQ.realized
  have hlen : levels.length = 1 := by
    have hcheck : (towerFlatQ.stages?.map fun q => q.1.length) = some 1 := by decide +kernel
    unfold LevelTower.stages? LevelTower.cuts at hcheck
    rw [hst] at hcheck
    exact Option.some.inj hcheck
  have hpd_top : top.items[0]?.map Seg.priceDir? = some none := by
    have hcheck : (towerFlatQ.stages?.bind fun q => q.2.items[0]?.map Seg.priceDir?) = some none := by
      decide +kernel
    unfold LevelTower.stages? LevelTower.cuts at hcheck
    rw [hst] at hcheck
    exact hcheck
  have hbase : HistoryBoundContig hFlat altFlatQ.items := pricesQ_historyBoundContig psFlat
  obtain ⟨hlev, htop⟩ := tower_allStages_divFrame_exists hbase towerFlatQ hst
  rw [hlen] at htop
  obtain ⟨f, hfs⟩ := htop
  have hleave : ∀ (z : Center ℚ) (side : Dir), DivGeometry.leaveAt f.stage z side 0 = false := by
    intro z side
    unfold DivGeometry.leaveAt
    rw [hfs]
    cases h0 : top.items[0]? with
    | none => simp
    | some s =>
      rw [h0] at hpd_top
      simp only [Option.map_some, Option.some.injEq] at hpd_top
      cases f.stage.prices? 0 with
      | none => rfl
      | some p => simp [hpd_top]
  exact ⟨hv, hc, h1, levels, top, hst, hlen, hlev, ⟨f, hfs, hleave⟩⟩

/-! ### 完整折线见证 A6（34 段） -/

def psA6 : List Nat :=
  [0, 16, 4, 24, 20, 22, 12, 16, 14, 48, 6, 8, 2, 10, 9, 34, 30, 38,
   35, 40, 30, 34, 31, 44, 38, 40, 30,
   34, 31, 33, 25, 27, 26, 29, 28]
def hA6 : List ℚ := psA6.map (fun n : Nat => (n : ℚ))
def altA6 : AltSeq Nat := ⟨prices psA6, by decide +kernel⟩
def altA6Q : AltSeq ℚ := altA6.mapEmb natToRatEmb
def c0A6 : CutChain altA6.items.length :=
  ⟨[0, 3, 6, 10, 13, 17, 20, 23, 26, 30, 33], by decide +kernel, by decide +kernel, by decide +kernel⟩
def c1A6 : CutChain altA6.items.length :=
  ⟨[0, 10, 30], by decide +kernel, by decide +kernel, by decide +kernel⟩
def towerA6Nat : LevelTower rC9 .firstSegment altA6 :=
  mkTwoRowTower rC9 altA6 c0A6 c1A6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def c0A6Q : CutChain altA6Q.items.length :=
  ⟨[0, 3, 6, 10, 13, 17, 20, 23, 26, 30, 33], by decide +kernel, by decide +kernel, by decide +kernel⟩
def c1A6Q : CutChain altA6Q.items.length :=
  ⟨[0, 10, 30], by decide +kernel, by decide +kernel, by decide +kernel⟩
def towerA6Q : LevelTower rC9 .firstSegment altA6Q :=
  mkTwoRowTower rC9 altA6Q c0A6Q c1A6Q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
/-- 完整 34 段折线见证 `A6`：验证完整折线的 `.firstSegment` 规范塔（`ValidDecomp = true ∧ IsLocalCanonical = true`）、
第 1 层存在逆向块（`s.priceDir? = some s.dir.flip`）及各已实现层（第 0、1、2 层）均可构造绑定折线历史 `hA6`
的 `DivFrame`；本定理不验证旧的点位判定或旧的前缀窗口判定结果，构出帧不等于接通背驰信号，
帧用指定段表而非规范切点或完成块账本。 -/
theorem wit_A6_realEndpoints_divFrame :
    ValidDecomp towerA6Nat = true ∧
    IsLocalCanonical towerA6Nat = true ∧
    (level1Of towerA6Nat).any (fun s => s.priceDir? == some s.dir.flip) = true ∧
    ∃ (levels : List (Stage ℚ × List Nat)) (top : Stage ℚ),
      towerA6Q.stages? = some (levels, top) ∧
      (∀ d st marks, levels[d]? = some (st, marks) →
        ∃ f : DivFrame rC9 d hA6, f.stage.steps = st.items) ∧
      (∃ f : DivFrame rC9 levels.length hA6, f.stage.steps = top.items) := by
  have hv : ValidDecomp towerA6Nat = true := by decide +kernel
  have hc : IsLocalCanonical towerA6Nat = true := by decide +kernel
  have hrev : (level1Of towerA6Nat).any (fun s => s.priceDir? == some s.dir.flip) = true := by
    decide +kernel
  obtain ⟨⟨levels, top⟩, hst⟩ := Option.isSome_iff_exists.mp towerA6Q.realized
  have hbase : HistoryBoundContig hA6 altA6Q.items := pricesQ_historyBoundContig psA6
  obtain ⟨hlev, htop⟩ := tower_allStages_divFrame_exists hbase towerA6Q hst
  exact ⟨hv, hc, hrev, levels, top, hst, hlev, htop⟩

/-! ### 完整折线见证 A7（36 段） -/

def psA7 : List Nat :=
  [0, 16, 4, 24, 20, 22, 12, 16, 14, 48, 6, 8, 2, 10, 9, 34, 30, 38,
   35, 40, 30, 34, 31, 44, 38, 40, 30, 34, 31, 54, 48, 50, 42, 44, 43, 47, 46]
def hA7 : List ℚ := psA7.map (fun n : Nat => (n : ℚ))
def altA7 : AltSeq Nat := ⟨prices psA7, by decide +kernel⟩
def altA7Q : AltSeq ℚ := altA7.mapEmb natToRatEmb
def c0A7 : CutChain altA7.items.length :=
  ⟨[0, 3, 6, 10, 13, 17, 20, 23, 26, 29, 32, 35], by decide +kernel, by decide +kernel, by decide +kernel⟩
def c1A7 : CutChain altA7.items.length :=
  ⟨[0, 10, 29], by decide +kernel, by decide +kernel, by decide +kernel⟩
def towerA7Nat : LevelTower rC9 .firstSegment altA7 :=
  mkTwoRowTower rC9 altA7 c0A7 c1A7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def c0A7Q : CutChain altA7Q.items.length :=
  ⟨[0, 3, 6, 10, 13, 17, 20, 23, 26, 29, 32, 35], by decide +kernel, by decide +kernel, by decide +kernel⟩
def c1A7Q : CutChain altA7Q.items.length :=
  ⟨[0, 10, 29], by decide +kernel, by decide +kernel, by decide +kernel⟩
def towerA7Q : LevelTower rC9 .firstSegment altA7Q :=
  mkTwoRowTower rC9 altA7Q c0A7Q c1A7Q (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
/-- 完整 36 段折线见证 `A7`：验证完整折线的 `.firstSegment` 规范塔（`ValidDecomp = true ∧ IsLocalCanonical = true`）、
第 1 层存在逆向块及各已实现层（第 0、1、2 层）均可构造绑定折线历史 `hA7` 的 `DivFrame`；
本定理不验证旧的点位判定或旧的前缀窗口判定结果，构出帧不等于接通背驰信号，
帧用指定段表而非规范切点或完成块账本。 -/
theorem wit_A7_realEndpoints_divFrame :
    ValidDecomp towerA7Nat = true ∧
    IsLocalCanonical towerA7Nat = true ∧
    (level1Of towerA7Nat).any (fun s => s.priceDir? == some s.dir.flip) = true ∧
    ∃ (levels : List (Stage ℚ × List Nat)) (top : Stage ℚ),
      towerA7Q.stages? = some (levels, top) ∧
      (∀ d st marks, levels[d]? = some (st, marks) →
        ∃ f : DivFrame rC9 d hA7, f.stage.steps = st.items) ∧
      (∃ f : DivFrame rC9 levels.length hA7, f.stage.steps = top.items) := by
  have hv : ValidDecomp towerA7Nat = true := by decide +kernel
  have hc : IsLocalCanonical towerA7Nat = true := by decide +kernel
  have hrev : (level1Of towerA7Nat).any (fun s => s.priceDir? == some s.dir.flip) = true := by
    decide +kernel
  obtain ⟨⟨levels, top⟩, hst⟩ := Option.isSome_iff_exists.mp towerA7Q.realized
  have hbase : HistoryBoundContig hA7 altA7Q.items := pricesQ_historyBoundContig psA7
  obtain ⟨hlev, htop⟩ := tower_allStages_divFrame_exists hbase towerA7Q hst
  exact ⟨hv, hc, hrev, levels, top, hst, hlev, htop⟩

end ConflictAndFlatWitnesses

section RealMarketBTC

/-- 行情秩编码的 126 个段摘要 `(entry, exit, lo, hi, dir)`（BTC 1m，sha256 `774bcd091634ac4ccbd370da2221646f39bc369dec007beb5b67e0f8cfa784eb`）。 -/
def btcRaw : List (Nat × Nat × Nat × Nat × Dir) := [
  (110, 177, 110, 177, .up),
  (194, 164, 164, 194, .down),
  (187, 193, 187, 194, .up),
  (193, 107, 107, 193, .down),
  (107, 161, 107, 161, .up),
  (161, 137, 84, 172, .down),
  (60, 163, 60, 163, .up),
  (136, 102, 98, 147, .down),
  (102, 143, 102, 143, .up),
  (143, 91, 91, 175, .down),
  (91, 118, 82, 126, .up),
  (118, 22, 22, 118, .down),
  (22, 62, 12, 62, .up),
  (62, 10, 10, 78, .down),
  (10, 44, 3, 44, .up),
  (44, 21, 21, 44, .down),
  (21, 65, 16, 65, .up),
  (65, 28, 28, 65, .down),
  (28, 64, 28, 64, .up),
  (64, 40, 24, 88, .down),
  (40, 63, 36, 66, .up),
  (63, 52, 45, 79, .down),
  (52, 70, 52, 71, .up),
  (70, 35, 35, 73, .down),
  (35, 51, 35, 53, .up),
  (51, 26, 26, 51, .down),
  (26, 29, 16, 46, .up),
  (29, 20, 20, 42, .down),
  (20, 23, 7, 23, .up),
  (23, 15, 8, 27, .down),
  (1, 38, 1, 38, .up),
  (6, 2, 0, 18, .down),
  (2, 9, 2, 9, .up),
  (9, 5, 4, 9, .down),
  (5, 19, 5, 19, .up),
  (19, 17, 11, 47, .down),
  (17, 30, 14, 34, .up),
  (30, 13, 13, 30, .down),
  (13, 57, 13, 57, .up),
  (57, 31, 31, 57, .down),
  (31, 56, 31, 56, .up),
  (56, 33, 33, 56, .down),
  (33, 43, 25, 48, .up),
  (100, 32, 32, 100, .down),
  (80, 112, 74, 112, .up),
  (112, 69, 69, 112, .down),
  (69, 89, 69, 89, .up),
  (89, 39, 39, 108, .down),
  (39, 68, 37, 77, .up),
  (68, 55, 49, 72, .down),
  (55, 85, 50, 85, .up),
  (85, 41, 41, 85, .down),
  (41, 75, 41, 75, .up),
  (75, 59, 58, 75, .down),
  (59, 93, 59, 94, .up),
  (93, 61, 61, 105, .down),
  (61, 104, 61, 104, .up),
  (104, 87, 83, 104, .down),
  (87, 103, 76, 103, .up),
  (103, 81, 81, 103, .down),
  (81, 176, 81, 176, .up),
  (176, 130, 130, 176, .down),
  (130, 171, 130, 171, .up),
  (171, 127, 127, 171, .down),
  (127, 150, 113, 167, .up),
  (150, 140, 133, 160, .down),
  (140, 157, 131, 158, .up),
  (157, 131, 131, 165, .down),
  (131, 155, 109, 155, .up),
  (192, 129, 129, 192, .down),
  (101, 191, 101, 191, .up),
  (150, 116, 114, 168, .down),
  (116, 142, 97, 142, .up),
  (142, 92, 92, 142, .down),
  (92, 155, 90, 155, .up),
  (155, 152, 122, 170, .down),
  (152, 159, 125, 184, .up),
  (159, 121, 121, 159, .down),
  (121, 154, 121, 154, .up),
  (154, 120, 120, 154, .down),
  (120, 174, 120, 174, .up),
  (174, 151, 144, 181, .down),
  (111, 179, 111, 179, .up),
  (141, 54, 54, 146, .down),
  (54, 106, 54, 106, .up),
  (106, 86, 67, 117, .down),
  (86, 119, 86, 119, .up),
  (119, 99, 99, 128, .down),
  (99, 132, 95, 134, .up),
  (132, 124, 96, 169, .down),
  (124, 162, 115, 162, .up),
  (162, 135, 135, 173, .down),
  (135, 166, 135, 166, .up),
  (166, 123, 123, 166, .down),
  (123, 183, 123, 183, .up),
  (183, 149, 148, 183, .down),
  (149, 178, 139, 180, .up),
  (178, 153, 153, 185, .down),
  (153, 182, 153, 182, .up),
  (182, 145, 138, 186, .down),
  (145, 189, 145, 189, .up),
  (189, 156, 156, 189, .down),
  (156, 221, 156, 221, .up),
  (221, 195, 195, 221, .down),
  (195, 202, 195, 202, .up),
  (202, 199, 196, 219, .down),
  (199, 218, 199, 218, .up),
  (218, 204, 204, 218, .down),
  (204, 217, 204, 217, .up),
  (217, 203, 203, 220, .down),
  (203, 205, 190, 227, .up),
  (205, 200, 188, 213, .down),
  (200, 210, 200, 211, .up),
  (210, 198, 198, 212, .down),
  (198, 208, 198, 208, .up),
  (208, 197, 197, 214, .down),
  (197, 209, 197, 209, .up),
  (209, 206, 201, 215, .down),
  (206, 215, 206, 216, .up),
  (215, 207, 207, 222, .down),
  (207, 229, 207, 229, .up),
  (229, 226, 223, 229, .down),
  (226, 230, 224, 230, .up),
  (230, 225, 225, 231, .down),
  (225, 232, 225, 232, .up),
  (232, 228, 228, 232, .down)
]

/-- 合法性检查谓词：起止价落入 `[lo, hi]`。 -/
def validRawTuple (t : Nat × Nat × Nat × Nat × Dir) : Bool :=
  let (en, ex, lo, hi, _) := t
  decide (lo ≤ hi ∧ lo ≤ en ∧ en ≤ hi ∧ lo ≤ ex ∧ ex ≤ hi)

/-- 测试助手：将满足 `validRawTuple` 前提的元组转为 4 槽跨度 `⟨4 * k, 4 * k + 3⟩` 的 `Seg Nat`。
对非法元组它不报错而是返回零价替代段（`range = [0, 0]`、`entry = exit = 0`），因此不可作为任意实测数据的无损入口；
实际行情见证通过内核检查 `btcRaw.all validRawTuple = true` 确保未走替代分支。 -/
def mkQuadSeg (t : Nat × Nat × Nat × Nat × Dir) (k : Nat) : Seg Nat :=
  let (en, ex, lo, hi, d) := t
  if h : lo ≤ hi ∧ lo ≤ en ∧ en ≤ hi ∧ lo ≤ ex ∧ ex ≤ hi then
    ⟨d, ⟨lo, hi, h.1⟩, ⟨4 * k, 4 * k + 3, by omega⟩, en, ex,
      ⟨h.2.1, h.2.2.1⟩, ⟨h.2.2.2.1, h.2.2.2.2⟩⟩
  else
    ⟨d, ⟨0, 0, le_rfl⟩, ⟨4 * k, 4 * k + 3, by omega⟩, 0, 0,
      ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

/-- 由元组列经 `mkQuadSeg` 构造 `List (Seg Nat)`（未通过 `validRawTuple` 的条目会落入零价替代段）。 -/
def quadSegs (rs : List (Nat × Nat × Nat × Nat × Dir)) : List (Seg Nat) :=
  rs.zipIdx.map fun (t, k) => mkQuadSeg t k

/-- 由元组列经 `quadSegs` 构造有理数段表（依赖 `validRawTuple` 前提以排除替代分支）。 -/
def quadSegsQ (rs : List (Nat × Nat × Nat × Nat × Dir)) : List (Seg ℚ) :=
  (quadSegs rs).map (Seg.mapEmb natToRatEmb)

/-- 为每条元组按入口、最低、最高、出口顺序构造 4 个连续点 `[entry, lo, hi, exit]`，
拼接为长度 `4 * rs.length` 的合成历史 `List ℚ`（供构帧核验使用，不声称盘中先低后高）。 -/
def quadHistory (rs : List (Nat × Nat × Nat × Nat × Dir)) : List ℚ :=
  rs.flatMap fun (en, ex, lo, hi, _) => [(en : ℚ), (lo : ℚ), (hi : ℚ), (ex : ℚ)]

private theorem quadHistory_length (rs : List (Nat × Nat × Nat × Nat × Dir)) :
    (quadHistory rs).length = 4 * rs.length := by
  induction rs with
  | nil => simp [quadHistory]
  | cons r tl ih =>
    rcases r with ⟨en, ex, lo, hi, d⟩
    simp [quadHistory] at ih ⊢
    omega

private theorem quadHistory_getElem (rs : List (Nat × Nat × Nat × Nat × Dir)) {k : Nat}
    (hk : k < rs.length) :
    let (en, ex, lo, hi, _) := rs[k]
    (quadHistory rs)[4 * k]'(by rw [quadHistory_length]; omega) = (en : ℚ) ∧
    (quadHistory rs)[4 * k + 1]'(by rw [quadHistory_length]; omega) = (lo : ℚ) ∧
    (quadHistory rs)[4 * k + 2]'(by rw [quadHistory_length]; omega) = (hi : ℚ) ∧
    (quadHistory rs)[4 * k + 3]'(by rw [quadHistory_length]; omega) = (ex : ℚ) := by
  induction rs generalizing k with
  | nil => simp at hk
  | cons r tl ih =>
    rcases r with ⟨en, ex, lo, hi, d⟩
    cases k with
    | zero => simp [quadHistory]
    | succ k' =>
      have hk' : k' < tl.length := by simp at hk; omega
      have hrec := ih hk'
      dsimp only
      rcases htk : tl[k'] with ⟨en', ex', lo', hi', d'⟩
      rw [htk] at hrec
      simp only [List.getElem_cons_succ, htk]
      refine ⟨?_, ?_, ?_, ?_⟩
      · have h0 : ([(en : ℚ), (lo : ℚ), (hi : ℚ), (ex : ℚ)] ++ quadHistory tl)[4 * (k' + 1)]'(by simp [quadHistory_length]; omega) =
            (quadHistory tl)[4 * k']'(by rw [quadHistory_length]; omega) := by
          rw [List.getElem_append_right (by simp; omega)]
          congr 1
        exact h0.trans hrec.1
      · have h1 : ([(en : ℚ), (lo : ℚ), (hi : ℚ), (ex : ℚ)] ++ quadHistory tl)[4 * (k' + 1) + 1]'(by simp [quadHistory_length]; omega) =
            (quadHistory tl)[4 * k' + 1]'(by rw [quadHistory_length]; omega) := by
          rw [List.getElem_append_right (by simp; omega)]
          congr 1
        exact h1.trans hrec.2.1
      · have h2 : ([(en : ℚ), (lo : ℚ), (hi : ℚ), (ex : ℚ)] ++ quadHistory tl)[4 * (k' + 1) + 2]'(by simp [quadHistory_length]; omega) =
            (quadHistory tl)[4 * k' + 2]'(by rw [quadHistory_length]; omega) := by
          rw [List.getElem_append_right (by simp; omega)]
          congr 1
        exact h2.trans hrec.2.2.1
      · have h3 : ([(en : ℚ), (lo : ℚ), (hi : ℚ), (ex : ℚ)] ++ quadHistory tl)[4 * (k' + 1) + 3]'(by simp [quadHistory_length]; omega) =
            (quadHistory tl)[4 * k' + 3]'(by rw [quadHistory_length]; omega) := by
          rw [List.getElem_append_right (by simp; omega)]
          congr 1
        exact h3.trans hrec.2.2.2

/-- 任意通过 `validRawTuple` 校验的元组列，其 4 点展开历史与段表精确满足 `HistoryBoundContig`。 -/
theorem quadSegsQ_historyBoundContig (rs : List (Nat × Nat × Nat × Nat × Dir))
    (hvalid : rs.all validRawTuple = true) :
    HistoryBoundContig (quadHistory rs) (quadSegsQ rs) := by
  set h := quadHistory rs
  have hlen_q : (quadSegsQ rs).length = rs.length := by simp [quadSegsQ, quadSegs]
  have hget_q : ∀ (k : Nat) (hk : k < (quadSegsQ rs).length),
      let (en, ex, lo, hi, _) := rs[k]'(by omega)
      let s := (quadSegsQ rs)[k]'hk
      s.source = ⟨4 * k, 4 * k + 3, by omega⟩ ∧
      s.range.lo = (lo : ℚ) ∧ s.range.hi = (hi : ℚ) ∧
      s.entry = (en : ℚ) ∧ s.exit = (ex : ℚ) ∧
      (lo : ℚ) ≤ (en : ℚ) ∧ (en : ℚ) ≤ (hi : ℚ) ∧
      (lo : ℚ) ≤ (ex : ℚ) ∧ (ex : ℚ) ≤ (hi : ℚ) ∧ (lo : ℚ) ≤ (hi : ℚ) := by
    intro k hk
    have hk' : k < rs.length := by omega
    have hv : validRawTuple rs[k] = true := List.all_eq_true.mp hvalid rs[k] (List.getElem_mem hk')
    rcases hrk : rs[k] with ⟨en, ex, lo, hi, d⟩
    rw [hrk] at hv
    have hv1 : lo ≤ hi ∧ lo ≤ en ∧ en ≤ hi ∧ lo ≤ ex ∧ ex ≤ hi := of_decide_eq_true hv
    have hmap : (quadSegsQ rs)[k]'hk = (mkQuadSeg rs[k] k).mapEmb natToRatEmb := by
      simp [quadSegsQ, quadSegs, List.getElem_zipIdx]
    dsimp only
    rw [hmap, hrk]
    unfold mkQuadSeg
    dsimp only
    rw [dite_eq_left hv1]
    refine ⟨rfl, rfl, rfl, rfl, rfl,
      Rat.natCast_le_natCast.mpr hv1.2.1, Rat.natCast_le_natCast.mpr hv1.2.2.1,
      Rat.natCast_le_natCast.mpr hv1.2.2.2.1, Rat.natCast_le_natCast.mpr hv1.2.2.2.2,
      Rat.natCast_le_natCast.mpr hv1.1⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hsi := (hget_q i hi).1
    have hsj := (hget_q j hj).1
    rw [hsi, hsj]
    dsimp only
    omega
  · rw [List.isChain_iff_getElem]
    intro k hk
    have hs0 := (hget_q k (by omega)).1
    have hs1 := (hget_q (k + 1) hk).1
    rw [hs0, hs1]
    dsimp only
    omega
  · intro s hs
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
    have hk' : k < rs.length := by omega
    have hq := hget_q k hk
    have hg := quadHistory_getElem rs hk'
    rcases hrk : rs[k] with ⟨en, ex, lo, hi, d⟩
    rw [hrk] at hq hg
    obtain ⟨hsrc, hlo, hhi, hen, hex, hlo_en, hen_hi, hlo_ex, hex_hi, hlo_hi⟩ := hq
    have hlast_lt : (quadSegsQ rs)[k].source.last < h.length := by
      rw [hsrc, quadHistory_length]; dsimp only; omega
    have hsamp : samples h (quadSegsQ rs)[k].source = [(en : ℚ), (lo : ℚ), (hi : ℚ), (ex : ℚ)] := by
      rw [hsrc]
      apply List.ext_getElem
      · simp [samples, List.extract, h, quadHistory_length]; omega
      · intro m hm _
        simp only [samples, List.extract, List.length_take, List.length_drop, h, quadHistory_length] at hm
        have hm4 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases hm4 with rfl | rfl | rfl | rfl
        · simpa [samples, List.extract] using hg.1
        · simpa [samples, List.extract] using hg.2.1
        · simpa [samples, List.extract] using hg.2.2.1
        · simpa [samples, List.extract] using hg.2.2.2
    refine ⟨hlast_lt, ?_, ?_, ?_⟩
    · unfold bounds?
      have hnot : ¬ ((quadSegsQ rs)[k].source.last ≥ h.length) := by omega
      simp only [hnot, ↓reduceIte, hsamp, hlo, hhi, bind, Option.bind, pure]
      have hmin : ([(en : ℚ), (lo : ℚ), (hi : ℚ), (ex : ℚ)]).min? = some (lo : ℚ) := by
        rw [List.min?_eq_some_iff]
        refine ⟨by simp, ?_⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hlo_en
        · exact le_rfl
        · exact hlo_hi
        · exact hlo_ex
      have hmax : ([(en : ℚ), (lo : ℚ), (hi : ℚ), (ex : ℚ)]).max? = some (hi : ℚ) := by
        rw [List.max?_eq_some_iff]
        refine ⟨by simp, ?_⟩
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hen_hi
        · exact hlo_hi
        · exact le_rfl
        · exact hex_hi
      rw [hmin, hmax]
    · rw [hsrc, hen]
      have hlt0 : 4 * k < h.length := by rw [quadHistory_length]; omega
      rw [List.getElem?_eq_getElem hlt0]
      exact congrArg some hg.1
    · rw [hsrc, hex]
      have hlt3 : 4 * k + 3 < h.length := by rw [quadHistory_length]; omega
      rw [List.getElem?_eq_getElem hlt3]
      exact congrArg some hg.2.2.2

def hBTC : List ℚ := quadHistory btcRaw
def altBTC : AltSeq Nat := ⟨quadSegs btcRaw, by decide +kernel⟩
def altBTCQ : AltSeq ℚ := altBTC.mapEmb natToRatEmb

def c0BTC : CutChain altBTC.items.length :=
  ⟨[0, 4, 15, 24, 31, 38, 48, 57, 61, 70, 79, 87, 94, 103, 110, 119],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def c1BTC : CutChain altBTC.items.length :=
  ⟨[0, 79, 103], by decide +kernel, by decide +kernel, by decide +kernel⟩

def towerBTC : LevelTower rC9 .firstSegment altBTC :=
  mkTwoRowTower rC9 altBTC c0BTC c1BTC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def c0BTCQ : CutChain altBTCQ.items.length :=
  ⟨[0, 4, 15, 24, 31, 38, 48, 57, 61, 70, 79, 87, 94, 103, 110, 119],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def c1BTCQ : CutChain altBTCQ.items.length :=
  ⟨[0, 79, 103], by decide +kernel, by decide +kernel, by decide +kernel⟩

def towerBTCQ : LevelTower rC9 .firstSegment altBTCQ :=
  mkTwoRowTower rC9 altBTCQ c0BTCQ c1BTCQ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
/-- 行情段摘要见证（BTC 1m 行情秩编码的 126 个段摘要 `btcRaw`）：
1. 在 `.firstSegment` 起笔方向策略下，规范塔切点（L0 15 块、L1 `[0, 79, 103]`）满足内核检查
   `ValidDecomp = true ∧ IsLocalCanonical = true`；
2. 第 1 层首块保持起笔方向 `.up`，段摘要首尾价为 `(110, 107)` 且净方向 `priceDir? = some .down`；
3. 内核检查 `btcRaw.all validRawTuple = true` 排除 `mkQuadSeg` 替代分支，各已实现层（第 0、1、2 层）均可构造绑定
   504 点合成历史 `hBTC`（按入口、最低、最高、出口构造，不声称盘中先低后高）的 `DivFrame rC9 d hBTC`。
限定：构出帧不等于接通背驰信号；帧用的是指定段表，不保证是该层的规范切点或完成块账本。 -/
theorem wit_BTC_realEndpoints_canonical_and_divFrame :
    ValidDecomp towerBTC = true ∧
    IsLocalCanonical towerBTC = true ∧
    (towerBTC.stages?.bind (fun q => q.1[1]?.bind (fun row =>
      row.1.items[0]?.map (fun s => (s.dir, s.priceDir?, s.entry, s.exit))))) =
      some (.up, some .down, 110, 107) ∧
    ∃ (levels : List (Stage ℚ × List Nat)) (top : Stage ℚ),
      towerBTCQ.stages? = some (levels, top) ∧
      (∀ d st marks, levels[d]? = some (st, marks) →
        ∃ f : DivFrame rC9 d hBTC, f.stage.steps = st.items) ∧
      (∃ f : DivFrame rC9 levels.length hBTC, f.stage.steps = top.items) := by
  have hv : ValidDecomp towerBTC = true := by decide +kernel
  have hc : IsLocalCanonical towerBTC = true := by decide +kernel
  have hblk0 :
      (towerBTC.stages?.bind (fun q => q.1[1]?.bind (fun row =>
        row.1.items[0]?.map (fun s => (s.dir, s.priceDir?, s.entry, s.exit))))) =
      some (.up, some .down, 110, 107) := by decide +kernel
  obtain ⟨⟨levels, top⟩, hst⟩ := Option.isSome_iff_exists.mp towerBTCQ.realized
  have hvalid : btcRaw.all validRawTuple = true := by decide +kernel
  have hbase : HistoryBoundContig hBTC altBTCQ.items := quadSegsQ_historyBoundContig btcRaw hvalid
  obtain ⟨hlev, htop⟩ := tower_allStages_divFrame_exists hbase towerBTCQ hst
  exact ⟨hv, hc, hblk0, levels, top, hst, hlev, htop⟩

end RealMarketBTC

end ChanTest.Fm2500RealEndpoints
