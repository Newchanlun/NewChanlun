module

public import Dual2493.PartDWitnesses

/-!
# B.1 与 D 项真实行情内核见证：BTC 1m（126 条已确认线段）

本模块基于独审真实行情样本 `data/btc-segs.txt`（126 条含非端点内部极值的已确认线段，
sha256 `774bcd091634ac4ccbd370da2221646f39bc369dec007beb5b67e0f8cfa784eb`）在双轨下证明：
1. 通用 4 点历史构造引理 `quadSegsQ_historyBoundContig`：对任意含内部极值的 `(entry, exit, lo, hi, dir)`
   列表，每段对应 4 个原始采样点 `[entry, lo, hi, exit]`（跨度 `⟨4*k, 4*k+3⟩`），精确满足无间断历史绑定
   `HistoryBoundContig`。
2. `wit_BTC_dualTrack_canonical_and_divFrame`：
   - 双轨规范塔（L0 切点 `[0,4,15,24,31,38,48,57,61,70,79,87,94,103,110,119]`，L1 切点 `[0,87]`）
     通过内核校验 `ValidDecomp = true ∧ IsLocalCanonical = true`；
   - 第 1 层规范切点在真实行情上发生分叉：现行 `.firstSegment` 为 `[0, 10, 13]`（原始 `[0, 79, 103]`），
     双轨 `.dualTrack` 为 `[0, 11]`（原始 `[0, 87]`），且在双轨段表上 `DeterministicBlocks rC9 1 ysBTCDual [0, 10, 13] = false`；
   - 塔的全部已实现层（第 0、1、2 层）均可构造绑定真实 504 点历史 `hBTC` 的 `DivFrame rC9 d hBTC`。
-/

@[expose] public section

namespace Dual2493.MarketWitness

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center
open Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
open Chan.Proofs.CanonicalTower
open Dual2493.PartA Dual2493.PartB1 Dual2493.PartB2.InterfaceLaws Dual2493.PartB2.CanonicalTower
open Dual2493.PartB3B4 Dual2493.PartD
open DivGeometry

/-- 真实行情 126 段原始数据 `(entry, exit, lo, hi, dir)`。 -/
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

/-- 合法性检查谓词：起止价落入 `[lo, hi]` 且与方向相容。 -/
def validRawTuple (t : Nat × Nat × Nat × Nat × Dir) : Bool :=
  let (en, ex, lo, hi, d) := t
  decide (lo ≤ hi ∧ lo ≤ en ∧ en ≤ hi ∧ lo ≤ ex ∧ ex ≤ hi) &&
    match d with | .up => decide (en ≤ ex) | .down => decide (ex ≤ en)

/-- 将单条合法元组转为 4 槽跨度 `⟨4*k, 4*k+3⟩` 的 `Seg Nat`。 -/
def mkQuadSeg (t : Nat × Nat × Nat × Nat × Dir) (k : Nat) : Seg Nat :=
  let (en, ex, lo, hi, d) := t
  if h : lo ≤ hi ∧ lo ≤ en ∧ en ≤ hi ∧ lo ≤ ex ∧ ex ≤ hi then
    match d with
    | .up =>
      if hd : en ≤ ex then
        ⟨.up, ⟨lo, hi, h.1⟩, ⟨4 * k, 4 * k + 3, by omega⟩, en, ex,
          ⟨h.2.1, h.2.2.1⟩, ⟨h.2.2.2.1, h.2.2.2.2⟩, hd⟩
      else
        ⟨.up, ⟨0, 0, le_rfl⟩, ⟨4 * k, 4 * k + 3, by omega⟩, 0, 0,
          ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, le_rfl⟩
    | .down =>
      if hd : ex ≤ en then
        ⟨.down, ⟨lo, hi, h.1⟩, ⟨4 * k, 4 * k + 3, by omega⟩, en, ex,
          ⟨h.2.1, h.2.2.1⟩, ⟨h.2.2.2.1, h.2.2.2.2⟩, hd⟩
      else
        ⟨.up, ⟨0, 0, le_rfl⟩, ⟨4 * k, 4 * k + 3, by omega⟩, 0, 0,
          ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, le_rfl⟩
  else
    ⟨.up, ⟨0, 0, le_rfl⟩, ⟨4 * k, 4 * k + 3, by omega⟩, 0, 0,
      ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, le_rfl⟩

/-- 由原始元组列构造双轨 `List (Seg Nat)`。 -/
def quadSegs (rs : List (Nat × Nat × Nat × Nat × Dir)) : List (Seg Nat) :=
  rs.zipIdx.map fun (t, k) => mkQuadSeg t k

/-- 由原始元组列构造有理数段表。 -/
def quadSegsQ (rs : List (Nat × Nat × Nat × Nat × Dir)) : List (Seg ℚ) :=
  (quadSegs rs).map (Seg.mapEmb natToRatEmb)

/-- 为每条元组展开 4 个连续价格点 `[entry, lo, hi, exit]`，拼接为长度 `4 * rs.length` 的历史 `List ℚ`。 -/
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
    | zero =>
      simp [quadHistory]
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

/-- 任意通过 `validRawTuple` 校验的元组列，其 4 点展开历史与双轨段表精确满足 `HistoryBoundContig`。 -/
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
    simp only [validRawTuple, Bool.and_eq_true] at hv
    have hv1 : lo ≤ hi ∧ lo ≤ en ∧ en ≤ hi ∧ lo ≤ ex ∧ ex ≤ hi := of_decide_eq_true hv.1
    have hmap : (quadSegsQ rs)[k]'hk = (mkQuadSeg rs[k] k).mapEmb natToRatEmb := by
      simp [quadSegsQ, quadSegs, List.getElem_zipIdx]
    dsimp only
    rw [hmap, hrk]
    unfold mkQuadSeg
    dsimp only
    rw [dite_eq_left hv1]
    cases d with
    | up =>
      have hd : en ≤ ex := of_decide_eq_true hv.2
      rw [dite_eq_left hd]
      refine ⟨rfl, rfl, rfl, rfl, rfl,
        Rat.natCast_le_natCast.mpr hv1.2.1, Rat.natCast_le_natCast.mpr hv1.2.2.1,
        Rat.natCast_le_natCast.mpr hv1.2.2.2.1, Rat.natCast_le_natCast.mpr hv1.2.2.2.2,
        Rat.natCast_le_natCast.mpr hv1.1⟩
    | down =>
      have hd : ex ≤ en := of_decide_eq_true hv.2
      rw [dite_eq_left hd]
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
  ⟨[0, 87], by decide +kernel, by decide +kernel, by decide +kernel⟩

def towerBTC : LevelTower rC9 .dualTrack altBTC :=
  mkTwoRowTower rC9 altBTC c0BTC c1BTC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def c0BTCQ : CutChain altBTCQ.items.length :=
  ⟨[0, 4, 15, 24, 31, 38, 48, 57, 61, 70, 79, 87, 94, 103, 110, 119],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def c1BTCQ : CutChain altBTCQ.items.length :=
  ⟨[0, 87], by decide +kernel, by decide +kernel, by decide +kernel⟩

def towerBTCQ : LevelTower rC9 .dualTrack altBTCQ :=
  mkTwoRowTower rC9 altBTCQ c0BTCQ c1BTCQ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def ysBTCDual : List (Seg Nat) := level1Of towerBTC
def ysBTCCurr : List (Seg Nat) := relabelAsFirstSeg altBTC.items c0BTC.marks ysBTCDual

set_option maxRecDepth 200000 in
set_option maxHeartbeats 40000000 in
/-- **B.1 与 D 项真实行情见证（BTC 1m，126 段）**：
1. 双轨规范塔（L0 切点 15 块，L1 切点 `[0, 87]`）通过内核 `ValidDecomp = true ∧ IsLocalCanonical = true`；
2. 真实行情上第 1 层规范切点分叉：现行 `.firstSegment` 切 `[0, 10, 13]`（原始 `[0, 79, 103]`），
   双轨 `.dualTrack` 切 `[0, 11]`（原始 `[0, 87]`），且现行切点在双轨段表上不满足 `DeterministicBlocks`；
3. 双轨塔的全部已实现层（第 0、1、2 层）均可构造绑定 504 点真实历史 `hBTC` 的 `DivFrame rC9 d hBTC`。 -/
theorem wit_BTC_dualTrack_canonical_and_divFrame :
    ValidDecomp towerBTC = true ∧
    IsLocalCanonical towerBTC = true ∧
    DeterministicBlocks rC9 1 ysBTCCurr [0, 10, 13] = true ∧
    DeterministicBlocks rC9 1 ysBTCDual [0, 10, 13] = false ∧
    DeterministicBlocks rC9 1 ysBTCDual [0, 11] = true ∧
    ∃ (levels : List (Stage ℚ × List Nat)) (top : Stage ℚ),
      towerBTCQ.stages? = some (levels, top) ∧
      (∀ d st marks, levels[d]? = some (st, marks) →
        ∃ f : DivFrame rC9 d hBTC, f.stage.steps = st.items) ∧
      (∃ f : DivFrame rC9 levels.length hBTC, f.stage.steps = top.items) := by
  have hv : ValidDecomp towerBTC = true := by decide +kernel
  have hc : IsLocalCanonical towerBTC = true := by decide +kernel
  have hcur : DeterministicBlocks rC9 1 ysBTCCurr [0, 10, 13] = true := by decide +kernel
  have hbad : DeterministicBlocks rC9 1 ysBTCDual [0, 10, 13] = false := by decide +kernel
  have hdu : DeterministicBlocks rC9 1 ysBTCDual [0, 11] = true := by decide +kernel
  obtain ⟨⟨levels, top⟩, hst⟩ := Option.isSome_iff_exists.mp towerBTCQ.realized
  have hvalid : btcRaw.all validRawTuple = true := by decide +kernel
  have hbase : HistoryBoundContig hBTC altBTCQ.items := quadSegsQ_historyBoundContig btcRaw hvalid
  obtain ⟨hlev, htop⟩ := tower_allStages_divFrame_exists hbase towerBTCQ hst
  exact ⟨hv, hc, hcur, hbad, hdu, levels, top, hst, hlev, htop⟩

end Dual2493.MarketWitness
