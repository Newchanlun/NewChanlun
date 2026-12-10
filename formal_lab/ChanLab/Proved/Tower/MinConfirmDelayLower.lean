module

public import ChanLab.Proved.Tower.MinConfirmDelay
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals

/-!
# 最短确认延迟的一般下界构造（#2634 猜想 6）

本模块配套 `MinConfirmDelay.lean`，对默认九段规则 `R := carryNineRule CarryNineParams.default`
与共端交替段列 `Zigzag`，构造改写延长并证明各类普通脱核块在 `t < c + L` 时必然未定：

1. **奇数长普通块永不终局**（`odd_ordinary_unfinalized`）：对任意 `LinearOrder P`，
   前枢长为 5 或 7 的普通块（`c = seed + 5 ∨ c = seed + 7`）在任意前缀长度 `t` 下均未定；
2. **延迟 1 必未定**（`ord_ge4_unfinalized_at_delay_one`）：在 `[NoMinOrder P] [NoMaxOrder P]` 下，
   任意 `seed + 4 ≤ c < seed + 9` 的普通块在 `t = c + 1` 时必存在 5 段「逃离全部旧核并回拉」的
   `Zigzag` 延长将其改写（覆盖无前导 8 段块 `ord_c8_lead0` 的 `L ≥ 2` 下界）；
3. **延迟 2 必未定**（`ord_unfinalized_at_delay_two`）：对任意 `LinearOrder P`（无需无界序），
   任意 `seed + 4 ≤ c ≤ seed + 7` 或带前导段 8 段块（`c = seed + 8 ∧ i + 1 ≤ seed`）
   在 `t = c + 2` 时必存在 1 段回拉延长将其改写（`L ≥ 3`）；
4. **延迟 3 必未定**（`ord_unfinalized_at_delay_three`）：对任意 `LinearOrder P`（无需无界序），
   任意 `c = seed + 4 ∨ c = seed + 6 ∨ (c = seed + 8 ∧ i + 1 ≤ seed)` 在 `t = c + 3` 时
   必存在至多 3 段的回拉延长将其改写（`L ≥ 4`）。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws
open Chan.Proofs.OrderIntervals

universe u

public section

variable {P : Type u} [LinearOrder P]

/-! ## 一、共端交替段列的通用追加与中枢核基础引理 -/

private def mkZigSeg (d : Dir) (lo hi : P) (h : lo ≤ hi) : Seg P :=
  ⟨d, ⟨lo, hi, h⟩, ⟨0, 0, le_refl 0⟩,
    match d with | .up => lo | .down => hi,
    match d with | .up => hi | .down => lo,
    by cases d <;> simp [h],
    by cases d <;> simp [h]⟩

private theorem mkZigSeg_dir (d : Dir) (lo hi : P) (h : lo ≤ hi) :
    (mkZigSeg d lo hi h).dir = d := rfl

private theorem mkZigSeg_range (d : Dir) (lo hi : P) (h : lo ≤ hi) :
    (mkZigSeg d lo hi h).range = ⟨lo, hi, h⟩ := rfl

private theorem mkZigSeg_zigStart_up (lo hi : P) (h : lo ≤ hi) :
    (mkZigSeg .up lo hi h).zigStart = lo := rfl

private theorem mkZigSeg_zigStart_down (lo hi : P) (h : lo ≤ hi) :
    (mkZigSeg .down lo hi h).zigStart = hi := rfl

private theorem core_lo_ge_a (z : Center P) : z.a.range.lo ≤ z.core.lo :=
  le_trans (le_max_left _ _) (le_max_left _ _)

private theorem core_lo_ge_b (z : Center P) : z.b.range.lo ≤ z.core.lo :=
  le_trans (le_max_right _ _) (le_max_left _ _)

private theorem core_lo_ge_c (z : Center P) : z.c.range.lo ≤ z.core.lo :=
  le_max_right _ _

private theorem core_hi_le_a (z : Center P) : z.core.hi ≤ z.a.range.hi :=
  le_trans (min_le_left _ _) (min_le_left _ _)

private theorem core_hi_le_b (z : Center P) : z.core.hi ≤ z.b.range.hi :=
  le_trans (min_le_left _ _) (min_le_right _ _)

private theorem core_hi_le_c (z : Center P) : z.core.hi ≤ z.c.range.hi :=
  min_le_right _ _

private theorem seedBounds_le_of {a b c : Seg P}
    (hab : a.range.lo ≤ b.range.hi) (hac : a.range.lo ≤ c.range.hi)
    (hba : b.range.lo ≤ a.range.hi) (hbc : b.range.lo ≤ c.range.hi)
    (hca : c.range.lo ≤ a.range.hi) (hcb : c.range.lo ≤ b.range.hi) :
    (Center.seedBounds a b c).1 ≤ (Center.seedBounds a b c).2 :=
  le_min (le_min (max_le (max_le a.range.ordered hba) hca) (max_le (max_le hab b.range.ordered) hcb))
    (max_le (max_le hac hbc) c.range.ordered)

private theorem window?_abc {xs : List (Seg P)} {s e : Nat} {z : Center P}
    (hz : Center.window? xs s e = some z) :
    ∃ hlen : s + 3 ≤ xs.length,
      z.a = xs[s]'(by omega) ∧ z.b = xs[s + 1]'(by omega) ∧ z.c = xs[s + 2]'(by omega) := by
  have hinfo := window?_info hz
  have h3 : s + 3 ≤ e := hinfo.2.2.1
  have hle : e ≤ xs.length := hinfo.2.2.2.1
  have hcov : xs.extract s e = z.cover := hinfo.2.2.2.2
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have g := congrArg (·[0]?) hcov
    rw [List.extract_eq_take_drop,
        List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega),
        List.getElem?_eq_getElem (by simp [Center.cover])] at g
    simpa [Center.cover, List.getElem_take, List.getElem_drop] using (Option.some.inj g).symm
  · have g := congrArg (·[1]?) hcov
    rw [List.extract_eq_take_drop,
        List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega),
        List.getElem?_eq_getElem (by simp [Center.cover])] at g
    simpa [Center.cover, List.getElem_take, List.getElem_drop] using (Option.some.inj g).symm
  · have g := congrArg (·[2]?) hcov
    rw [List.extract_eq_take_drop,
        List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega),
        List.getElem?_eq_getElem (by simp [Center.cover])] at g
    simpa [Center.cover, List.getElem_take, List.getElem_drop] using (Option.some.inj g).symm

private theorem window?_same_start_core_eq {xs : List (Seg P)} {s e1 e2 : Nat} {z1 z2 : Center P}
    (h1 : Center.window? xs s e1 = some z1) (h2 : Center.window? xs s e2 = some z2) :
    z1.core = z2.core := by
  obtain ⟨_, ha1, hb1, hc1⟩ := window?_abc h1
  obtain ⟨_, ha2, hb2, hc2⟩ := window?_abc h2
  simp [Center.core, Center.seedBounds, ha1, hb1, hc1, ha2, hb2, hc2]

/-- 向任意非空 `Zigzag P` 末尾追加一个方向相反、首尾共端的段。 -/
private def zigzagSnoc (xs : Zigzag P) (s : Seg P) (hne : xs.toAltSeq.items ≠ [])
    (hdir : (xs.toAltSeq.items.getLast hne).dir ≠ s.dir)
    (hjoin : (xs.toAltSeq.items.getLast hne).zigEnd = s.zigStart) : Zigzag P :=
  ⟨⟨xs.toAltSeq.items ++ [s], by
    rw [List.isChain_iff_getElem]
    intro k hk
    have hpos : 0 < xs.toAltSeq.items.length := List.length_pos_of_ne_nil hne
    have hlen : (xs.toAltSeq.items ++ [s]).length = xs.toAltSeq.items.length + 1 := by simp
    by_cases hlt : k + 1 < xs.toAltSeq.items.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact (List.isChain_iff_getElem.mp xs.toAltSeq.alternating) k hlt
    · have hk_eq : k = xs.toAltSeq.items.length - 1 := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hgl : xs.toAltSeq.items[k]'(by omega) = xs.toAltSeq.items.getLast hne := by
        simp [List.getLast_eq_getElem, hk_eq]
      have h0 : ([s][k + 1 - xs.toAltSeq.items.length]'(by simp; omega)) = s := by
        have hz : k + 1 - xs.toAltSeq.items.length = 0 := by omega
        simp [hz]
      rw [hgl, h0]
      exact hdir⟩, by
    intro p hp
    dsimp only at hp
    rw [List.mem_iff_getElem] at hp
    obtain ⟨k, hk, hpk⟩ := hp
    have hpos : 0 < xs.toAltSeq.items.length := List.length_pos_of_ne_nil hne
    have hlen_zip : ((xs.toAltSeq.items ++ [s]).zip (xs.toAltSeq.items ++ [s]).tail).length =
        xs.toAltSeq.items.length := by
      simp [List.length_zip, List.length_tail]
    have hk_lt : k < xs.toAltSeq.items.length := by omega
    rw [List.getElem_zip] at hpk
    rw [← hpk]
    dsimp only
    have htail : ((xs.toAltSeq.items ++ [s]).tail)[k]'(by simp; omega) =
        (xs.toAltSeq.items ++ [s])[k + 1]'(by simp; omega) := by
      simp [List.getElem_tail]
    rw [htail]
    by_cases hlt : k + 1 < xs.toAltSeq.items.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      have hmem : (xs.toAltSeq.items[k]'(by omega), xs.toAltSeq.items[k + 1]'hlt) ∈
          xs.toAltSeq.items.zip xs.toAltSeq.items.tail := by
        rw [List.mem_iff_getElem]
        refine ⟨k, by simp [List.length_zip, List.length_tail]; omega, ?_⟩
        rw [List.getElem_zip]
        simp [List.getElem_tail]
      exact xs.property _ hmem
    · have hk_eq : k = xs.toAltSeq.items.length - 1 := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hgl : xs.toAltSeq.items[k]'(by omega) = xs.toAltSeq.items.getLast hne := by
        simp [List.getLast_eq_getElem, hk_eq]
      have h0 : ([s][k + 1 - xs.toAltSeq.items.length]'(by simp; omega)) = s := by
        have hz : k + 1 - xs.toAltSeq.items.length = 0 := by omega
        simp [hz]
      rw [hgl, h0]
      exact hjoin⟩

private theorem zigzagSnoc_items (xs : Zigzag P) (s : Seg P) (hne : xs.toAltSeq.items ≠ [])
    (hdir : (xs.toAltSeq.items.getLast hne).dir ≠ s.dir)
    (hjoin : (xs.toAltSeq.items.getLast hne).zigEnd = s.zigStart) :
    (zigzagSnoc xs s hne hdir hjoin).toAltSeq.items = xs.toAltSeq.items ++ [s] := rfl

private theorem zigzagSnoc_prefix (xs : Zigzag P) (s : Seg P) (hne : xs.toAltSeq.items ≠ [])
    (hdir : (xs.toAltSeq.items.getLast hne).dir ≠ s.dir)
    (hjoin : (xs.toAltSeq.items.getLast hne).zigEnd = s.zigStart) :
    xs.toAltSeq.items <+: (zigzagSnoc xs s hne hdir hjoin).toAltSeq.items :=
  List.prefix_append _ _

private theorem zigzagSnoc_getLast (xs : Zigzag P) (s : Seg P) (hne : xs.toAltSeq.items ≠ [])
    (hdir : (xs.toAltSeq.items.getLast hne).dir ≠ s.dir)
    (hjoin : (xs.toAltSeq.items.getLast hne).zigEnd = s.zigStart)
    (hne' : (zigzagSnoc xs s hne hdir hjoin).toAltSeq.items ≠ []) :
    (zigzagSnoc xs s hne hdir hjoin).toAltSeq.items.getLast hne' = s := by
  simp [zigzagSnoc_items]

/-- 向任意非空 `Zigzag P` 末尾追加 `m` 段退化平段，延长长度恰好增加 `m`。 -/
private theorem exists_zigzag_pad_flat (xs : Zigzag P) (hne : xs.toAltSeq.items ≠ []) (m : Nat) :
    ∃ ys : Zigzag P, xs.toAltSeq.items <+: ys.toAltSeq.items ∧
      ys.toAltSeq.items.length = xs.toAltSeq.items.length + m := by
  induction m with
  | zero => exact ⟨xs, List.prefix_refl _, by omega⟩
  | succ k ih =>
    obtain ⟨zs, hpre, hlen⟩ := ih
    have hne_z : zs.toAltSeq.items ≠ [] := by
      intro hnil
      rw [hnil] at hlen
      have := List.length_pos_of_ne_nil hne
      simp at hlen
      omega
    let last := zs.toAltSeq.items.getLast hne_z
    let p := last.zigEnd
    let s := mkZigSeg last.dir.flip p p (le_refl p)
    have hdir : last.dir ≠ s.dir := by
      simp only [s, mkZigSeg_dir]
      cases last.dir <;> decide
    have hjoin : last.zigEnd = s.zigStart := by
      simp only [s, p]
      cases last.dir <;> rfl
    refine ⟨zigzagSnoc zs s hne_z hdir hjoin,
      hpre.trans (zigzagSnoc_prefix zs s hne_z hdir hjoin), ?_⟩
    simp [zigzagSnoc_items, hlen]
    omega

/-! ## 二、统一改写判据与前导段几何引理 -/

private theorem zZone_hull_le_hi_of_mem_zSegs (z : Center P) {s : Seg P} (hm : s ∈ z.zSegs) :
    z.zZone.hull.lo ≤ s.range.lo ∧ s.range.hi ≤ z.zZone.hull.hi := by
  have hgen : ∀ (l : List (Seg P)) (acc : CoreHull P),
      (∀ u ∈ l, (l.foldl (fun x t => ⟨x.core,
        ⟨min x.hull.lo t.range.lo, max x.hull.hi t.range.hi,
          le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
        le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc).hull.lo ≤ u.range.lo ∧
        u.range.hi ≤ (l.foldl (fun x t => ⟨x.core,
        ⟨min x.hull.lo t.range.lo, max x.hull.hi t.range.hi,
          le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
        le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc).hull.hi) ∧
      ((l.foldl (fun x t => ⟨x.core,
        ⟨min x.hull.lo t.range.lo, max x.hull.hi t.range.hi,
          le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
        le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc).hull.lo ≤ acc.hull.lo ∧
        acc.hull.hi ≤ (l.foldl (fun x t => ⟨x.core,
        ⟨min x.hull.lo t.range.lo, max x.hull.hi t.range.hi,
          le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
        le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc).hull.hi) := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨by simp, le_refl _, le_refl _⟩
    | cons a t ih =>
      intro acc
      let acc' : CoreHull P := ⟨acc.core,
        ⟨min acc.hull.lo a.range.lo, max acc.hull.hi a.range.hi,
          le_trans (min_le_left _ _) (le_trans acc.hull.ordered (le_max_left _ _))⟩,
        le_trans (min_le_left _ _) acc.inside.1, le_trans acc.inside.2 (le_max_left _ _)⟩
      have hih := ih acc'
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        rw [List.mem_cons] at hu
        rcases hu with rfl | ht
        · exact ⟨le_trans hih.2.1 (min_le_right _ _), le_trans (le_max_right _ _) hih.2.2⟩
        · exact hih.1 u ht
      · exact le_trans hih.2.1 (min_le_left _ _)
      · exact le_trans (le_max_left _ _) hih.2.2
  exact (hgen z.zSegs ⟨z.core, z.core, le_refl _, le_refl _⟩).1 s hm

private theorem zZone_core_eq (z : Center P) : z.zZone.core = z.core := by
  have hgen : ∀ (l : List (Seg P)) (acc : CoreHull P),
      (l.foldl (fun x s => ⟨x.core,
        ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
          le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
        le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc).core =
      acc.core := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons a t ih => intro acc; exact ih _
  exact hgen z.zSegs _

private theorem mem_zSegs_of_getElem (zz : Zigzag P) {seed c : Nat} {z : Center P}
    (hz : Center.window? zz.toAltSeq.items seed c = some z)
    (r : Nat) (hr1 : seed ≤ r) (hr2 : r < c) (hpar : (r - seed) % 2 = 0) :
    ∃ s, zz.toAltSeq.items[r]? = some s ∧ s ∈ z.zSegs := by
  have hinfo := window?_info hz
  have hclen : c ≤ zz.toAltSeq.items.length := hinfo.2.2.2.1
  have hcov : z.cover = zz.toAltSeq.items.extract seed c := hinfo.2.2.2.2.symm
  obtain ⟨_, ha_eq, _, _⟩ := window?_abc hz
  have hs_mem : zz.toAltSeq.items[r]'(by omega) ∈ z.cover := by
    rw [hcov, List.extract_eq_take_drop, List.mem_iff_getElem]
    refine ⟨r - seed, by simp [List.length_take, List.length_drop]; omega, ?_⟩
    simp [List.getElem_take, List.getElem_drop, Nat.add_sub_cancel' hr1]
  have hdir2 : ∀ k, ∀ t (ht : t + 2 * k < zz.toAltSeq.items.length),
      (zz.toAltSeq.items[t]'(by omega)).dir = (zz.toAltSeq.items[t + 2 * k]'ht).dir := by
    intro k
    induction k with
    | zero => intro t _; simp
    | succ m ih =>
      intro t ht
      have hprev := ih t (by omega)
      have h1 := (List.isChain_iff_getElem.mp zz.toAltSeq.alternating) (t + 2 * m) (by omega)
      have h2 := (List.isChain_iff_getElem.mp zz.toAltSeq.alternating) (t + 2 * m + 1) (by omega)
      have hstep : (zz.toAltSeq.items[t + 2 * m]'(by omega)).dir =
          (zz.toAltSeq.items[t + 2 * (m + 1)]'ht).dir := by
        have heq : t + 2 * m + 1 + 1 = t + 2 * (m + 1) := by omega
        cases hd0 : (zz.toAltSeq.items[t + 2 * m]'(by omega)).dir <;>
          cases hd1 : (zz.toAltSeq.items[t + 2 * m + 1]'(by omega)).dir <;>
          cases hd2 : (zz.toAltSeq.items[t + 2 * (m + 1)]'ht).dir <;>
          simp [hd0, hd1, hd2, heq] at h1 h2 ⊢
      exact hprev.trans hstep
  have hdir_r : (zz.toAltSeq.items[r]'(by omega)).dir = z.a.dir := by
    rw [ha_eq]
    have hdeq : seed + 2 * ((r - seed) / 2) = r := by omega
    have h := hdir2 ((r - seed) / 2) seed (by omega)
    simpa [hdeq] using h.symm
  refine ⟨zz.toAltSeq.items[r]'(by omega), List.getElem?_eq_getElem (by omega), ?_⟩
  unfold Center.zSegs
  rw [List.mem_filter]
  exact ⟨hs_mem, by simp [hdir_r]⟩

/-- 几何引理：对 `z = window? zz seed c` 内的任意三段子窗口 `s..s+3`（`seed ≤ s` 且 `s + 2 < c`），
其中必有至少一段属于 `z.zSegs`，故该子窗口的核必落于 `z.zZone.hull` 之内。 -/
private theorem inner_window_core_subset_zZone_hull (zz : Zigzag P) {seed c s : Nat}
    {z zs : Center P}
    (hz : Center.window? zz.toAltSeq.items seed c = some z)
    (hzs : Center.window? zz.toAltSeq.items s (s + 3) = some zs)
    (hs1 : seed ≤ s) (hs2 : s + 2 < c) :
    z.zZone.hull.lo ≤ zs.core.lo ∧ zs.core.hi ≤ z.zZone.hull.hi := by
  obtain ⟨hlen_s, ha, hb, _⟩ := window?_abc hzs
  by_cases hpar : (s - seed) % 2 = 0
  · obtain ⟨seg, hseg, hmem⟩ := mem_zSegs_of_getElem zz hz s hs1 (by omega) hpar
    have hseg_eq : zs.a = seg := by
      rw [ha]; have h := hseg; rw [List.getElem?_eq_getElem (by omega)] at h; exact Option.some.inj h
    have hzh := zZone_hull_le_hi_of_mem_zSegs z hmem
    exact ⟨le_trans hzh.1 (hseg_eq ▸ core_lo_ge_a zs), le_trans (hseg_eq ▸ core_hi_le_a zs) hzh.2⟩
  · obtain ⟨seg, hseg, hmem⟩ := mem_zSegs_of_getElem zz hz (s + 1) (by omega) (by omega) (by omega)
    have hseg_eq : zs.b = seg := by
      rw [hb]; have h := hseg; rw [List.getElem?_eq_getElem (by omega)] at h; exact Option.some.inj h
    have hzh := zZone_hull_le_hi_of_mem_zSegs z hmem
    exact ⟨le_trans hzh.1 (hseg_eq ▸ core_lo_ge_b zs), le_trans (hseg_eq ▸ core_hi_le_b zs) hzh.2⟩

/-- 辅助引理：前导位置 `seed - 1` 处三段无交时，按 `s0.dir` 推出 `s1` 严格缩进 `s0`。 -/
private theorem lead1_no_prev_bounds (zz : Zigzag P) {i seed : Nat}
    (hseed : firstSeedFrom zz.toAltSeq.items i = some seed)
    (hlead : i + 1 ≤ seed) (hlen : seed + 2 ≤ zz.toAltSeq.items.length) :
    let s0 := zz.toAltSeq.items[seed]'(by omega)
    let s1 := zz.toAltSeq.items[seed + 1]'(by omega)
    (s0.dir = .down → s0.range.lo = s1.range.lo ∧ s1.range.hi < s0.range.hi) ∧
    (s0.dir = .up → s0.range.hi = s1.range.hi ∧ s0.range.lo < s1.range.lo) := by
  have hno_prev : Center.window? zz.toAltSeq.items (seed - 1) (seed + 2) = none := by
    have hbef := (firstSeedFrom_props hseed).2.2.2 (seed - 1) (by omega) (by omega)
    have heq : seed - 1 + 3 = seed + 2 := by omega
    rw [heq] at hbef
    exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp hbef)
  set sPrev := zz.toAltSeq.items[seed - 1]'(by omega)
  set s0 := zz.toAltSeq.items[seed]'(by omega)
  set s1 := zz.toAltSeq.items[seed + 1]'(by omega)
  have hbad : (Center.seedBounds sPrev s0 s1).2 < (Center.seedBounds sPrev s0 s1).1 := by
    have hext : zz.toAltSeq.items.extract (seed - 1) (seed + 2) = [sPrev, s0, s1] := by
      rw [List.extract_eq_take_drop]
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop]; omega
      · intro idx hi1 _
        simp only [List.length_take, List.length_drop] at hi1
        simp only [List.getElem_take, List.getElem_drop]
        rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2) with rfl | rfl | rfl
        · simp [sPrev]
        · simp [s0, Nat.sub_add_cancel (by omega : 1 ≤ seed)]
        · have heq : seed - 1 + 2 = seed + 1 := by omega
          simp [s1, heq]
    unfold Center.window? at hno_prev
    simp only [show ¬ (seed + 2 > zz.toAltSeq.items.length) from by omega, ↓reduceIte, hext] at hno_prev
    by_contra hle
    have hle' := not_lt.mp hle
    simp only [hle', ↓reduceDIte, List.not_mem_nil, false_implies, implies_true] at hno_prev
    cases hno_prev
  have hja_p0 : JoinedAltPair sPrev s0 := by
    simpa [sPrev, s0, Nat.sub_add_cancel (by omega : 1 ≤ seed)] using
      zigzag_joinedAltPair zz (i := seed - 1) (by omega)
  have hja_01 : JoinedAltPair s0 s1 := zigzag_joinedAltPair zz (i := seed) (by omega)
  constructor
  · intro hd0
    have hdp : sPrev.dir = .up := by
      cases h : sPrev.dir with | up => rfl | down => exact False.elim (hja_p0.1 (h.trans hd0.symm))
    have hd1 : s1.dir = .up := by
      cases h : s1.dir with | up => rfl | down => exact False.elim (hja_01.1 (hd0.trans h.symm))
    have hhi_p0 : sPrev.range.hi = s0.range.hi := by
      simpa [Seg.zigEnd, Seg.zigStart, hdp, hd0] using hja_p0.2
    have hlo_01 : s0.range.lo = s1.range.lo := by
      simpa [Seg.zigEnd, Seg.zigStart, hd0, hd1] using hja_01.2
    refine ⟨hlo_01, ?_⟩
    have h1 : s1.range.hi < sPrev.range.lo := by
      by_contra hge
      have hge' := not_lt.mp hge
      have hle : (Center.seedBounds sPrev s0 s1).1 ≤ (Center.seedBounds sPrev s0 s1).2 := by
        have hp_hi : sPrev.range.lo ≤ s0.range.hi := hhi_p0 ▸ sPrev.range.ordered
        have h0_hi : s0.range.lo ≤ sPrev.range.hi := hhi_p0.symm ▸ s0.range.ordered
        have h1_hi0 : s1.range.lo ≤ s0.range.hi := hlo_01 ▸ s0.range.ordered
        have h1_hip : s1.range.lo ≤ sPrev.range.hi := hhi_p0.symm ▸ h1_hi0
        have h0_hi1 : s0.range.lo ≤ s1.range.hi := hlo_01.symm ▸ s1.range.ordered
        exact seedBounds_le_of hp_hi hge' h0_hi h0_hi1 h1_hip h1_hi0
      exact not_lt_of_ge hle hbad
    exact lt_of_lt_of_le h1 (hhi_p0 ▸ sPrev.range.ordered)
  · intro hd0
    have hdp : sPrev.dir = .down := by
      cases h : sPrev.dir with | down => rfl | up => exact False.elim (hja_p0.1 (h.trans hd0.symm))
    have hd1 : s1.dir = .down := by
      cases h : s1.dir with | down => rfl | up => exact False.elim (hja_01.1 (hd0.trans h.symm))
    have hlo_p0 : sPrev.range.lo = s0.range.lo := by
      simpa [Seg.zigEnd, Seg.zigStart, hdp, hd0] using hja_p0.2
    have hhi_01 : s0.range.hi = s1.range.hi := by
      simpa [Seg.zigEnd, Seg.zigStart, hd0, hd1] using hja_01.2
    refine ⟨hhi_01, ?_⟩
    have h1 : sPrev.range.hi < s1.range.lo := by
      by_contra hge
      have hge' := not_lt.mp hge
      have hle : (Center.seedBounds sPrev s0 s1).1 ≤ (Center.seedBounds sPrev s0 s1).2 := by
        have hp_hi0 : sPrev.range.lo ≤ s0.range.hi := hlo_p0.symm ▸ s0.range.ordered
        have hp_hi1 : sPrev.range.lo ≤ s1.range.hi := hhi_01 ▸ hp_hi0
        have h0_hip : s0.range.lo ≤ sPrev.range.hi := hlo_p0 ▸ sPrev.range.ordered
        have h0_hi1 : s0.range.lo ≤ s1.range.hi := hhi_01 ▸ s0.range.ordered
        have h1_hi0 : s1.range.lo ≤ s0.range.hi := hhi_01.symm ▸ s1.range.ordered
        exact seedBounds_le_of hp_hi0 hp_hi1 h0_hip h0_hi1 hge' h1_hi0
      exact not_lt_of_ge hle hbad
    exact lt_of_le_of_lt (hlo_p0 ▸ sPrev.range.ordered) h1

/-- **带前导段双核包含定理**：若首成核于 `seed ≥ i + 1`，则 `core(seed + 1 .. seed + 4) ⊆ core(seed .. seed + 3)`。 -/
private theorem lead1_core_next_subset_core_seed (zz : Zigzag P) {i seed : Nat}
    {z z1 : Center P}
    (hseed : firstSeedFrom zz.toAltSeq.items i = some seed)
    (hlead : i + 1 ≤ seed)
    (hz : Center.window? zz.toAltSeq.items seed (seed + 3) = some z)
    (hz1 : Center.window? zz.toAltSeq.items (seed + 1) (seed + 4) = some z1) :
    z.core.lo ≤ z1.core.lo ∧ z1.core.hi ≤ z.core.hi := by
  obtain ⟨hlen0, ha0, hb0, hc0⟩ := window?_abc hz
  obtain ⟨hlen1, ha1, hb1, hc1⟩ := window?_abc hz1
  have hnp := lead1_no_prev_bounds zz hseed hlead (by omega)
  cases hd0 : (zz.toAltSeq.items[seed]'(by omega)).dir with
  | down =>
    obtain ⟨hlo_eq, hhi_lt⟩ := hnp.1 hd0
    constructor
    · simp only [Center.core, Center.seedBounds, ha0, hb0, hc0, ha1, hb1, hc1, max_le_iff]
      exact ⟨⟨hlo_eq ▸ le_trans (le_max_left _ _) (le_max_left _ _),
        le_trans (le_max_left _ _) (le_max_left _ _)⟩,
        le_trans (le_max_right _ _) (le_max_left _ _)⟩
    · simp only [Center.core, Center.seedBounds, ha0, hb0, hc0, ha1, hb1, hc1, le_min_iff]
      exact ⟨⟨le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (le_of_lt hhi_lt),
        le_trans (min_le_left _ _) (min_le_left _ _)⟩,
        le_trans (min_le_left _ _) (min_le_right _ _)⟩
  | up =>
    obtain ⟨hhi_eq, hlo_lt⟩ := hnp.2 hd0
    constructor
    · simp only [Center.core, Center.seedBounds, ha0, hb0, hc0, ha1, hb1, hc1, max_le_iff]
      exact ⟨⟨le_trans (le_of_lt hlo_lt) (le_trans (le_max_left _ _) (le_max_left _ _)),
        le_trans (le_max_left _ _) (le_max_left _ _)⟩,
        le_trans (le_max_right _ _) (le_max_left _ _)⟩
    · simp only [Center.core, Center.seedBounds, ha0, hb0, hc0, ha1, hb1, hc1, le_min_iff]
      exact ⟨⟨hhi_eq ▸ le_trans (min_le_left _ _) (min_le_left _ _),
        le_trans (min_le_left _ _) (min_le_left _ _)⟩,
        le_trans (min_le_left _ _) (min_le_right _ _)⟩

/-- 带前导段 8 段块（`ord_c8_lead1`）的脱核段同样不触及 `core(seed + 2 .. seed + 5)`。 -/
private theorem lead1_even_leave_not_overlaps_two (zz : Zigzag P) {i seed c : Nat}
    {z z2 : Center P} {leave : Seg P}
    (hseed : firstSeedFrom zz.toAltSeq.items i = some seed)
    (hlead : i + 1 ≤ seed)
    (hz : Center.window? zz.toAltSeq.items seed c = some z)
    (heven : c = seed + 8)
    (hlv : zz.toAltSeq.items[c]? = some leave)
    (hnot : ¬ z.extendsWith leave)
    (hz2 : Center.window? zz.toAltSeq.items (seed + 2) (seed + 5) = some z2) :
    ¬ overlaps z2.core leave.range := by
  have hclen := (List.getElem?_eq_some_iff.mp hlv).1
  obtain ⟨_, ha0, hb0, hc0⟩ := window?_abc hz
  obtain ⟨_, ha2, _, _⟩ := window?_abc hz2
  have hnp := lead1_no_prev_bounds zz hseed hlead (by omega)
  have hlv_eq : zz.toAltSeq.items[c]'hclen = leave := by
    rw [List.getElem?_eq_getElem hclen] at hlv; exact Option.some.inj hlv
  have hdir2 : ∀ t (ht : t + 2 < zz.toAltSeq.items.length),
      (zz.toAltSeq.items[t]'(by omega)).dir = (zz.toAltSeq.items[t + 2]'ht).dir := by
    intro t ht
    have h1 := (List.isChain_iff_getElem.mp zz.toAltSeq.alternating) t (by omega)
    have h2 := (List.isChain_iff_getElem.mp zz.toAltSeq.alternating) (t + 1) ht
    cases hd0 : (zz.toAltSeq.items[t]'(by omega)).dir <;>
      cases hd1 : (zz.toAltSeq.items[t + 1]'(by omega)).dir <;>
      cases hd2 : (zz.toAltSeq.items[t + 2]'ht).dir <;>
      simp [hd0, hd1, hd2] at h1 h2 ⊢
  have hdir_c : (zz.toAltSeq.items[seed]'(by omega)).dir = leave.dir := by
    rw [← hlv_eq]
    have h1 := hdir2 seed (by omega)
    have h2 := hdir2 (seed + 2) (by omega)
    have h3 := hdir2 (seed + 4) (by omega)
    have h4 := hdir2 (seed + 6) (by omega)
    simpa [heven] using ((h1.trans h2).trans h3).trans h4
  obtain ⟨sCm1, hsCm1, _, hovCm1⟩ := window?_getElem?_overlaps hz (t := c - 1) (by omega) (by omega)
  have hcm1_eq : zz.toAltSeq.items[c - 1]'(by omega) = sCm1 := by
    rw [List.getElem?_eq_getElem (by omega)] at hsCm1; exact Option.some.inj hsCm1
  have hja_end : JoinedAltPair sCm1 leave := by
    rw [← hcm1_eq, ← hlv_eq]
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ c)] using zigzag_joinedAltPair zz (i := c - 1) (by omega)
  have hja_01 := zigzag_joinedAltPair zz (i := seed) (by omega)
  have hja_12 := zigzag_joinedAltPair zz (i := seed + 1) (by omega)
  rcases (not_extendsWith_iff z leave).mp hnot with hup | hdn
  · obtain ⟨_, hdir_lv, _⟩ := leavesUp_thirdBuyEvent_of_joinedAlt hovCm1 hup hja_end
    have hd0 : (zz.toAltSeq.items[seed]'(by omega)).dir = .down := hdir_c.trans hdir_lv
    have hd1 : (zz.toAltSeq.items[seed + 1]'(by omega)).dir = .up := by
      cases h : (zz.toAltSeq.items[seed + 1]'(by omega)).dir with
      | up => rfl | down => exact False.elim (hja_01.1 (hd0.trans h.symm))
    have hd2 : (zz.toAltSeq.items[seed + 2]'(by omega)).dir = .down := by
      cases h : (zz.toAltSeq.items[seed + 2]'(by omega)).dir with
      | down => rfl | up => exact False.elim (hja_12.1 (hd1.trans h.symm))
    have hhi_12 : (zz.toAltSeq.items[seed + 1]'(by omega)).range.hi =
        (zz.toAltSeq.items[seed + 2]'(by omega)).range.hi := by
      simpa [Seg.zigEnd, Seg.zigStart, hd1, hd2] using hja_12.2
    have hhi_lt := (hnp.1 hd0).2
    have hcore_hi : z2.core.hi ≤ z.core.hi := by
      have hz2_le : z2.core.hi ≤ (zz.toAltSeq.items[seed + 2]'(by omega)).range.hi :=
        ha2 ▸ core_hi_le_a z2
      have hz_eq : z.core.hi = (zz.toAltSeq.items[seed + 2]'(by omega)).range.hi := by
        simp only [Center.core, Center.seedBounds, ha0, hb0, hc0, ← hhi_12]
        rw [min_eq_right (le_of_lt hhi_lt), min_self]
      exact hz_eq ▸ hz2_le
    intro hov
    have hle : leave.range.lo ≤ z2.core.hi := le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
    exact not_lt_of_ge (le_trans hle hcore_hi) hup
  · obtain ⟨_, hdir_lv, _⟩ := leavesDown_thirdSellEvent_of_joinedAlt hovCm1 hdn hja_end
    have hd0 : (zz.toAltSeq.items[seed]'(by omega)).dir = .up := hdir_c.trans hdir_lv
    have hd1 : (zz.toAltSeq.items[seed + 1]'(by omega)).dir = .down := by
      cases h : (zz.toAltSeq.items[seed + 1]'(by omega)).dir with
      | down => rfl | up => exact False.elim (hja_01.1 (hd0.trans h.symm))
    have hd2 : (zz.toAltSeq.items[seed + 2]'(by omega)).dir = .up := by
      cases h : (zz.toAltSeq.items[seed + 2]'(by omega)).dir with
      | up => rfl | down => exact False.elim (hja_12.1 (hd1.trans h.symm))
    have hlo_12 : (zz.toAltSeq.items[seed + 1]'(by omega)).range.lo =
        (zz.toAltSeq.items[seed + 2]'(by omega)).range.lo := by
      simpa [Seg.zigEnd, Seg.zigStart, hd1, hd2] using hja_12.2
    have hlo_lt := (hnp.2 hd0).2
    have hcore_lo : z.core.lo ≤ z2.core.lo := by
      have hz2_ge : (zz.toAltSeq.items[seed + 2]'(by omega)).range.lo ≤ z2.core.lo :=
        ha2 ▸ core_lo_ge_a z2
      have hz_eq : z.core.lo = (zz.toAltSeq.items[seed + 2]'(by omega)).range.lo := by
        simp only [Center.core, Center.seedBounds, ha0, hb0, hc0, ← hlo_12]
        rw [max_eq_right (le_of_lt hlo_lt), max_self]
      exact hz_eq ▸ hz2_ge
    intro hov
    have hle : z2.core.lo ≤ leave.range.hi := le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _))
    exact not_lt_of_ge (le_trans hcore_lo hle) hdn

/-- 辅助引理：一旦在延长 `ys` 的 `j1` 处构造出满足扩张且块内单核延伸 `≤ 9` 的后枢，
原普通块尾 `j0` 必不再是 `ys` 上的唯一占优块尾。 -/
private theorem not_winners_of_post_window {k i seed j0 n j1 : Nat} {xs ys : Zigzag P}
    {past : List Nat} {zMax nxt : Center P} {leave : Seg P}
    (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items)
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (_hw : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [j0])
    (hord : carryScore CarryNineParams.default xs.toAltSeq.items past i j0 = some 0)
    (hge4 : seed + 4 ≤ j0) (hlt9 : j0 < seed + 9)
    (hzw : Center.window? xs.toAltSeq.items seed j0 = some zMax)
    (hlv : xs.toAltSeq.items[j0]? = some leave)
    (hnot : ¬ zMax.extendsWith leave)
    (hj1_le : j1 ≤ ys.toAltSeq.items.length)
    (hj0_lt : j0 < j1)
    (hnt : firstSeedFrom (ys.toAltSeq.items.take j1) j0 = some n)
    (hwnt : Center.window? (ys.toAltSeq.items.take j1) n j1 = some nxt)
    (hcov9 : nxt.cover.length ≤ 9)
    (hexp : expandsWith zMax nxt = true)
    (hno10 : ∀ s, i ≤ s → s + 10 ≤ j1 →
      Center.window? ys.toAltSeq.items s (s + 10) = none) :
    winners (carryNineRule CarryNineParams.default) k ys.toAltSeq.items past i ≠ [j0] := by
  have hclt : j0 < xs.toAltSeq.items.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hcls0 : carryClass CarryNineParams.default xs.toAltSeq.items past i j0 = some 0 :=
    (carryScore_eq_zero_iff CarryNineParams.default xs.toAltSeq.items past i j0).mp hord
  have hseedy : firstSeedFrom ys.toAltSeq.items i = some seed := firstSeedFrom_prefix hpre hseed
  have hzy : Center.window? ys.toAltSeq.items seed j0 = some zMax := by
    rw [window?_prefix hpre (by omega), hzw]
  have hlvy : ys.toAltSeq.items[j0]? = some leave := by
    rw [← getElem?_of_prefix hpre hclt, hlv]
  have hcapy : Center.window? ys.toAltSeq.items seed (seed + 9) = none :=
    cap_window?_none_of_not_extendsWith hpre hzw hlv hnot hlt9
  have ht_pre : ys.toAltSeq.items.take j1 <+: ys.toAltSeq.items := List.take_prefix _ _
  have ht_len : (ys.toAltSeq.items.take j1).length = j1 := by simp [hj1_le]
  have hzt : Center.window? (ys.toAltSeq.items.take j1) seed j0 = some zMax := by
    rw [← window?_prefix ht_pre (by omega), hzy]
  have hlvt : (ys.toAltSeq.items.take j1)[j0]? = some leave := by
    rw [getElem?_of_prefix ht_pre (by omega), hlvy]
  have hdept : (zMax.departureIndex? .up (ys.toAltSeq.items.take j1) <|>
      zMax.departureIndex? .down (ys.toAltSeq.items.take j1)) = some (j0 - 1) := by
    let htake_zz := zigzagTake ys j1
    have htake_items : htake_zz.toAltSeq.items = ys.toAltSeq.items.take j1 := rfl
    have hadj := zigzag_adj_join_alt htake_zz (t := j0 - 1) (by rw [htake_items]; omega)
    have hlv_eq : (ys.toAltSeq.items.take j1)[j0]'(by omega) = leave := by
      rw [List.getElem?_eq_getElem (by omega)] at hlvt; exact Option.some.inj hlvt
    refine departureIndex?_eq_pred_of_join_alt hzt (by omega) hlvt hnot (by omega) ?_ ?_
    · simpa only [htake_items, show j0 - 1 + 1 = j0 by omega, hlv_eq] using hadj.1
    · simpa only [htake_items, show j0 - 1 + 1 = j0 by omega, hlv_eq] using hadj.2
  have hetp : earlyTimingPullback ys.toAltSeq.items seed j1 = true := by
    unfold earlyTimingPullback
    rw [List.any_eq_true]
    refine ⟨j0 - seed - 3, List.mem_range.mpr (by omega), ?_⟩
    have heq_c : seed + 3 + (j0 - seed - 3) = j0 := by omega
    rw [heq_c, hzt]
    simp only [hdept, Option.bind_some, show j0 - 1 + 1 = j0 by omega, hnt, Option.any_some,
      hwnt, hexp, Bool.and_true, decide_eq_true_eq]
    exact hcov9
  have hbew : blockExtWithin 9 (ys.toAltSeq.items.extract i j1) = true := by
    unfold blockExtWithin
    rw [List.all_eq_true]
    intro s hs_mem
    rw [List.mem_range] at hs_mem
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop] at hs_mem
    simp only [decide_eq_true_eq]
    by_contra hgt9
    have h10 : 10 ≤ extRun (ys.toAltSeq.items.extract i j1) s := by omega
    have hwin10_sub := (extRun_ge_iff_window?_isSome (by omega)).mp h10
    obtain ⟨z10, hz10⟩ := Option.isSome_iff_exists.mp hwin10_sub
    have hsub_len : s + 10 ≤ (ys.toAltSeq.items.extract i j1).length :=
      (window?_info hz10).2.2.2.1
    have hlen_ext : (ys.toAltSeq.items.extract i j1).length = j1 - i := by
      rw [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
    have hext10 : (ys.toAltSeq.items.extract i j1).extract s (s + 10) =
        ys.toAltSeq.items.extract (i + s) (i + s + 10) := by
      rw [List.extract_eq_take_drop, List.extract_eq_take_drop, List.extract_eq_take_drop]
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop]; omega
      · intro idx hi1 hi2
        simp only [List.length_take, List.length_drop] at hi1 hi2
        simp only [List.getElem_take, List.getElem_drop]
        congr 1; omega
    have hnone := hno10 (i + s) (by omega) (by omega)
    unfold Center.window? at hz10 hnone
    have hn1 : ¬ (s + 10 > (ys.toAltSeq.items.extract i j1).length) := by omega
    have hn2 : ¬ (i + s + 10 > ys.toAltSeq.items.length) := by omega
    simp only [hn1, ↓reduceIte] at hz10
    simp only [hn2, ↓reduceIte, ← hext10] at hnone
    cases hsp : (ys.toAltSeq.items.extract i j1).extract s (s + 10) with
    | nil => simp [hsp] at hz10
    | cons a t1 =>
      cases t1 with
      | nil => simp [hsp] at hz10
      | cons b t2 =>
        cases t2 with
        | nil => simp [hsp] at hz10
        | cons d tail =>
          simp only [hsp] at hz10 hnone
          split at hz10
          · rename_i hk
            simp only [hk, ↓reduceDIte] at hnone
            split at hz10
            · rename_i he
              rw [dite_eq_left_of_eq_true (eq_true he)] at hnone
              cases hnone
            · cases hz10
          · cases hz10
  have hcls1 : carryClass CarryNineParams.default ys.toAltSeq.items past i j1 = some 1 := by
    unfold carryClass
    rw [carrySeed?_default, hseedy]
    have hnrange : (decide (j1 > ys.toAltSeq.items.length) || decide (j1 < seed + 3)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [Option.bind_eq_bind, Option.bind_some, hnrange, Bool.false_eq_true, ↓reduceIte,
      hcapy, Option.isSome_none, Bool.and_false, CarryNineParams.default,
      CarryNineParams.carryBound, hetp, hbew, Bool.and_self]
  intro hwy
  obtain ⟨_, _, hdich⟩ := winners_carry_dichotomy hwy
  rcases hdich with hconf_y | ⟨_, _, _, hno1⟩
  · have hconf' := hconf_y
    simp only [carryNineRule, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hconf'
    rcases hconf' with hsc2 | ⟨⟨_, hat⟩, _⟩
    · have hcy0 : carryClass CarryNineParams.default ys.toAltSeq.items past i j0 = some 0 := by
        rw [carryClass_le_prefix hpre hseed hclt hlt9 le_rfl past, hcls0]
      have hcy1 : carryClass CarryNineParams.default ys.toAltSeq.items past i j0 = some 1 :=
        (carryScore_upgrade_iff _ _ _ _ _).mp (Or.inr hsc2)
      rw [hcy0] at hcy1; cases hcy1
    · unfold atCarryCap at hat
      rw [carrySeed?_default, hseedy] at hat
      simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at hat
      omega
  · exact hno1 j1 hj1_le hcls1

private theorem window?_three_of_extract {xs : List (Seg P)} {s : Nat} {a b c : Seg P}
    (hle : s + 3 ≤ xs.length)
    (hext : xs.extract s (s + 3) = [a, b, c])
    (hk : (Center.seedBounds a b c).1 ≤ (Center.seedBounds a b c).2) :
    Center.window? xs s (s + 3) = some ⟨s, a, b, c, [], hk, by simp⟩ := by
  unfold Center.window?
  simp only [show ¬ (s + 3 > xs.length) from by omega, ↓reduceIte, hext, hk, ↓reduceDIte,
    List.not_mem_nil, false_implies, implies_true]

private theorem window?_five_of_extract {xs : List (Seg P)} {s : Nat} {a b c d e : Seg P}
    (hle : s + 5 ≤ xs.length)
    (hext : xs.extract s (s + 5) = [a, b, c, d, e])
    (hk : (Center.seedBounds a b c).1 ≤ (Center.seedBounds a b c).2)
    (hde : ∀ u ∈ [d, e], overlaps ⟨(Center.seedBounds a b c).1, (Center.seedBounds a b c).2, hk⟩ u.range) :
    Center.window? xs s (s + 5) = some ⟨s, a, b, c, [d, e], hk, hde⟩ := by
  unfold Center.window?
  simp only [show ¬ (s + 5 > xs.length) from by omega, ↓reduceIte, hext, hk, ↓reduceDIte]
  rw [dite_eq_left_of_eq_true (eq_true hde)]

private theorem firstSeedFrom_here {xs : List (Seg P)} {s : Nat}
    (hle : s < xs.length) (hwin : (Center.window? xs s (s + 3)).isSome = true) :
    firstSeedFrom xs s = some s := by
  unfold firstSeedFrom
  cases hsub : xs.length - s with
  | zero => omega
  | succ d => simp [List.range_succ_eq_map, List.map_cons, hwin]

private theorem firstSeedFrom_next {xs : List (Seg P)} {s : Nat}
    (hle : s + 1 < xs.length)
    (hnone : Center.window? xs s (s + 3) = none)
    (hwin : (Center.window? xs (s + 1) (s + 4)).isSome = true) :
    firstSeedFrom xs s = some (s + 1) := by
  unfold firstSeedFrom
  cases hsub : xs.length - s with
  | zero => omega
  | succ d =>
    cases d with
    | zero => omega
    | succ d' =>
      have heq4 : s + 1 + 3 = s + 4 := by omega
      simp [List.range_succ_eq_map, List.map_cons, hnone, heq4, hwin]

private theorem window?_none_of_getElem?_not_overlaps {xs : List (Seg P)} {s t j : Nat}
    {u : Seg P} (hwin3 : ∀ z3 : Center P, Center.window? xs s (s + 3) = some z3 → ¬ overlaps z3.core u.range)
    (hu : xs[t]? = some u) (ht1 : s + 3 ≤ t) (ht2 : t < j) :
    Center.window? xs s j = none := by
  cases h : Center.window? xs s j with
  | none => rfl
  | some z =>
    exfalso
    have hinfo := window?_info h
    have hextr3 : (Center.window? xs s (s + 3)).isSome = true := by
      have hge := (extRun_ge_iff_window?_isSome (k := j - s) (by omega)).mpr
        (by rw [show s + (j - s) = j by omega, h]; rfl)
      exact (extRun_ge_iff_window?_isSome (k := 3) le_rfl).mp (by omega)
    obtain ⟨z3, hz3⟩ := Option.isSome_iff_exists.mp hextr3
    have hcore_eq := window?_same_start_core_eq h hz3
    obtain ⟨u', hu', _, hov⟩ := window?_getElem?_overlaps h (t := t) (by omega) ht2
    rw [hu] at hu'; cases hu'
    rw [hcore_eq] at hov
    exact hwin3 z3 hz3 hov

private theorem expandsWith_of_up {z n : Center P}
    (hcore : z.core.hi < n.core.lo)
    (hlo : n.zZone.hull.lo ≤ z.zZone.hull.hi) :
    expandsWith z n = true := by
  unfold expandsWith relPos
  have hc1 : z.zZone.core = z.core := zZone_core_eq z
  have hc2 : n.zZone.core = n.core := zZone_core_eq n
  have hup : z.zZone.core.hi < n.zZone.core.lo := by rw [hc1, hc2]; exact hcore
  have hngu : ¬ gapUp z.zZone.hull n.zZone.hull := not_lt_of_ge hlo
  have hngd : ¬ gapDown z.zZone.hull n.zZone.hull := by
    unfold gapDown
    have h1 : z.zZone.hull.lo ≤ z.core.hi := le_trans z.zZone.inside.1 (hc1 ▸ z.core.ordered)
    have h2 : n.core.lo ≤ n.zZone.hull.hi := le_trans (hc2 ▸ n.core.ordered) n.zZone.inside.2
    exact not_lt_of_ge (le_of_lt (lt_of_le_of_lt h1 (lt_of_lt_of_le hcore h2)))
  simp [hup, hngu, hngd]

private theorem expandsWith_of_down {z n : Center P}
    (hcore : n.core.hi < z.core.lo)
    (hhi : z.zZone.hull.lo ≤ n.zZone.hull.hi) :
    expandsWith z n = true := by
  unfold expandsWith relPos
  have hc1 : z.zZone.core = z.core := zZone_core_eq z
  have hc2 : n.zZone.core = n.core := zZone_core_eq n
  have hdn : n.zZone.core.hi < z.zZone.core.lo := by rw [hc1, hc2]; exact hcore
  have hngd : ¬ gapDown z.zZone.hull n.zZone.hull := not_lt_of_ge hhi
  have hngu : ¬ gapUp z.zZone.hull n.zZone.hull := by
    unfold gapUp
    have h1 : n.zZone.hull.lo ≤ n.core.hi := le_trans n.zZone.inside.1 (hc2 ▸ n.core.ordered)
    have h2 : z.core.lo ≤ z.zZone.hull.hi := le_trans (hc1 ▸ z.core.ordered) z.zZone.inside.2
    exact not_lt_of_ge (le_of_lt (lt_of_le_of_lt h1 (lt_of_lt_of_le hcore h2)))
  have hnu : ¬ z.zZone.core.hi < n.zZone.core.lo := by
    rw [hc1, hc2]
    exact not_lt_of_ge (le_of_lt (lt_of_le_of_lt n.core.ordered (lt_of_lt_of_le hcore z.core.ordered)))
  simp [hnu, hdn, hngu, hngd]

private theorem extract_of_three {xs : List (Seg P)} {s : Nat} {a b c : Seg P}
    (ha : xs[s]? = some a) (hb : xs[s + 1]? = some b) (hc : xs[s + 2]? = some c) :
    xs.extract s (s + 3) = [a, b, c] := by
  have h2 := (List.getElem?_eq_some_iff.mp hc).1
  rw [List.extract_eq_take_drop]
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro idx hi1 _
    simp only [List.length_take, List.length_drop] at hi1
    simp only [List.getElem_take, List.getElem_drop]
    rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2) with rfl | rfl | rfl
    · have h := ha; rw [List.getElem?_eq_getElem (by omega)] at h; simpa using Option.some.inj h
    · have h := hb; rw [List.getElem?_eq_getElem (by omega)] at h; simpa using Option.some.inj h
    · have h := hc; rw [List.getElem?_eq_getElem (by omega)] at h; simpa using Option.some.inj h

private theorem extract_of_five {xs : List (Seg P)} {s : Nat} {a b c d e : Seg P}
    (ha : xs[s]? = some a) (hb : xs[s + 1]? = some b) (hc : xs[s + 2]? = some c)
    (hd : xs[s + 3]? = some d) (he : xs[s + 4]? = some e) :
    xs.extract s (s + 5) = [a, b, c, d, e] := by
  have h4 := (List.getElem?_eq_some_iff.mp he).1
  rw [List.extract_eq_take_drop]
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro idx hi1 _
    simp only [List.length_take, List.length_drop] at hi1
    simp only [List.getElem_take, List.getElem_drop]
    rcases (by omega : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4) with
      rfl | rfl | rfl | rfl | rfl
    · have h := ha; rw [List.getElem?_eq_getElem (by omega)] at h; simpa using Option.some.inj h
    · have h := hb; rw [List.getElem?_eq_getElem (by omega)] at h; simpa using Option.some.inj h
    · have h := hc; rw [List.getElem?_eq_getElem (by omega)] at h; simpa using Option.some.inj h
    · have h := hd; rw [List.getElem?_eq_getElem (by omega)] at h; simpa using Option.some.inj h
    · have h := he; rw [List.getElem?_eq_getElem (by omega)] at h; simpa using Option.some.inj h

private theorem exists_strict_upper [NoMaxOrder P] {xs : List (Seg P)} (hne : xs ≠ []) :
    ∃ H : P, ∀ u ∈ xs, u.range.hi < H := by
  induction xs with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil =>
      obtain ⟨H, hH⟩ := exists_gt a.range.hi
      exact ⟨H, by simp [hH]⟩
    | cons b t' =>
      obtain ⟨H1, hH1⟩ := ih (by simp)
      obtain ⟨H, hH⟩ := exists_gt (max a.range.hi H1)
      refine ⟨H, ?_⟩
      intro u hu
      rw [List.mem_cons] at hu
      rcases hu with rfl | ht
      · exact lt_of_le_of_lt (le_max_left _ _) hH
      · exact lt_trans (hH1 u ht) (lt_of_le_of_lt (le_max_right _ _) hH)

private theorem exists_strict_lower [NoMinOrder P] {xs : List (Seg P)} (hne : xs ≠ []) :
    ∃ L : P, ∀ u ∈ xs, L < u.range.lo := by
  induction xs with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil =>
      obtain ⟨L, hL⟩ := exists_lt a.range.lo
      exact ⟨L, by simp [hL]⟩
    | cons b t' =>
      obtain ⟨L1, hL1⟩ := ih (by simp)
      obtain ⟨L, hL⟩ := exists_lt (min a.range.lo L1)
      refine ⟨L, ?_⟩
      intro u hu
      rw [List.mem_cons] at hu
      rcases hu with rfl | ht
      · exact lt_of_lt_of_le hL (min_le_left _ _)
      · exact lt_trans (lt_of_lt_of_le hL (min_le_right _ _)) (hL1 u ht)

private theorem ordinary_block_unpack {i seed c : Nat} {xs : Zigzag P} {past : List Nat}
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hord : carryScore CarryNineParams.default xs.toAltSeq.items past i c = some 0)
    (hge4 : seed + 4 ≤ c) (hlt9 : c < seed + 9) :
    ∃ (zMax : Center P) (leave : Seg P),
      Center.window? xs.toAltSeq.items seed c = some zMax ∧
      xs.toAltSeq.items[c]? = some leave ∧
      ¬ zMax.extendsWith leave ∧
      ((zMax.core.hi < leave.range.lo ∧ leave.dir = .down) ∨
       (leave.range.hi < zMax.core.lo ∧ leave.dir = .up)) := by
  have hcls0 : carryClass CarryNineParams.default xs.toAltSeq.items past i c = some 0 :=
    (carryScore_eq_zero_iff CarryNineParams.default xs.toAltSeq.items past i c).mp hord
  obtain ⟨s', hs', hcases⟩ := carryClass_default_eq_zero_cases hcls0
  rw [hseed] at hs'; cases hs'
  rcases hcases with ⟨rfl, _⟩ | ⟨_, _, zMax, leave, hzw, hlv, hnot⟩
  · omega
  · have hclt := (List.getElem?_eq_some_iff.mp hlv).1
    have hlv_eq : xs.toAltSeq.items[c]'hclt = leave := by
      rw [List.getElem?_eq_getElem hclt] at hlv; exact Option.some.inj hlv
    obtain ⟨sPrev, hsPrev, _, hovPrev⟩ := window?_getElem?_overlaps hzw (t := c - 1) (by omega) (by omega)
    have hsp_eq : xs.toAltSeq.items[c - 1]'(by omega) = sPrev := by
      rw [List.getElem?_eq_getElem (by omega)] at hsPrev; exact Option.some.inj hsPrev
    have hja : JoinedAltPair sPrev leave := by
      rw [← hsp_eq, ← hlv_eq]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ c)] using zigzag_joinedAltPair xs (i := c - 1) (by omega)
    refine ⟨zMax, leave, hzw, hlv, hnot, ?_⟩
    rcases (not_extendsWith_iff zMax leave).mp hnot with hup | hdn
    · obtain ⟨_, hdir_lv, _⟩ := leavesUp_thirdBuyEvent_of_joinedAlt hovPrev hup hja
      exact Or.inl ⟨hup, hdir_lv⟩
    · obtain ⟨_, hdir_lv, _⟩ := leavesDown_thirdSellEvent_of_joinedAlt hovPrev hdn hja
      exact Or.inr ⟨hdn, hdir_lv⟩

/-! ## 三、猜想 6 四条一般下界定理 -/

/-- **猜想 6（奇数长普通块永不终局下界，`L = ∞`）**：
对任意 `LinearOrder P`，前枢长为 5 或 7 的普通脱核块（`c = seed + 5 ∨ c = seed + 7`）
在任意前缀长度下都未定。 -/
theorem odd_ordinary_unfinalized {k i seed c : Nat} {xs : Zigzag P} {past : List Nat}
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hw : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [c])
    (hord : carryScore CarryNineParams.default xs.toAltSeq.items past i c = some 0)
    (hodd : c = seed + 5 ∨ c = seed + 7) :
    ¬ FinalizedAt k xs past i c := by
  intro hfin
  have hne : xs.toAltSeq.items ≠ [] := by
    intro hnil
    have hmem := (firstSeedFrom_props hseed).2.1
    rw [hnil] at hmem; simp at hmem
  obtain ⟨ys, hpre, hlen⟩ := exists_zigzag_pad_flat xs hne (c + 4)
  obtain ⟨j', hwy, hlt⟩ := odd_ordinary_always_rewritten_within_four hpre hseed hw hord hodd (by omega)
  have hfin_y := hfin ys hpre
  rw [hfin_y] at hwy
  injection hwy with hEq
  omega

/-- **猜想 6（延迟 1 必未定，涵盖 `ord_c8_lead0` 的 `L ≥ 2` 下界）**：
在 `[NoMinOrder P] [NoMaxOrder P]` 下，任意普通脱核块（`seed + 4 ≤ c < seed + 9`）
在前缀长度 `xs.length = c + 1` 时均未定：存在 5 段「逃离全部旧核后回拉」的 `Zigzag` 延长将其改写。 -/
theorem ord_ge4_unfinalized_at_delay_one [NoMinOrder P] [NoMaxOrder P]
    {k i seed c : Nat} {xs : Zigzag P} {past : List Nat}
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hw : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [c])
    (hord : carryScore CarryNineParams.default xs.toAltSeq.items past i c = some 0)
    (hge4 : seed + 4 ≤ c) (hlt9 : c < seed + 9)
    (hlen : xs.toAltSeq.items.length = c + 1) :
    ¬ FinalizedAt k xs past i c := by
  intro hfin
  obtain ⟨zMax, leave, hzw, hlv, hnot, hdir_case⟩ := ordinary_block_unpack hseed hord hge4 hlt9
  have hne : xs.toAltSeq.items ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hlast_eq : xs.toAltSeq.items.getLast hne = leave := by
    rw [List.getLast_eq_getElem]
    have h := hlv; rw [List.getElem?_eq_getElem (by omega)] at h
    simpa [hlen] using Option.some.inj h
  have hlv_mem : leave ∈ xs.toAltSeq.items := by
    rw [← hlast_eq]; exact List.getLast_mem hne
  rcases hdir_case with ⟨hup, hdir_lv⟩ | ⟨hdn, hdir_lv⟩
  · obtain ⟨H, hH⟩ := exists_strict_upper hne
    have hH_lv : leave.range.hi < H := hH leave hlv_mem
    have hpc_le_H : leave.range.lo ≤ H := le_of_lt (lt_of_le_of_lt leave.range.ordered hH_lv)
    have hcore_le_H : zMax.core.lo ≤ H :=
      le_of_lt (lt_of_le_of_lt zMax.core.ordered (lt_trans hup (lt_of_le_of_lt leave.range.ordered hH_lv)))
    let s1 := mkZigSeg .up leave.range.lo H hpc_le_H
    let s2 := mkZigSeg .down H H (le_refl H)
    let s3 := mkZigSeg .up H H (le_refl H)
    let s4 := mkZigSeg .down zMax.core.lo H hcore_le_H
    let s5 := mkZigSeg .up zMax.core.lo H hcore_le_H
    have hd1 : (xs.toAltSeq.items.getLast hne).dir ≠ s1.dir := by
      rw [hlast_eq, hdir_lv]; simp only [s1, mkZigSeg_dir]; decide
    have hj1 : (xs.toAltSeq.items.getLast hne).zigEnd = s1.zigStart := by
      rw [hlast_eq]; simp [Seg.zigEnd, hdir_lv, s1, mkZigSeg_zigStart_up]
    let y1 := zigzagSnoc xs s1 hne hd1 hj1
    have hne1 : y1.toAltSeq.items ≠ [] := by simp [y1, zigzagSnoc_items]
    have hd2 : (y1.toAltSeq.items.getLast hne1).dir ≠ s2.dir := by
      rw [zigzagSnoc_getLast]; simp only [s1, s2, mkZigSeg_dir]; decide
    have hj2 : (y1.toAltSeq.items.getLast hne1).zigEnd = s2.zigStart := by
      rw [zigzagSnoc_getLast]; rfl
    let y2 := zigzagSnoc y1 s2 hne1 hd2 hj2
    have hne2 : y2.toAltSeq.items ≠ [] := by simp [y2, zigzagSnoc_items]
    have hd3 : (y2.toAltSeq.items.getLast hne2).dir ≠ s3.dir := by
      rw [zigzagSnoc_getLast]; simp only [s2, s3, mkZigSeg_dir]; decide
    have hj3 : (y2.toAltSeq.items.getLast hne2).zigEnd = s3.zigStart := by
      rw [zigzagSnoc_getLast]; rfl
    let y3 := zigzagSnoc y2 s3 hne2 hd3 hj3
    have hne3 : y3.toAltSeq.items ≠ [] := by simp [y3, zigzagSnoc_items]
    have hd4 : (y3.toAltSeq.items.getLast hne3).dir ≠ s4.dir := by
      rw [zigzagSnoc_getLast]; simp only [s3, s4, mkZigSeg_dir]; decide
    have hj4 : (y3.toAltSeq.items.getLast hne3).zigEnd = s4.zigStart := by
      rw [zigzagSnoc_getLast]; rfl
    let y4 := zigzagSnoc y3 s4 hne3 hd4 hj4
    have hne4 : y4.toAltSeq.items ≠ [] := by simp [y4, zigzagSnoc_items]
    have hd5 : (y4.toAltSeq.items.getLast hne4).dir ≠ s5.dir := by
      rw [zigzagSnoc_getLast]; simp only [s4, s5, mkZigSeg_dir]; decide
    have hj5 : (y4.toAltSeq.items.getLast hne4).zigEnd = s5.zigStart := by
      rw [zigzagSnoc_getLast]; rfl
    let ys := zigzagSnoc y4 s5 hne4 hd5 hj5
    have hys_items : ys.toAltSeq.items = xs.toAltSeq.items ++ [s1, s2, s3, s4, s5] := by
      simp [ys, y4, y3, y2, y1, zigzagSnoc_items, List.append_assoc]
    have hpre : xs.toAltSeq.items <+: ys.toAltSeq.items := by
      rw [hys_items]; exact List.prefix_append _ _
    have hylen : ys.toAltSeq.items.length = c + 6 := by simp [hys_items, hlen]
    have htake : ys.toAltSeq.items.take (c + 6) = ys.toAltSeq.items :=
      List.take_of_length_le (by omega)
    have hgc : ys.toAltSeq.items[c]? = some leave := by
      rw [← getElem?_of_prefix hpre (by omega), hlv]
    have hg1 : ys.toAltSeq.items[c + 1]? = some s1 := by
      rw [hys_items, List.getElem?_append_right (by omega)]; simp [hlen]
    have hg2 : ys.toAltSeq.items[c + 2]? = some s2 := by
      rw [hys_items, List.getElem?_append_right (by omega)]
      have hidx : c + 2 - xs.toAltSeq.items.length = 1 := by omega
      simp [hidx]
    have hg3 : ys.toAltSeq.items[c + 3]? = some s3 := by
      rw [hys_items, List.getElem?_append_right (by omega)]
      have hidx : c + 3 - xs.toAltSeq.items.length = 2 := by omega
      simp [hidx]
    have hg4 : ys.toAltSeq.items[c + 4]? = some s4 := by
      rw [hys_items, List.getElem?_append_right (by omega)]
      have hidx : c + 4 - xs.toAltSeq.items.length = 3 := by omega
      simp [hidx]
    have hg5 : ys.toAltSeq.items[c + 5]? = some s5 := by
      rw [hys_items, List.getElem?_append_right (by omega)]
      have hidx : c + 5 - xs.toAltSeq.items.length = 4 := by omega
      simp [hidx]
    have hno_c : Center.window? ys.toAltSeq.items c (c + 3) = none := by
      have hext := extract_of_three hgc hg1 hg2
      unfold Center.window?
      simp only [show ¬ (c + 3 > ys.toAltSeq.items.length) from by omega, ↓reduceIte, hext]
      have hlt : (Center.seedBounds leave s1 s2).2 < (Center.seedBounds leave s1 s2).1 := by
        simp only [Center.seedBounds, s1, s2, mkZigSeg_range]
        exact lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _))
          (lt_of_lt_of_le hH_lv (le_max_right _ _))
      have hnk : ¬ (Center.seedBounds leave s1 s2).1 ≤ (Center.seedBounds leave s1 s2).2 := not_le_of_gt hlt
      simp only [hnk, ↓reduceDIte]
    have hcore_lo : (Center.seedBounds s1 s2 s3).1 = H := by
      simp only [Center.seedBounds, s1, s2, s3, mkZigSeg_range]
      rw [max_eq_right hpc_le_H, max_self]
    have hcore_hi : (Center.seedBounds s1 s2 s3).2 = H := by
      simp only [Center.seedBounds, s1, s2, s3, mkZigSeg_range]
      rw [min_self, min_self]
    have hk_n : (Center.seedBounds s1 s2 s3).1 ≤ (Center.seedBounds s1 s2 s3).2 := by
      rw [hcore_lo, hcore_hi]
    have hwin_n3 : Center.window? ys.toAltSeq.items (c + 1) (c + 4) =
        some ⟨c + 1, s1, s2, s3, [], hk_n, by simp⟩ :=
      window?_three_of_extract (by omega)
        (extract_of_three hg1 (by simpa [Nat.add_assoc] using hg2) (by simpa [Nat.add_assoc] using hg3)) hk_n
    have hnt : firstSeedFrom (ys.toAltSeq.items.take (c + 6)) c = some (c + 1) := by
      rw [htake]
      exact firstSeedFrom_next (by omega) hno_c (by rw [hwin_n3]; rfl)
    have hde : ∀ u ∈ [s4, s5],
        overlaps ⟨(Center.seedBounds s1 s2 s3).1, (Center.seedBounds s1 s2 s3).2, hk_n⟩ u.range := by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;>
        simp [overlaps, hcore_lo, hcore_hi, s4, s5, mkZigSeg_range, hcore_le_H]
    let nxt : Center P := ⟨c + 1, s1, s2, s3, [s4, s5], hk_n, hde⟩
    have hwnt : Center.window? (ys.toAltSeq.items.take (c + 6)) (c + 1) (c + 6) = some nxt := by
      rw [htake]
      exact window?_five_of_extract (by omega)
        (extract_of_five hg1 (by simpa [Nat.add_assoc] using hg2)
          (by simpa [Nat.add_assoc] using hg3) (by simpa [Nat.add_assoc] using hg4)
          (by simpa [Nat.add_assoc] using hg5)) hk_n hde
    have hexp : expandsWith zMax nxt = true := by
      have hcore_lt : zMax.core.hi < nxt.core.lo := by
        change zMax.core.hi < (Center.seedBounds s1 s2 s3).1
        rw [hcore_lo]; exact lt_trans hup (lt_of_le_of_lt leave.range.ordered hH_lv)
      have hs5_mem : s5 ∈ nxt.zSegs := by
        simp [nxt, Center.zSegs, Center.cover, s1, s5, mkZigSeg_dir]
      have hlo_le : nxt.zZone.hull.lo ≤ zMax.core.lo :=
        (zZone_hull_le_hi_of_mem_zSegs nxt hs5_mem).1
      have hz_hi : zMax.core.lo ≤ zMax.zZone.hull.hi :=
        le_trans zMax.core.ordered (zZone_core_eq zMax ▸ zMax.zZone.inside.2)
      exact expandsWith_of_up hcore_lt (le_trans hlo_le hz_hi)
    have hno10 : ∀ s, i ≤ s → s + 10 ≤ c + 6 →
        Center.window? ys.toAltSeq.items s (s + 10) = none := by
      intro s hs1 hs2
      by_cases hlt_s : s < seed
      · have hseedy := firstSeedFrom_prefix hpre hseed
        have hbef := (firstSeedFrom_props hseedy).2.2.2 s hs1 hlt_s
        cases h : Center.window? ys.toAltSeq.items s (s + 10) with
        | none => rfl
        | some z10 =>
          exfalso
          have h10y : 10 ≤ extRun ys.toAltSeq.items s :=
            (extRun_ge_iff_window?_isSome (xs := ys.toAltSeq.items) (s := s) (k := 10) (by omega)).mpr (by rw [h]; rfl)
          have h3y := (extRun_ge_iff_window?_isSome (xs := ys.toAltSeq.items) (s := s) (k := 3) le_rfl).mp (by omega)
          rw [h3y] at hbef; cases hbef
      · by_cases heq_s : s = seed
        · rw [heq_s]
          exact window?_none_of_not_extendsWith (by rw [window?_prefix hpre (j := c) (by omega), hzw])
            hgc hnot (t := seed + 10) (by omega)
        · refine window?_none_of_getElem?_not_overlaps (t := c + 2) (j := s + 10) ?_ hg2 (by omega) (by omega)
          intro z3 hz3 hov
          obtain ⟨_, ha_eq, _, _⟩ := window?_abc hz3
          have ha_mem : z3.a ∈ xs.toAltSeq.items := by
            have hg : ys.toAltSeq.items[s]? = some z3.a := by
              rw [List.getElem?_eq_getElem (by omega), ha_eq]
            rw [← getElem?_of_prefix hpre (by omega)] at hg
            exact List.mem_of_getElem? hg
          have hhi_lt : z3.core.hi < H := lt_of_le_of_lt (core_hi_le_a z3) (hH z3.a ha_mem)
          have hle : H ≤ z3.core.hi :=
            le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
          exact not_lt_of_ge hle hhi_lt
    have hneq := not_winners_of_post_window hpre hseed hw hord (by omega) hlt9 hzw hlv hnot
      (by omega) (by omega) hnt hwnt (by simp [nxt, Center.cover]) hexp hno10
    exact hneq (hfin ys hpre)
  · obtain ⟨L, hL⟩ := exists_strict_lower hne
    have hL_lv : L < leave.range.lo := hL leave hlv_mem
    have hL_le_pc : L ≤ leave.range.hi := le_of_lt (lt_of_lt_of_le hL_lv leave.range.ordered)
    have hL_le_core : L ≤ zMax.core.hi :=
      le_of_lt (lt_trans hL_lv (lt_of_le_of_lt leave.range.ordered (lt_of_lt_of_le hdn zMax.core.ordered)))
    let s1 := mkZigSeg .down L leave.range.hi hL_le_pc
    let s2 := mkZigSeg .up L L (le_refl L)
    let s3 := mkZigSeg .down L L (le_refl L)
    let s4 := mkZigSeg .up L zMax.core.hi hL_le_core
    let s5 := mkZigSeg .down L zMax.core.hi hL_le_core
    have hd1 : (xs.toAltSeq.items.getLast hne).dir ≠ s1.dir := by
      rw [hlast_eq, hdir_lv]; simp only [s1, mkZigSeg_dir]; decide
    have hj1 : (xs.toAltSeq.items.getLast hne).zigEnd = s1.zigStart := by
      rw [hlast_eq]; simp [Seg.zigEnd, hdir_lv, s1, mkZigSeg_zigStart_down]
    let y1 := zigzagSnoc xs s1 hne hd1 hj1
    have hne1 : y1.toAltSeq.items ≠ [] := by simp [y1, zigzagSnoc_items]
    have hd2 : (y1.toAltSeq.items.getLast hne1).dir ≠ s2.dir := by
      rw [zigzagSnoc_getLast]; simp only [s1, s2, mkZigSeg_dir]; decide
    have hj2 : (y1.toAltSeq.items.getLast hne1).zigEnd = s2.zigStart := by
      rw [zigzagSnoc_getLast]; rfl
    let y2 := zigzagSnoc y1 s2 hne1 hd2 hj2
    have hne2 : y2.toAltSeq.items ≠ [] := by simp [y2, zigzagSnoc_items]
    have hd3 : (y2.toAltSeq.items.getLast hne2).dir ≠ s3.dir := by
      rw [zigzagSnoc_getLast]; simp only [s2, s3, mkZigSeg_dir]; decide
    have hj3 : (y2.toAltSeq.items.getLast hne2).zigEnd = s3.zigStart := by
      rw [zigzagSnoc_getLast]; rfl
    let y3 := zigzagSnoc y2 s3 hne2 hd3 hj3
    have hne3 : y3.toAltSeq.items ≠ [] := by simp [y3, zigzagSnoc_items]
    have hd4 : (y3.toAltSeq.items.getLast hne3).dir ≠ s4.dir := by
      rw [zigzagSnoc_getLast]; simp only [s3, s4, mkZigSeg_dir]; decide
    have hj4 : (y3.toAltSeq.items.getLast hne3).zigEnd = s4.zigStart := by
      rw [zigzagSnoc_getLast]; rfl
    let y4 := zigzagSnoc y3 s4 hne3 hd4 hj4
    have hne4 : y4.toAltSeq.items ≠ [] := by simp [y4, zigzagSnoc_items]
    have hd5 : (y4.toAltSeq.items.getLast hne4).dir ≠ s5.dir := by
      rw [zigzagSnoc_getLast]; simp only [s4, s5, mkZigSeg_dir]; decide
    have hj5 : (y4.toAltSeq.items.getLast hne4).zigEnd = s5.zigStart := by
      rw [zigzagSnoc_getLast]; rfl
    let ys := zigzagSnoc y4 s5 hne4 hd5 hj5
    have hys_items : ys.toAltSeq.items = xs.toAltSeq.items ++ [s1, s2, s3, s4, s5] := by
      simp [ys, y4, y3, y2, y1, zigzagSnoc_items, List.append_assoc]
    have hpre : xs.toAltSeq.items <+: ys.toAltSeq.items := by
      rw [hys_items]; exact List.prefix_append _ _
    have hylen : ys.toAltSeq.items.length = c + 6 := by simp [hys_items, hlen]
    have htake : ys.toAltSeq.items.take (c + 6) = ys.toAltSeq.items :=
      List.take_of_length_le (by omega)
    have hgc : ys.toAltSeq.items[c]? = some leave := by
      rw [← getElem?_of_prefix hpre (by omega), hlv]
    have hg1 : ys.toAltSeq.items[c + 1]? = some s1 := by
      rw [hys_items, List.getElem?_append_right (by omega)]; simp [hlen]
    have hg2 : ys.toAltSeq.items[c + 2]? = some s2 := by
      rw [hys_items, List.getElem?_append_right (by omega)]
      have hidx : c + 2 - xs.toAltSeq.items.length = 1 := by omega
      simp [hidx]
    have hg3 : ys.toAltSeq.items[c + 3]? = some s3 := by
      rw [hys_items, List.getElem?_append_right (by omega)]
      have hidx : c + 3 - xs.toAltSeq.items.length = 2 := by omega
      simp [hidx]
    have hg4 : ys.toAltSeq.items[c + 4]? = some s4 := by
      rw [hys_items, List.getElem?_append_right (by omega)]
      have hidx : c + 4 - xs.toAltSeq.items.length = 3 := by omega
      simp [hidx]
    have hg5 : ys.toAltSeq.items[c + 5]? = some s5 := by
      rw [hys_items, List.getElem?_append_right (by omega)]
      have hidx : c + 5 - xs.toAltSeq.items.length = 4 := by omega
      simp [hidx]
    have hno_c : Center.window? ys.toAltSeq.items c (c + 3) = none := by
      have hext := extract_of_three hgc hg1 hg2
      unfold Center.window?
      simp only [show ¬ (c + 3 > ys.toAltSeq.items.length) from by omega, ↓reduceIte, hext]
      have hlt : (Center.seedBounds leave s1 s2).2 < (Center.seedBounds leave s1 s2).1 := by
        simp only [Center.seedBounds, s1, s2, mkZigSeg_range]
        exact lt_of_le_of_lt (min_le_right _ _)
          (lt_of_lt_of_le hL_lv (le_trans (le_max_left _ _) (le_max_left _ _)))
      have hnk : ¬ (Center.seedBounds leave s1 s2).1 ≤ (Center.seedBounds leave s1 s2).2 := not_le_of_gt hlt
      simp only [hnk, ↓reduceDIte]
    have hcore_lo : (Center.seedBounds s1 s2 s3).1 = L := by
      simp only [Center.seedBounds, s1, s2, s3, mkZigSeg_range]
      rw [max_self, max_self]
    have hcore_hi : (Center.seedBounds s1 s2 s3).2 = L := by
      simp only [Center.seedBounds, s1, s2, s3, mkZigSeg_range]
      rw [min_eq_right hL_le_pc, min_self]
    have hk_n : (Center.seedBounds s1 s2 s3).1 ≤ (Center.seedBounds s1 s2 s3).2 := by
      rw [hcore_lo, hcore_hi]
    have hwin_n3 : Center.window? ys.toAltSeq.items (c + 1) (c + 4) =
        some ⟨c + 1, s1, s2, s3, [], hk_n, by simp⟩ :=
      window?_three_of_extract (by omega)
        (extract_of_three hg1 (by simpa [Nat.add_assoc] using hg2) (by simpa [Nat.add_assoc] using hg3)) hk_n
    have hnt : firstSeedFrom (ys.toAltSeq.items.take (c + 6)) c = some (c + 1) := by
      rw [htake]
      exact firstSeedFrom_next (by omega) hno_c (by rw [hwin_n3]; rfl)
    have hde : ∀ u ∈ [s4, s5],
        overlaps ⟨(Center.seedBounds s1 s2 s3).1, (Center.seedBounds s1 s2 s3).2, hk_n⟩ u.range := by
      intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;>
        simp [overlaps, hcore_lo, hcore_hi, s4, s5, mkZigSeg_range, hL_le_core]
    let nxt : Center P := ⟨c + 1, s1, s2, s3, [s4, s5], hk_n, hde⟩
    have hwnt : Center.window? (ys.toAltSeq.items.take (c + 6)) (c + 1) (c + 6) = some nxt := by
      rw [htake]
      exact window?_five_of_extract (by omega)
        (extract_of_five hg1 (by simpa [Nat.add_assoc] using hg2)
          (by simpa [Nat.add_assoc] using hg3) (by simpa [Nat.add_assoc] using hg4)
          (by simpa [Nat.add_assoc] using hg5)) hk_n hde
    have hexp : expandsWith zMax nxt = true := by
      have hcore_lt : nxt.core.hi < zMax.core.lo := by
        change (Center.seedBounds s1 s2 s3).2 < zMax.core.lo
        rw [hcore_hi]; exact lt_trans hL_lv (lt_of_le_of_lt leave.range.ordered hdn)
      have hs5_mem : s5 ∈ nxt.zSegs := by
        simp [nxt, Center.zSegs, Center.cover, s1, s5, mkZigSeg_dir]
      have hhi_ge : zMax.core.hi ≤ nxt.zZone.hull.hi :=
        (zZone_hull_le_hi_of_mem_zSegs nxt hs5_mem).2
      have hz_lo : zMax.zZone.hull.lo ≤ zMax.core.hi :=
        le_trans (zZone_core_eq zMax ▸ zMax.zZone.inside.1) zMax.core.ordered
      exact expandsWith_of_down hcore_lt (le_trans hz_lo hhi_ge)
    have hno10 : ∀ s, i ≤ s → s + 10 ≤ c + 6 →
        Center.window? ys.toAltSeq.items s (s + 10) = none := by
      intro s hs1 hs2
      by_cases hlt_s : s < seed
      · have hseedy := firstSeedFrom_prefix hpre hseed
        have hbef := (firstSeedFrom_props hseedy).2.2.2 s hs1 hlt_s
        cases h : Center.window? ys.toAltSeq.items s (s + 10) with
        | none => rfl
        | some z10 =>
          exfalso
          have h10y : 10 ≤ extRun ys.toAltSeq.items s :=
            (extRun_ge_iff_window?_isSome (xs := ys.toAltSeq.items) (s := s) (k := 10) (by omega)).mpr (by rw [h]; rfl)
          have h3y := (extRun_ge_iff_window?_isSome (xs := ys.toAltSeq.items) (s := s) (k := 3) le_rfl).mp (by omega)
          rw [h3y] at hbef; cases hbef
      · by_cases heq_s : s = seed
        · rw [heq_s]
          exact window?_none_of_not_extendsWith (by rw [window?_prefix hpre (j := c) (by omega), hzw])
            hgc hnot (t := seed + 10) (by omega)
        · refine window?_none_of_getElem?_not_overlaps (t := c + 2) (j := s + 10) ?_ hg2 (by omega) (by omega)
          intro z3 hz3 hov
          obtain ⟨_, ha_eq, _, _⟩ := window?_abc hz3
          have ha_mem : z3.a ∈ xs.toAltSeq.items := by
            have hg : ys.toAltSeq.items[s]? = some z3.a := by
              rw [List.getElem?_eq_getElem (by omega), ha_eq]
            rw [← getElem?_of_prefix hpre (by omega)] at hg
            exact List.mem_of_getElem? hg
          have hlo_gt : L < z3.core.lo := lt_of_lt_of_le (hL z3.a ha_mem) (core_lo_ge_a z3)
          have hle : z3.core.lo ≤ L :=
            le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _))
          exact not_lt_of_ge hle hlo_gt
    have hneq := not_winners_of_post_window hpre hseed hw hord (by omega) hlt9 hzw hlv hnot
      (by omega) (by omega) hnt hwnt (by simp [nxt, Center.cover]) hexp hno10
    exact hneq (hfin ys hpre)

/-- **猜想 6（延迟 2 必未定，无需无界序）**：
对任意 `LinearOrder P`，当 `seed + 4 ≤ c ≤ seed + 7` 或带前导段 8 段块（`c = seed + 8 ∧ i + 1 ≤ seed`）
在前缀长度 `xs.length = c + 2` 时均未定：仅需追加 1 段回拉至 `zMax.core` 即可触发途径二改写。 -/
theorem ord_unfinalized_at_delay_two {k i seed c : Nat} {xs : Zigzag P} {past : List Nat}
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hw : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [c])
    (hord : carryScore CarryNineParams.default xs.toAltSeq.items past i c = some 0)
    (hdom : (seed + 4 ≤ c ∧ c ≤ seed + 7) ∨ (c = seed + 8 ∧ i + 1 ≤ seed))
    (hlen : xs.toAltSeq.items.length = c + 2) :
    ¬ FinalizedAt k xs past i c := by
  intro hfin
  have hge4 : seed + 4 ≤ c := by omega
  have hlt9 : c < seed + 9 := by omega
  obtain ⟨zMax, leave, hzw, hlv, hnot, hdir_case⟩ := ordinary_block_unpack hseed hord hge4 hlt9
  have hne : xs.toAltSeq.items ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  set sC1 := xs.toAltSeq.items[c + 1]'(by omega)
  have hlast_eq : xs.toAltSeq.items.getLast hne = sC1 := by
    rw [List.getLast_eq_getElem]; simp [sC1, hlen]
  have hlv_eq : xs.toAltSeq.items[c]'(by omega) = leave := by
    have h := hlv; rw [List.getElem?_eq_getElem (by omega)] at h; exact Option.some.inj h
  have hja_c : JoinedAltPair leave sC1 := by
    rw [← hlv_eq]; exact zigzag_joinedAltPair xs (i := c) (by omega)
  have hbuild : ∃ (ys : Zigzag P) (nxt : Center P),
      xs.toAltSeq.items <+: ys.toAltSeq.items ∧
      ys.toAltSeq.items.length = c + 3 ∧
      Center.window? ys.toAltSeq.items c (c + 3) = some nxt ∧
      nxt.cover.length = 3 ∧
      expandsWith zMax nxt = true := by
    rcases hdir_case with ⟨hup, hdir_lv⟩ | ⟨hdn, hdir_lv⟩
    · have hd_c1 : sC1.dir = .up := by
        cases h : sC1.dir with | up => rfl | down => exact False.elim (hja_c.1 (hdir_lv.trans h.symm))
      have hlo_c1 : leave.range.lo = sC1.range.lo := by
        simpa [Seg.zigEnd, Seg.zigStart, hdir_lv, hd_c1] using hja_c.2
      have hcore_le : zMax.core.lo ≤ sC1.range.hi :=
        le_of_lt (lt_of_le_of_lt zMax.core.ordered (lt_of_lt_of_le hup (hlo_c1 ▸ sC1.range.ordered)))
      let s2 := mkZigSeg .down zMax.core.lo sC1.range.hi hcore_le
      have hd2 : (xs.toAltSeq.items.getLast hne).dir ≠ s2.dir := by
        rw [hlast_eq, hd_c1]; simp only [s2, mkZigSeg_dir]; decide
      have hj2 : (xs.toAltSeq.items.getLast hne).zigEnd = s2.zigStart := by
        rw [hlast_eq]; simp [Seg.zigEnd, hd_c1, s2, mkZigSeg_zigStart_down]
      let ys := zigzagSnoc xs s2 hne hd2 hj2
      have hpre : xs.toAltSeq.items <+: ys.toAltSeq.items := zigzagSnoc_prefix xs s2 hne hd2 hj2
      have hylen : ys.toAltSeq.items.length = c + 3 := by simp [ys, zigzagSnoc_items, hlen]
      have hgc : ys.toAltSeq.items[c]? = some leave := by
        rw [← getElem?_of_prefix hpre (by omega), hlv]
      have hg1 : ys.toAltSeq.items[c + 1]? = some sC1 := by
        rw [← getElem?_of_prefix hpre (by omega), List.getElem?_eq_getElem (by omega)]
      have hg2 : ys.toAltSeq.items[c + 2]? = some s2 := by
        rw [zigzagSnoc_items, List.getElem?_append_right (by omega)]; simp [hlen]
      have hk_n : (Center.seedBounds leave sC1 s2).1 ≤ (Center.seedBounds leave sC1 s2).2 := by
        have hz_le_c1 : zMax.core.lo ≤ sC1.range.lo :=
          le_of_lt (lt_of_le_of_lt zMax.core.ordered (hlo_c1 ▸ hup))
        have hlo_le_lv : sC1.range.lo ≤ leave.range.hi := hlo_c1 ▸ leave.range.ordered
        exact seedBounds_le_of (hlo_c1 ▸ sC1.range.ordered) (hlo_c1 ▸ sC1.range.ordered)
          hlo_le_lv sC1.range.ordered (le_trans hz_le_c1 hlo_le_lv) hcore_le
      let nxt : Center P := ⟨c, leave, sC1, s2, [], hk_n, by simp⟩
      have hwin : Center.window? ys.toAltSeq.items c (c + 3) = some nxt :=
        window?_three_of_extract (by omega) (extract_of_three hgc hg1 hg2) hk_n
      have hexp : expandsWith zMax nxt = true := by
        have hcore_lt : zMax.core.hi < nxt.core.lo := lt_of_lt_of_le hup (core_lo_ge_a nxt)
        have hs2_mem : s2 ∈ nxt.zSegs := by
          simp [nxt, Center.zSegs, Center.cover, hdir_lv, s2, mkZigSeg_dir]
        have hlo_le : nxt.zZone.hull.lo ≤ zMax.core.lo :=
          (zZone_hull_le_hi_of_mem_zSegs nxt hs2_mem).1
        have hz_hi : zMax.core.lo ≤ zMax.zZone.hull.hi :=
          le_trans zMax.core.ordered (zZone_core_eq zMax ▸ zMax.zZone.inside.2)
        exact expandsWith_of_up hcore_lt (le_trans hlo_le hz_hi)
      exact ⟨ys, nxt, hpre, hylen, hwin, rfl, hexp⟩
    · have hd_c1 : sC1.dir = .down := by
        cases h : sC1.dir with | down => rfl | up => exact False.elim (hja_c.1 (hdir_lv.trans h.symm))
      have hhi_c1 : leave.range.hi = sC1.range.hi := by
        simpa [Seg.zigEnd, Seg.zigStart, hdir_lv, hd_c1] using hja_c.2
      have hle_core : sC1.range.lo ≤ zMax.core.hi :=
        le_of_lt (lt_of_le_of_lt (hhi_c1 ▸ sC1.range.ordered) (lt_of_lt_of_le hdn zMax.core.ordered))
      let s2 := mkZigSeg .up sC1.range.lo zMax.core.hi hle_core
      have hd2 : (xs.toAltSeq.items.getLast hne).dir ≠ s2.dir := by
        rw [hlast_eq, hd_c1]; simp only [s2, mkZigSeg_dir]; decide
      have hj2 : (xs.toAltSeq.items.getLast hne).zigEnd = s2.zigStart := by
        rw [hlast_eq]; simp [Seg.zigEnd, hd_c1, s2, mkZigSeg_zigStart_up]
      let ys := zigzagSnoc xs s2 hne hd2 hj2
      have hpre : xs.toAltSeq.items <+: ys.toAltSeq.items := zigzagSnoc_prefix xs s2 hne hd2 hj2
      have hylen : ys.toAltSeq.items.length = c + 3 := by simp [ys, zigzagSnoc_items, hlen]
      have hgc : ys.toAltSeq.items[c]? = some leave := by
        rw [← getElem?_of_prefix hpre (by omega), hlv]
      have hg1 : ys.toAltSeq.items[c + 1]? = some sC1 := by
        rw [← getElem?_of_prefix hpre (by omega), List.getElem?_eq_getElem (by omega)]
      have hg2 : ys.toAltSeq.items[c + 2]? = some s2 := by
        rw [zigzagSnoc_items, List.getElem?_append_right (by omega)]; simp [hlen]
      have hk_n : (Center.seedBounds leave sC1 s2).1 ≤ (Center.seedBounds leave sC1 s2).2 := by
        have hc1_le_z : sC1.range.hi ≤ zMax.core.hi :=
          le_of_lt (lt_of_lt_of_le (hhi_c1 ▸ hdn) zMax.core.ordered)
        have hlv_le_hi : leave.range.lo ≤ sC1.range.hi := hhi_c1 ▸ leave.range.ordered
        exact seedBounds_le_of hlv_le_hi (le_trans hlv_le_hi hc1_le_z)
          (hhi_c1.symm ▸ sC1.range.ordered) hle_core (hhi_c1.symm ▸ sC1.range.ordered) sC1.range.ordered
      let nxt : Center P := ⟨c, leave, sC1, s2, [], hk_n, by simp⟩
      have hwin : Center.window? ys.toAltSeq.items c (c + 3) = some nxt :=
        window?_three_of_extract (by omega) (extract_of_three hgc hg1 hg2) hk_n
      have hexp : expandsWith zMax nxt = true := by
        have hcore_lt : nxt.core.hi < zMax.core.lo := lt_of_le_of_lt (core_hi_le_a nxt) hdn
        have hs2_mem : s2 ∈ nxt.zSegs := by
          simp [nxt, Center.zSegs, Center.cover, hdir_lv, s2, mkZigSeg_dir]
        have hhi_ge : zMax.core.hi ≤ nxt.zZone.hull.hi :=
          (zZone_hull_le_hi_of_mem_zSegs nxt hs2_mem).2
        have hz_lo : zMax.zZone.hull.lo ≤ zMax.core.hi :=
          le_trans (zZone_core_eq zMax ▸ zMax.zZone.inside.1) zMax.core.ordered
        exact expandsWith_of_down hcore_lt (le_trans hz_lo hhi_ge)
      exact ⟨ys, nxt, hpre, hylen, hwin, rfl, hexp⟩
  obtain ⟨ys, nxt, hpre, hylen, hwin, hcov3, hexp⟩ := hbuild
  have htake : ys.toAltSeq.items.take (c + 3) = ys.toAltSeq.items := List.take_of_length_le (by omega)
  have hnt : firstSeedFrom (ys.toAltSeq.items.take (c + 3)) c = some c := by
    rw [htake]; exact firstSeedFrom_here (by omega) (by rw [hwin]; rfl)
  have hno10 : ∀ s, i ≤ s → s + 10 ≤ c + 3 →
      Center.window? ys.toAltSeq.items s (s + 10) = none := by
    intro s hs1 hs2
    have hseedy := firstSeedFrom_prefix hpre hseed
    by_cases hlt_s : s < seed
    · have hbef := (firstSeedFrom_props hseedy).2.2.2 s hs1 hlt_s
      cases h : Center.window? ys.toAltSeq.items s (s + 10) with
      | none => rfl
      | some z10 =>
        exfalso
        have h10y : 10 ≤ extRun ys.toAltSeq.items s :=
          (extRun_ge_iff_window?_isSome (xs := ys.toAltSeq.items) (s := s) (k := 10) (by omega)).mpr (by rw [h]; rfl)
        have h3y := (extRun_ge_iff_window?_isSome (xs := ys.toAltSeq.items) (s := s) (k := 3) le_rfl).mp (by omega)
        rw [h3y] at hbef; cases hbef
    · by_cases heq_s : s = seed
      · rw [heq_s]
        exact window?_none_of_not_extendsWith (by rw [window?_prefix hpre (j := c) (by omega), hzw])
          (by rw [← getElem?_of_prefix hpre (i := c) (by omega), hlv]) hnot (t := seed + 10) (by omega)
      · rcases hdom with ⟨_, hle7⟩ | ⟨hc8, hlead⟩
        · omega
        · have hs_eq : s = seed + 1 := by omega
          rw [hs_eq]
          refine window?_none_of_getElem?_not_overlaps (t := c) (j := seed + 1 + 10) ?_
            (by rw [← getElem?_of_prefix hpre (by omega), hlv]) (by omega) (by omega)
          intro z1 hz1 hov
          obtain ⟨z0, hz0⟩ := Option.isSome_iff_exists.mp (firstSeedFrom_props hseedy).2.2.1
          have hsub := lead1_core_next_subset_core_seed ys hseedy hlead hz0 hz1
          have hzy : Center.window? ys.toAltSeq.items seed c = some zMax := by
            rw [window?_prefix hpre (by omega), hzw]
          rw [window?_same_start_core_eq hz0 hzy] at hsub
          apply hnot
          exact le_min
            (max_le zMax.core.ordered (le_trans (le_max_right _ _) (le_trans hov (le_trans (min_le_left _ _) hsub.2))))
            (max_le (le_trans hsub.1 (le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _)))) leave.range.ordered)
  have hneq := not_winners_of_post_window hpre hseed hw hord (by omega) hlt9 hzw hlv hnot
    (by omega) (by omega) hnt (by rw [htake]; exact hwin) (by omega) hexp hno10
  exact hneq (hfin ys hpre)

/-- **猜想 6（延迟 3 必未定，无需无界序）**：
对任意 `LinearOrder P`，当 `c = seed + 4 ∨ c = seed + 6 ∨ (c = seed + 8 ∧ i + 1 ≤ seed)`
在前缀长度 `xs.length = c + 3` 时均未定：必存在至多 3 段的 `Zigzag` 延长触发途径二改写。 -/
theorem ord_unfinalized_at_delay_three {k i seed c : Nat} {xs : Zigzag P} {past : List Nat}
    (hseed : firstSeedFrom xs.toAltSeq.items i = some seed)
    (hw : winners (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i = [c])
    (hord : carryScore CarryNineParams.default xs.toAltSeq.items past i c = some 0)
    (hdom : c = seed + 4 ∨ c = seed + 6 ∨ (c = seed + 8 ∧ i + 1 ≤ seed))
    (hlen : xs.toAltSeq.items.length = c + 3) :
    ¬ FinalizedAt k xs past i c := by
  intro hfin
  have hge4 : seed + 4 ≤ c := by omega
  have hlt9 : c < seed + 9 := by omega
  obtain ⟨zMax, leave, hzw, hlv, hnot, hdir_case⟩ := ordinary_block_unpack hseed hord hge4 hlt9
  have hne : xs.toAltSeq.items ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  set sC1 := xs.toAltSeq.items[c + 1]'(by omega)
  set sC2 := xs.toAltSeq.items[c + 2]'(by omega)
  have hlast_eq : xs.toAltSeq.items.getLast hne = sC2 := by
    rw [List.getLast_eq_getElem]; simp [sC2, hlen]
  have hlv_eq : xs.toAltSeq.items[c]'(by omega) = leave := by
    have h := hlv; rw [List.getElem?_eq_getElem (by omega)] at h; exact Option.some.inj h
  have hja_c : JoinedAltPair leave sC1 := by
    rw [← hlv_eq]; exact zigzag_joinedAltPair xs (i := c) (by omega)
  have hja_c1 : JoinedAltPair sC1 sC2 := zigzag_joinedAltPair xs (i := c + 1) (by omega)
  have hno10_outside : ∀ {ys : Zigzag P} {j1 : Nat}
      (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items) (hj1 : j1 ≤ c + 6),
      (zMax.zZone.hull.hi < leave.range.lo ∨ leave.range.hi < zMax.zZone.hull.lo) →
      ∀ s, i ≤ s → s + 10 ≤ j1 → Center.window? ys.toAltSeq.items s (s + 10) = none := by
    intro ys j1 hpre hj1 hout s hs1 hs2
    have hseedy := firstSeedFrom_prefix hpre hseed
    by_cases hlt_s : s < seed
    · have hbef := (firstSeedFrom_props hseedy).2.2.2 s hs1 hlt_s
      cases h : Center.window? ys.toAltSeq.items s (s + 10) with
      | none => rfl
      | some z10 =>
        exfalso
        have h10y : 10 ≤ extRun ys.toAltSeq.items s :=
          (extRun_ge_iff_window?_isSome (xs := ys.toAltSeq.items) (s := s) (k := 10) (by omega)).mpr (by rw [h]; rfl)
        have h3y := (extRun_ge_iff_window?_isSome (xs := ys.toAltSeq.items) (s := s) (k := 3) le_rfl).mp (by omega)
        rw [h3y] at hbef; cases hbef
    · by_cases heq_s : s = seed
      · rw [heq_s]
        exact window?_none_of_not_extendsWith (by rw [window?_prefix hpre (j := c) (by omega), hzw])
          (by rw [← getElem?_of_prefix hpre (i := c) (by omega), hlv]) hnot (t := seed + 10) (by omega)
      · refine window?_none_of_getElem?_not_overlaps (t := c) (j := s + 10) ?_
          (by rw [← getElem?_of_prefix hpre (by omega), hlv]) (by omega) (by omega)
        intro zs hzs hov
        have hzy : Center.window? ys.toAltSeq.items seed c = some zMax := by
          rw [window?_prefix hpre (by omega), hzw]
        have hsub := inner_window_core_subset_zZone_hull ys hzy hzs (by omega) (by omega)
        rcases hout with hgt | hlt'
        · have hle : leave.range.lo ≤ zs.core.hi :=
            le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
          exact not_lt_of_ge (le_trans hle hsub.2) hgt
        · have hle : zs.core.lo ≤ leave.range.hi :=
            le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _))
          exact not_lt_of_ge (le_trans hsub.1 hle) hlt'
  have hno10_c4 : ∀ {ys : Zigzag P} (hpre : xs.toAltSeq.items <+: ys.toAltSeq.items),
      ∀ s, i ≤ s → s + 10 ≤ c + 4 → Center.window? ys.toAltSeq.items s (s + 10) = none := by
    intro ys hpre s hs1 hs2
    have hseedy := firstSeedFrom_prefix hpre hseed
    by_cases hlt_s : s < seed
    · have hbef := (firstSeedFrom_props hseedy).2.2.2 s hs1 hlt_s
      cases h : Center.window? ys.toAltSeq.items s (s + 10) with
      | none => rfl
      | some z10 =>
        exfalso
        have h10y : 10 ≤ extRun ys.toAltSeq.items s :=
          (extRun_ge_iff_window?_isSome (xs := ys.toAltSeq.items) (s := s) (k := 10) (by omega)).mpr (by rw [h]; rfl)
        have h3y := (extRun_ge_iff_window?_isSome (xs := ys.toAltSeq.items) (s := s) (k := 3) le_rfl).mp (by omega)
        rw [h3y] at hbef; cases hbef
    · by_cases heq_s : s = seed
      · rw [heq_s]
        exact window?_none_of_not_extendsWith (by rw [window?_prefix hpre (j := c) (by omega), hzw])
          (by rw [← getElem?_of_prefix hpre (i := c) (by omega), hlv]) hnot (t := seed + 10) (by omega)
      · rcases hdom with hc4 | hc6 | ⟨hc8, hlead⟩
        · omega
        · omega
        · have hzy : Center.window? ys.toAltSeq.items seed c = some zMax := by
            rw [window?_prefix hpre (by omega), hzw]
          have hlvy : ys.toAltSeq.items[c]? = some leave := by
            rw [← getElem?_of_prefix hpre (by omega), hlv]
          rcases (by omega : s = seed + 1 ∨ s = seed + 2) with rfl | rfl
          · refine window?_none_of_getElem?_not_overlaps ?_ hlvy (by omega) (by omega)
            intro z1 hz1 hov
            obtain ⟨z0, hz0⟩ := Option.isSome_iff_exists.mp (firstSeedFrom_props hseedy).2.2.1
            have hsub := lead1_core_next_subset_core_seed ys hseedy hlead hz0 hz1
            rw [window?_same_start_core_eq hz0 hzy] at hsub
            apply hnot
            exact le_min
              (max_le zMax.core.ordered (le_trans (le_max_right _ _) (le_trans hov (le_trans (min_le_left _ _) hsub.2))))
              (max_le (le_trans hsub.1 (le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _)))) leave.range.ordered)
          · refine window?_none_of_getElem?_not_overlaps ?_ hlvy (by omega) (by omega)
            intro z2 hz2 hov
            exact lead1_even_leave_not_overlaps_two ys hseedy hlead hzy hc8 hlvy hnot hz2 hov
  cases hn1 : Center.window? xs.toAltSeq.items c (c + 3) with
  | some n1 =>
    have hno_exp : expandsWith zMax n1 = false := by
      rw [Bool.eq_false_iff]
      intro hexp
      have hnt : firstSeedFrom (xs.toAltSeq.items.take (c + 3)) c = some c := by
        rw [List.take_of_length_le (by omega)]
        exact firstSeedFrom_here (by omega) (by rw [hn1]; rfl)
      have hcov_n1 : n1.cover.length = 3 := by
        have h1 := congrArg List.length (window?_info hn1).2.2.2.2
        simp [List.extract, hlen] at h1; omega
      have hneq := not_winners_of_post_window (List.prefix_refl _) hseed hw hord (by omega) hlt9
        hzw hlv hnot (by omega) (by omega) hnt (by rw [List.take_of_length_le (by omega)]; exact hn1)
        (by omega) hexp (fun s hs1 hs2 => hno10_c4 (List.prefix_refl _) s hs1 (by omega))
      exact hneq hw
    obtain ⟨_, ha_n1', hb_n1', hc_n1'⟩ := window?_abc hn1
    have ha_n1 : n1.a = leave := ha_n1'.trans hlv_eq
    have hb_n1 : n1.b = sC1 := hb_n1'
    have hc_n1 : n1.c = sC2 := hc_n1'
    rcases hdir_case with ⟨hup, hdir_lv⟩ | ⟨hdn, hdir_lv⟩
    · have hout : zMax.zZone.hull.hi < leave.range.lo := by
        by_contra hle
        have hle' : leave.range.lo ≤ zMax.zZone.hull.hi := not_lt.mp hle
        have hcore_lt : zMax.core.hi < n1.core.lo := lt_of_lt_of_le hup (ha_n1 ▸ core_lo_ge_a n1)
        have hmem_a : leave ∈ n1.zSegs := by simp [Center.zSegs, Center.cover, ha_n1]
        have hlo_le : n1.zZone.hull.lo ≤ leave.range.lo := (zZone_hull_le_hi_of_mem_zSegs n1 hmem_a).1
        have htrue := expandsWith_of_up hcore_lt (le_trans hlo_le hle')
        rw [htrue] at hno_exp; cases hno_exp
      have hd_c1 : sC1.dir = .up := by
        cases h : sC1.dir with | up => rfl | down => exact False.elim (hja_c.1 (hdir_lv.trans h.symm))
      have hd_c2 : sC2.dir = .down := by
        cases h : sC2.dir with | down => rfl | up => exact False.elim (hja_c1.1 (hd_c1.trans h.symm))
      have hs2_le_core : sC2.range.lo ≤ n1.core.lo := hc_n1 ▸ core_lo_ge_c n1
      have hs4_ord : zMax.core.lo ≤ n1.core.lo :=
        le_of_lt (lt_of_le_of_lt zMax.core.ordered (lt_of_lt_of_le hup (ha_n1 ▸ core_lo_ge_a n1)))
      let s3 := mkZigSeg .up sC2.range.lo n1.core.lo hs2_le_core
      let s4 := mkZigSeg .down zMax.core.lo n1.core.lo hs4_ord
      have hd3 : (xs.toAltSeq.items.getLast hne).dir ≠ s3.dir := by
        rw [hlast_eq, hd_c2]; simp only [s3, mkZigSeg_dir]; decide
      have hj3 : (xs.toAltSeq.items.getLast hne).zigEnd = s3.zigStart := by
        rw [hlast_eq]; simp [Seg.zigEnd, hd_c2, s3, mkZigSeg_zigStart_up]
      let y1 := zigzagSnoc xs s3 hne hd3 hj3
      have hne1 : y1.toAltSeq.items ≠ [] := by simp [y1, zigzagSnoc_items]
      have hd4 : (y1.toAltSeq.items.getLast hne1).dir ≠ s4.dir := by
        rw [zigzagSnoc_getLast]; simp only [s3, s4, mkZigSeg_dir]; decide
      have hj4 : (y1.toAltSeq.items.getLast hne1).zigEnd = s4.zigStart := by rw [zigzagSnoc_getLast]; rfl
      let ys := zigzagSnoc y1 s4 hne1 hd4 hj4
      have hys_items : ys.toAltSeq.items = xs.toAltSeq.items ++ [s3, s4] := by
        simp [ys, y1, zigzagSnoc_items, List.append_assoc]
      have hpre : xs.toAltSeq.items <+: ys.toAltSeq.items := by rw [hys_items]; exact List.prefix_append _ _
      have hylen : ys.toAltSeq.items.length = c + 5 := by simp [hys_items, hlen]
      have htake : ys.toAltSeq.items.take (c + 5) = ys.toAltSeq.items := List.take_of_length_le (by omega)
      have hgc : ys.toAltSeq.items[c]? = some leave := by rw [← getElem?_of_prefix hpre (by omega), hlv]
      have hg1 : ys.toAltSeq.items[c + 1]? = some sC1 := by
        rw [← getElem?_of_prefix hpre (by omega), List.getElem?_eq_getElem (by omega)]
      have hg2 : ys.toAltSeq.items[c + 2]? = some sC2 := by
        rw [← getElem?_of_prefix hpre (by omega), List.getElem?_eq_getElem (by omega)]
      have hg3 : ys.toAltSeq.items[c + 3]? = some s3 := by
        rw [hys_items, List.getElem?_append_right (by omega)]; simp [hlen]
      have hg4 : ys.toAltSeq.items[c + 4]? = some s4 := by
        rw [hys_items, List.getElem?_append_right (by omega)]
        have hidx : c + 4 - xs.toAltSeq.items.length = 1 := by omega
        simp [hidx]
      have hk_n : (Center.seedBounds leave sC1 sC2).1 ≤ (Center.seedBounds leave sC1 sC2).2 := by
        rw [← ha_n1, ← hb_n1, ← hc_n1]; exact n1.seed
      have hde : ∀ u ∈ [s3, s4],
          overlaps ⟨(Center.seedBounds leave sC1 sC2).1, (Center.seedBounds leave sC1 sC2).2, hk_n⟩ u.range := by
        intro u hu
        have hcore_eq : (⟨(Center.seedBounds leave sC1 sC2).1,
            (Center.seedBounds leave sC1 sC2).2, hk_n⟩ : Bar P) = n1.core := by
          simp [Center.core, ha_n1, hb_n1, hc_n1]
        rw [hcore_eq]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · simp only [overlaps, s3, mkZigSeg_range]
          exact le_min (max_le n1.core.ordered (le_trans hs2_le_core n1.core.ordered))
            (max_le (le_refl _) hs2_le_core)
        · simp only [overlaps, s4, mkZigSeg_range]
          exact le_min (max_le n1.core.ordered (le_trans hs4_ord n1.core.ordered))
            (max_le (le_refl _) hs4_ord)
      let nxt : Center P := ⟨c, leave, sC1, sC2, [s3, s4], hk_n, hde⟩
      have hwnt : Center.window? (ys.toAltSeq.items.take (c + 5)) c (c + 5) = some nxt := by
        rw [htake]
        exact window?_five_of_extract (by omega)
          (extract_of_five hgc hg1 hg2 hg3 hg4) hk_n hde
      have hnt : firstSeedFrom (ys.toAltSeq.items.take (c + 5)) c = some c := by
        rw [htake]
        exact firstSeedFrom_here (by omega) (by rw [window?_prefix hpre (by omega), hn1]; rfl)
      have hexp : expandsWith zMax nxt = true := by
        have hcore_lt : zMax.core.hi < nxt.core.lo := lt_of_lt_of_le hup (core_lo_ge_a nxt)
        have hs4_mem : s4 ∈ nxt.zSegs := by
          simp [nxt, Center.zSegs, Center.cover, hdir_lv, s4, mkZigSeg_dir]
        have hlo_le : nxt.zZone.hull.lo ≤ zMax.core.lo :=
          (zZone_hull_le_hi_of_mem_zSegs nxt hs4_mem).1
        have hz_hi : zMax.core.lo ≤ zMax.zZone.hull.hi :=
          le_trans zMax.core.ordered (zZone_core_eq zMax ▸ zMax.zZone.inside.2)
        exact expandsWith_of_up hcore_lt (le_trans hlo_le hz_hi)
      have hneq := not_winners_of_post_window hpre hseed hw hord (by omega) hlt9 hzw hlv hnot
        (by omega) (by omega) hnt hwnt (by simp [nxt, Center.cover]) hexp
        (hno10_outside hpre (by omega) (Or.inl hout))
      exact hneq (hfin ys hpre)
    · have hout : leave.range.hi < zMax.zZone.hull.lo := by
        by_contra hle
        have hle' : zMax.zZone.hull.lo ≤ leave.range.hi := not_lt.mp hle
        have hcore_lt : n1.core.hi < zMax.core.lo := lt_of_le_of_lt (ha_n1 ▸ core_hi_le_a n1) hdn
        have hmem_a : leave ∈ n1.zSegs := by simp [Center.zSegs, Center.cover, ha_n1]
        have hhi_ge : leave.range.hi ≤ n1.zZone.hull.hi := (zZone_hull_le_hi_of_mem_zSegs n1 hmem_a).2
        have htrue := expandsWith_of_down hcore_lt (le_trans hle' hhi_ge)
        rw [htrue] at hno_exp; cases hno_exp
      have hd_c1 : sC1.dir = .down := by
        cases h : sC1.dir with | down => rfl | up => exact False.elim (hja_c.1 (hdir_lv.trans h.symm))
      have hd_c2 : sC2.dir = .up := by
        cases h : sC2.dir with | up => rfl | down => exact False.elim (hja_c1.1 (hd_c1.trans h.symm))
      have hcore_le_s2 : n1.core.hi ≤ sC2.range.hi := hc_n1 ▸ core_hi_le_c n1
      have hs4_ord : n1.core.hi ≤ zMax.core.hi :=
        le_of_lt (lt_of_le_of_lt (ha_n1 ▸ core_hi_le_a n1) (lt_of_lt_of_le hdn zMax.core.ordered))
      let s3 := mkZigSeg .down n1.core.hi sC2.range.hi hcore_le_s2
      let s4 := mkZigSeg .up n1.core.hi zMax.core.hi hs4_ord
      have hd3 : (xs.toAltSeq.items.getLast hne).dir ≠ s3.dir := by
        rw [hlast_eq, hd_c2]; simp only [s3, mkZigSeg_dir]; decide
      have hj3 : (xs.toAltSeq.items.getLast hne).zigEnd = s3.zigStart := by
        rw [hlast_eq]; simp [Seg.zigEnd, hd_c2, s3, mkZigSeg_zigStart_down]
      let y1 := zigzagSnoc xs s3 hne hd3 hj3
      have hne1 : y1.toAltSeq.items ≠ [] := by simp [y1, zigzagSnoc_items]
      have hd4 : (y1.toAltSeq.items.getLast hne1).dir ≠ s4.dir := by
        rw [zigzagSnoc_getLast]; simp only [s3, s4, mkZigSeg_dir]; decide
      have hj4 : (y1.toAltSeq.items.getLast hne1).zigEnd = s4.zigStart := by rw [zigzagSnoc_getLast]; rfl
      let ys := zigzagSnoc y1 s4 hne1 hd4 hj4
      have hys_items : ys.toAltSeq.items = xs.toAltSeq.items ++ [s3, s4] := by
        simp [ys, y1, zigzagSnoc_items, List.append_assoc]
      have hpre : xs.toAltSeq.items <+: ys.toAltSeq.items := by rw [hys_items]; exact List.prefix_append _ _
      have hylen : ys.toAltSeq.items.length = c + 5 := by simp [hys_items, hlen]
      have htake : ys.toAltSeq.items.take (c + 5) = ys.toAltSeq.items := List.take_of_length_le (by omega)
      have hgc : ys.toAltSeq.items[c]? = some leave := by rw [← getElem?_of_prefix hpre (by omega), hlv]
      have hg1 : ys.toAltSeq.items[c + 1]? = some sC1 := by
        rw [← getElem?_of_prefix hpre (by omega), List.getElem?_eq_getElem (by omega)]
      have hg2 : ys.toAltSeq.items[c + 2]? = some sC2 := by
        rw [← getElem?_of_prefix hpre (by omega), List.getElem?_eq_getElem (by omega)]
      have hg3 : ys.toAltSeq.items[c + 3]? = some s3 := by
        rw [hys_items, List.getElem?_append_right (by omega)]; simp [hlen]
      have hg4 : ys.toAltSeq.items[c + 4]? = some s4 := by
        rw [hys_items, List.getElem?_append_right (by omega)]
        have hidx : c + 4 - xs.toAltSeq.items.length = 1 := by omega
        simp [hidx]
      have hk_n : (Center.seedBounds leave sC1 sC2).1 ≤ (Center.seedBounds leave sC1 sC2).2 := by
        rw [← ha_n1, ← hb_n1, ← hc_n1]; exact n1.seed
      have hde : ∀ u ∈ [s3, s4],
          overlaps ⟨(Center.seedBounds leave sC1 sC2).1, (Center.seedBounds leave sC1 sC2).2, hk_n⟩ u.range := by
        intro u hu
        have hcore_eq : (⟨(Center.seedBounds leave sC1 sC2).1,
            (Center.seedBounds leave sC1 sC2).2, hk_n⟩ : Bar P) = n1.core := by
          simp [Center.core, ha_n1, hb_n1, hc_n1]
        rw [hcore_eq]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · simp only [overlaps, s3, mkZigSeg_range]
          exact le_min (max_le n1.core.ordered (le_refl _))
            (max_le (le_trans n1.core.ordered hcore_le_s2) hcore_le_s2)
        · simp only [overlaps, s4, mkZigSeg_range]
          exact le_min (max_le n1.core.ordered (le_refl _))
            (max_le (le_trans n1.core.ordered hs4_ord) hs4_ord)
      let nxt : Center P := ⟨c, leave, sC1, sC2, [s3, s4], hk_n, hde⟩
      have hwnt : Center.window? (ys.toAltSeq.items.take (c + 5)) c (c + 5) = some nxt := by
        rw [htake]
        exact window?_five_of_extract (by omega)
          (extract_of_five hgc hg1 hg2 hg3 hg4) hk_n hde
      have hnt : firstSeedFrom (ys.toAltSeq.items.take (c + 5)) c = some c := by
        rw [htake]
        exact firstSeedFrom_here (by omega) (by rw [window?_prefix hpre (by omega), hn1]; rfl)
      have hexp : expandsWith zMax nxt = true := by
        have hcore_lt : nxt.core.hi < zMax.core.lo := lt_of_le_of_lt (core_hi_le_a nxt) hdn
        have hs4_mem : s4 ∈ nxt.zSegs := by
          simp [nxt, Center.zSegs, Center.cover, hdir_lv, s4, mkZigSeg_dir]
        have hhi_ge : zMax.core.hi ≤ nxt.zZone.hull.hi :=
          (zZone_hull_le_hi_of_mem_zSegs nxt hs4_mem).2
        have hz_lo : zMax.zZone.hull.lo ≤ zMax.core.hi :=
          le_trans (zZone_core_eq zMax ▸ zMax.zZone.inside.1) zMax.core.ordered
        exact expandsWith_of_down hcore_lt (le_trans hz_lo hhi_ge)
      have hneq := not_winners_of_post_window hpre hseed hw hord (by omega) hlt9 hzw hlv hnot
        (by omega) (by omega) hnt hwnt (by simp [nxt, Center.cover]) hexp
        (hno10_outside hpre (by omega) (Or.inr hout))
      exact hneq (hfin ys hpre)
  | none =>
    have hbad : (Center.seedBounds leave sC1 sC2).2 < (Center.seedBounds leave sC1 sC2).1 := by
      have hext := extract_of_three hlv (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem (by omega))
      unfold Center.window? at hn1
      simp only [show ¬ (c + 3 > xs.toAltSeq.items.length) from by omega, ↓reduceIte, hext] at hn1
      by_contra hle
      have hle' := not_lt.mp hle
      rw [dite_eq_left_of_eq_true (eq_true hle')] at hn1
      simp only [List.not_mem_nil, false_implies, implies_true, ↓reduceDIte] at hn1
      cases hn1
    rcases hdir_case with ⟨hup, hdir_lv⟩ | ⟨hdn, hdir_lv⟩
    · have hd_c1 : sC1.dir = .up := by
        cases h : sC1.dir with | up => rfl | down => exact False.elim (hja_c.1 (hdir_lv.trans h.symm))
      have hd_c2 : sC2.dir = .down := by
        cases h : sC2.dir with | down => rfl | up => exact False.elim (hja_c1.1 (hd_c1.trans h.symm))
      have hlo_c1 : leave.range.lo = sC1.range.lo := by
        simpa [Seg.zigEnd, Seg.zigStart, hdir_lv, hd_c1] using hja_c.2
      have hhi_12 : sC1.range.hi = sC2.range.hi := by
        simpa [Seg.zigEnd, Seg.zigStart, hd_c1, hd_c2] using hja_c1.2
      have hhc_lt : leave.range.hi < sC2.range.lo := by
        by_contra hge
        have hge' := not_lt.mp hge
        have hle : (Center.seedBounds leave sC1 sC2).1 ≤ (Center.seedBounds leave sC1 sC2).2 := by
          have hlv_hi1 : leave.range.lo ≤ sC1.range.hi := hlo_c1.symm ▸ sC1.range.ordered
          have hlv_hi2 : leave.range.lo ≤ sC2.range.hi := hhi_12 ▸ hlv_hi1
          have hc1_hilv : sC1.range.lo ≤ leave.range.hi := hlo_c1 ▸ leave.range.ordered
          have hc1_hi2 : sC1.range.lo ≤ sC2.range.hi := hhi_12 ▸ sC1.range.ordered
          have hc2_hi1 : sC2.range.lo ≤ sC1.range.hi := hhi_12.symm ▸ sC2.range.ordered
          exact seedBounds_le_of hlv_hi1 hlv_hi2 hc1_hilv hc1_hi2 hge' hc2_hi1
        exact not_lt_of_ge hle hbad
      let s3 := mkZigSeg .up sC2.range.lo sC2.range.hi sC2.range.ordered
      have hd3 : (xs.toAltSeq.items.getLast hne).dir ≠ s3.dir := by
        rw [hlast_eq, hd_c2]; simp only [s3, mkZigSeg_dir]; decide
      have hj3 : (xs.toAltSeq.items.getLast hne).zigEnd = s3.zigStart := by
        rw [hlast_eq]; simp [Seg.zigEnd, hd_c2, s3, mkZigSeg_zigStart_up]
      let y1 := zigzagSnoc xs s3 hne hd3 hj3
      have hpre1 : xs.toAltSeq.items <+: y1.toAltSeq.items := zigzagSnoc_prefix xs s3 hne hd3 hj3
      have hylen1 : y1.toAltSeq.items.length = c + 4 := by simp [y1, zigzagSnoc_items, hlen]
      have hlo1 : sC1.range.lo ≤ sC2.range.lo :=
        le_of_lt (lt_of_le_of_lt (hlo_c1 ▸ leave.range.ordered) hhc_lt)
      have hclo_123 : (Center.seedBounds sC1 sC2 s3).1 = sC2.range.lo := by
        simp only [Center.seedBounds, s3, mkZigSeg_range]; rw [max_eq_right hlo1, max_self]
      have hchi_123 : (Center.seedBounds sC1 sC2 s3).2 = sC2.range.hi := by
        simp only [Center.seedBounds, hhi_12, s3, mkZigSeg_range]; rw [min_self, min_self]
      have hk_123 : (Center.seedBounds sC1 sC2 s3).1 ≤ (Center.seedBounds sC1 sC2 s3).2 := by
        rw [hclo_123, hchi_123]; exact sC2.range.ordered
      by_cases hov_hull : leave.range.lo ≤ zMax.zZone.hull.hi
      · have htake1 : y1.toAltSeq.items.take (c + 4) = y1.toAltSeq.items := List.take_of_length_le (by omega)
        have hg1 : y1.toAltSeq.items[c + 1]? = some sC1 := by
          rw [← getElem?_of_prefix hpre1 (by omega), List.getElem?_eq_getElem (by omega)]
        have hg2 : y1.toAltSeq.items[c + 2]? = some sC2 := by
          rw [← getElem?_of_prefix hpre1 (by omega), List.getElem?_eq_getElem (by omega)]
        have hg3 : y1.toAltSeq.items[c + 3]? = some s3 := by
          rw [zigzagSnoc_items, List.getElem?_append_right (by omega)]; simp [hlen]
        let nxt : Center P := ⟨c + 1, sC1, sC2, s3, [], hk_123, by simp⟩
        have hwnt : Center.window? (y1.toAltSeq.items.take (c + 4)) (c + 1) (c + 4) = some nxt := by
          rw [htake1]
          exact window?_three_of_extract (by omega)
            (extract_of_three hg1 (by simpa [Nat.add_assoc] using hg2)
              (by simpa [Nat.add_assoc] using hg3)) hk_123
        have hnt : firstSeedFrom (y1.toAltSeq.items.take (c + 4)) c = some (c + 1) := by
          rw [htake1]
          exact firstSeedFrom_next (by omega) (by rw [window?_prefix hpre1 (by omega), hn1])
            (by rw [← htake1, hwnt]; rfl)
        have hexp : expandsWith zMax nxt = true := by
          have hcore_lt : zMax.core.hi < nxt.core.lo :=
            lt_trans hup (lt_of_le_of_lt leave.range.ordered (lt_of_lt_of_le hhc_lt (core_lo_ge_b nxt)))
          have ha_mem : sC1 ∈ nxt.zSegs := by simp [nxt, Center.zSegs, Center.cover]
          have hlo_le : nxt.zZone.hull.lo ≤ sC1.range.lo := (zZone_hull_le_hi_of_mem_zSegs nxt ha_mem).1
          exact expandsWith_of_up hcore_lt (le_trans hlo_le (hlo_c1 ▸ hov_hull))
        have hneq := not_winners_of_post_window hpre1 hseed hw hord (by omega) hlt9 hzw hlv hnot
          (by omega) (by omega) hnt hwnt (by simp [nxt, Center.cover]) hexp (hno10_c4 hpre1)
        exact hneq (hfin y1 hpre1)
      · have hout : zMax.zZone.hull.hi < leave.range.lo := lt_of_not_ge hov_hull
        have hcore_le : zMax.core.lo ≤ sC2.range.hi :=
          le_of_lt (lt_of_le_of_lt zMax.core.ordered
            (lt_trans hup (lt_of_le_of_lt leave.range.ordered (lt_of_lt_of_le hhc_lt sC2.range.ordered))))
        let s4 := mkZigSeg .down zMax.core.lo sC2.range.hi hcore_le
        let s5 := mkZigSeg .up zMax.core.lo sC2.range.hi hcore_le
        have hne1 : y1.toAltSeq.items ≠ [] := by simp [y1, zigzagSnoc_items]
        have hd4 : (y1.toAltSeq.items.getLast hne1).dir ≠ s4.dir := by
          rw [zigzagSnoc_getLast]; simp only [s3, s4, mkZigSeg_dir]; decide
        have hj4 : (y1.toAltSeq.items.getLast hne1).zigEnd = s4.zigStart := by rw [zigzagSnoc_getLast]; rfl
        let y2 := zigzagSnoc y1 s4 hne1 hd4 hj4
        have hne2 : y2.toAltSeq.items ≠ [] := by simp [y2, zigzagSnoc_items]
        have hd5 : (y2.toAltSeq.items.getLast hne2).dir ≠ s5.dir := by
          rw [zigzagSnoc_getLast]; simp only [s4, s5, mkZigSeg_dir]; decide
        have hj5 : (y2.toAltSeq.items.getLast hne2).zigEnd = s5.zigStart := by rw [zigzagSnoc_getLast]; rfl
        let ys := zigzagSnoc y2 s5 hne2 hd5 hj5
        have hys_items : ys.toAltSeq.items = xs.toAltSeq.items ++ [s3, s4, s5] := by
          simp [ys, y2, y1, zigzagSnoc_items, List.append_assoc]
        have hpre : xs.toAltSeq.items <+: ys.toAltSeq.items := by rw [hys_items]; exact List.prefix_append _ _
        have hylen : ys.toAltSeq.items.length = c + 6 := by simp [hys_items, hlen]
        have htake : ys.toAltSeq.items.take (c + 6) = ys.toAltSeq.items := List.take_of_length_le (by omega)
        have hg1 : ys.toAltSeq.items[c + 1]? = some sC1 := by
          rw [← getElem?_of_prefix hpre (by omega), List.getElem?_eq_getElem (by omega)]
        have hg2 : ys.toAltSeq.items[c + 2]? = some sC2 := by
          rw [← getElem?_of_prefix hpre (by omega), List.getElem?_eq_getElem (by omega)]
        have hg3 : ys.toAltSeq.items[c + 3]? = some s3 := by
          rw [hys_items, List.getElem?_append_right (by omega)]; simp [hlen]
        have hg4 : ys.toAltSeq.items[c + 4]? = some s4 := by
          rw [hys_items, List.getElem?_append_right (by omega)]
          have hidx : c + 4 - xs.toAltSeq.items.length = 1 := by omega
          simp [hidx]
        have hg5 : ys.toAltSeq.items[c + 5]? = some s5 := by
          rw [hys_items, List.getElem?_append_right (by omega)]
          have hidx : c + 5 - xs.toAltSeq.items.length = 2 := by omega
          simp [hidx]
        have hde : ∀ u ∈ [s4, s5],
            overlaps ⟨(Center.seedBounds sC1 sC2 s3).1, (Center.seedBounds sC1 sC2 s3).2, hk_123⟩ u.range := by
          intro u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;>
            simp [overlaps, hclo_123, hchi_123, s4, s5, mkZigSeg_range, sC2.range.ordered, hcore_le]
        let nxt : Center P := ⟨c + 1, sC1, sC2, s3, [s4, s5], hk_123, hde⟩
        have hwnt : Center.window? (ys.toAltSeq.items.take (c + 6)) (c + 1) (c + 6) = some nxt := by
          rw [htake]
          exact window?_five_of_extract (by omega)
            (extract_of_five hg1 (by simpa [Nat.add_assoc] using hg2)
              (by simpa [Nat.add_assoc] using hg3) (by simpa [Nat.add_assoc] using hg4)
              (by simpa [Nat.add_assoc] using hg5)) hk_123 hde
        have hwin3 : Center.window? ys.toAltSeq.items (c + 1) (c + 4) =
            some ⟨c + 1, sC1, sC2, s3, [], hk_123, by simp⟩ :=
          window?_three_of_extract (by omega)
            (extract_of_three hg1 (by simpa [Nat.add_assoc] using hg2)
              (by simpa [Nat.add_assoc] using hg3)) hk_123
        have hnt : firstSeedFrom (ys.toAltSeq.items.take (c + 6)) c = some (c + 1) := by
          rw [htake]
          exact firstSeedFrom_next (by omega) (by rw [window?_prefix hpre (by omega), hn1])
            (by rw [hwin3]; rfl)
        have hexp : expandsWith zMax nxt = true := by
          have hcore_lt : zMax.core.hi < nxt.core.lo :=
            lt_trans hup (lt_of_le_of_lt leave.range.ordered (lt_of_lt_of_le hhc_lt (core_lo_ge_b nxt)))
          have hs5_mem : s5 ∈ nxt.zSegs := by
            simp [nxt, Center.zSegs, Center.cover, hd_c1, s5, mkZigSeg_dir]
          have hlo_le : nxt.zZone.hull.lo ≤ zMax.core.lo := (zZone_hull_le_hi_of_mem_zSegs nxt hs5_mem).1
          have hz_hi : zMax.core.lo ≤ zMax.zZone.hull.hi :=
            le_trans zMax.core.ordered (zZone_core_eq zMax ▸ zMax.zZone.inside.2)
          exact expandsWith_of_up hcore_lt (le_trans hlo_le hz_hi)
        have hneq := not_winners_of_post_window hpre hseed hw hord (by omega) hlt9 hzw hlv hnot
          (by omega) (by omega) hnt hwnt (by simp [nxt, Center.cover]) hexp
          (hno10_outside hpre (by omega) (Or.inl hout))
        exact hneq (hfin ys hpre)
    · have hd_c1 : sC1.dir = .down := by
        cases h : sC1.dir with | down => rfl | up => exact False.elim (hja_c.1 (hdir_lv.trans h.symm))
      have hd_c2 : sC2.dir = .up := by
        cases h : sC2.dir with | up => rfl | down => exact False.elim (hja_c1.1 (hd_c1.trans h.symm))
      have hhi_c1 : leave.range.hi = sC1.range.hi := by
        simpa [Seg.zigEnd, Seg.zigStart, hdir_lv, hd_c1] using hja_c.2
      have hlo_12 : sC1.range.lo = sC2.range.lo := by
        simpa [Seg.zigEnd, Seg.zigStart, hd_c1, hd_c2] using hja_c1.2
      have hlc_gt : sC2.range.hi < leave.range.lo := by
        by_contra hge
        have hge' := not_lt.mp hge
        have hle : (Center.seedBounds leave sC1 sC2).1 ≤ (Center.seedBounds leave sC1 sC2).2 := by
          have hlv_hi1 : leave.range.lo ≤ sC1.range.hi := hhi_c1 ▸ leave.range.ordered
          have hc1_hilv : sC1.range.lo ≤ leave.range.hi := hhi_c1.symm ▸ sC1.range.ordered
          have hc1_hi2 : sC1.range.lo ≤ sC2.range.hi := hlo_12.symm ▸ sC2.range.ordered
          have hc2_hi1 : sC2.range.lo ≤ sC1.range.hi := hlo_12 ▸ sC1.range.ordered
          have hc2_hilv : sC2.range.lo ≤ leave.range.hi := hhi_c1.symm ▸ hc2_hi1
          exact seedBounds_le_of hlv_hi1 hge' hc1_hilv hc1_hi2 hc2_hilv hc2_hi1
        exact not_lt_of_ge hle hbad
      let s3 := mkZigSeg .down sC2.range.lo sC2.range.hi sC2.range.ordered
      have hd3 : (xs.toAltSeq.items.getLast hne).dir ≠ s3.dir := by
        rw [hlast_eq, hd_c2]; simp only [s3, mkZigSeg_dir]; decide
      have hj3 : (xs.toAltSeq.items.getLast hne).zigEnd = s3.zigStart := by
        rw [hlast_eq]; simp [Seg.zigEnd, hd_c2, s3, mkZigSeg_zigStart_down]
      let y1 := zigzagSnoc xs s3 hne hd3 hj3
      have hpre1 : xs.toAltSeq.items <+: y1.toAltSeq.items := zigzagSnoc_prefix xs s3 hne hd3 hj3
      have hylen1 : y1.toAltSeq.items.length = c + 4 := by simp [y1, zigzagSnoc_items, hlen]
      have hhi1 : sC2.range.hi ≤ sC1.range.hi :=
        le_of_lt (lt_of_lt_of_le hlc_gt (hhi_c1 ▸ leave.range.ordered))
      have hclo_123 : (Center.seedBounds sC1 sC2 s3).1 = sC2.range.lo := by
        simp only [Center.seedBounds, hlo_12, s3, mkZigSeg_range]; rw [max_self, max_self]
      have hchi_123 : (Center.seedBounds sC1 sC2 s3).2 = sC2.range.hi := by
        simp only [Center.seedBounds, s3, mkZigSeg_range]; rw [min_eq_right hhi1, min_self]
      have hk_123 : (Center.seedBounds sC1 sC2 s3).1 ≤ (Center.seedBounds sC1 sC2 s3).2 := by
        rw [hclo_123, hchi_123]; exact sC2.range.ordered
      by_cases hov_hull : zMax.zZone.hull.lo ≤ leave.range.hi
      · have htake1 : y1.toAltSeq.items.take (c + 4) = y1.toAltSeq.items := List.take_of_length_le (by omega)
        have hg1 : y1.toAltSeq.items[c + 1]? = some sC1 := by
          rw [← getElem?_of_prefix hpre1 (by omega), List.getElem?_eq_getElem (by omega)]
        have hg2 : y1.toAltSeq.items[c + 2]? = some sC2 := by
          rw [← getElem?_of_prefix hpre1 (by omega), List.getElem?_eq_getElem (by omega)]
        have hg3 : y1.toAltSeq.items[c + 3]? = some s3 := by
          rw [zigzagSnoc_items, List.getElem?_append_right (by omega)]; simp [hlen]
        let nxt : Center P := ⟨c + 1, sC1, sC2, s3, [], hk_123, by simp⟩
        have hwnt : Center.window? (y1.toAltSeq.items.take (c + 4)) (c + 1) (c + 4) = some nxt := by
          rw [htake1]
          exact window?_three_of_extract (by omega)
            (extract_of_three hg1 (by simpa [Nat.add_assoc] using hg2)
              (by simpa [Nat.add_assoc] using hg3)) hk_123
        have hnt : firstSeedFrom (y1.toAltSeq.items.take (c + 4)) c = some (c + 1) := by
          rw [htake1]
          exact firstSeedFrom_next (by omega) (by rw [window?_prefix hpre1 (by omega), hn1])
            (by rw [← htake1, hwnt]; rfl)
        have hexp : expandsWith zMax nxt = true := by
          have hcore_lt : nxt.core.hi < zMax.core.lo :=
            lt_of_le_of_lt (core_hi_le_b nxt) (lt_trans hlc_gt (lt_of_le_of_lt leave.range.ordered hdn))
          have ha_mem : sC1 ∈ nxt.zSegs := by simp [nxt, Center.zSegs, Center.cover]
          have hhi_ge : sC1.range.hi ≤ nxt.zZone.hull.hi := (zZone_hull_le_hi_of_mem_zSegs nxt ha_mem).2
          exact expandsWith_of_down hcore_lt (le_trans (hhi_c1 ▸ hov_hull) hhi_ge)
        have hneq := not_winners_of_post_window hpre1 hseed hw hord (by omega) hlt9 hzw hlv hnot
          (by omega) (by omega) hnt hwnt (by simp [nxt, Center.cover]) hexp (hno10_c4 hpre1)
        exact hneq (hfin y1 hpre1)
      · have hout : leave.range.hi < zMax.zZone.hull.lo := lt_of_not_ge hov_hull
        have hle_core : sC2.range.lo ≤ zMax.core.hi :=
          le_of_lt (lt_of_le_of_lt sC2.range.ordered
            (lt_trans hlc_gt (lt_of_le_of_lt leave.range.ordered (lt_of_lt_of_le hdn zMax.core.ordered))))
        let s4 := mkZigSeg .up sC2.range.lo zMax.core.hi hle_core
        let s5 := mkZigSeg .down sC2.range.lo zMax.core.hi hle_core
        have hne1 : y1.toAltSeq.items ≠ [] := by simp [y1, zigzagSnoc_items]
        have hd4 : (y1.toAltSeq.items.getLast hne1).dir ≠ s4.dir := by
          rw [zigzagSnoc_getLast]; simp only [s3, s4, mkZigSeg_dir]; decide
        have hj4 : (y1.toAltSeq.items.getLast hne1).zigEnd = s4.zigStart := by rw [zigzagSnoc_getLast]; rfl
        let y2 := zigzagSnoc y1 s4 hne1 hd4 hj4
        have hne2 : y2.toAltSeq.items ≠ [] := by simp [y2, zigzagSnoc_items]
        have hd5 : (y2.toAltSeq.items.getLast hne2).dir ≠ s5.dir := by
          rw [zigzagSnoc_getLast]; simp only [s4, s5, mkZigSeg_dir]; decide
        have hj5 : (y2.toAltSeq.items.getLast hne2).zigEnd = s5.zigStart := by rw [zigzagSnoc_getLast]; rfl
        let ys := zigzagSnoc y2 s5 hne2 hd5 hj5
        have hys_items : ys.toAltSeq.items = xs.toAltSeq.items ++ [s3, s4, s5] := by
          simp [ys, y2, y1, zigzagSnoc_items, List.append_assoc]
        have hpre : xs.toAltSeq.items <+: ys.toAltSeq.items := by rw [hys_items]; exact List.prefix_append _ _
        have hylen : ys.toAltSeq.items.length = c + 6 := by simp [hys_items, hlen]
        have htake : ys.toAltSeq.items.take (c + 6) = ys.toAltSeq.items := List.take_of_length_le (by omega)
        have hg1 : ys.toAltSeq.items[c + 1]? = some sC1 := by
          rw [← getElem?_of_prefix hpre (by omega), List.getElem?_eq_getElem (by omega)]
        have hg2 : ys.toAltSeq.items[c + 2]? = some sC2 := by
          rw [← getElem?_of_prefix hpre (by omega), List.getElem?_eq_getElem (by omega)]
        have hg3 : ys.toAltSeq.items[c + 3]? = some s3 := by
          rw [hys_items, List.getElem?_append_right (by omega)]; simp [hlen]
        have hg4 : ys.toAltSeq.items[c + 4]? = some s4 := by
          rw [hys_items, List.getElem?_append_right (by omega)]
          have hidx : c + 4 - xs.toAltSeq.items.length = 1 := by omega
          simp [hidx]
        have hg5 : ys.toAltSeq.items[c + 5]? = some s5 := by
          rw [hys_items, List.getElem?_append_right (by omega)]
          have hidx : c + 5 - xs.toAltSeq.items.length = 2 := by omega
          simp [hidx]
        have hde : ∀ u ∈ [s4, s5],
            overlaps ⟨(Center.seedBounds sC1 sC2 s3).1, (Center.seedBounds sC1 sC2 s3).2, hk_123⟩ u.range := by
          intro u hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl <;>
            simp [overlaps, hclo_123, hchi_123, s4, s5, mkZigSeg_range, sC2.range.ordered, hle_core]
        let nxt : Center P := ⟨c + 1, sC1, sC2, s3, [s4, s5], hk_123, hde⟩
        have hwnt : Center.window? (ys.toAltSeq.items.take (c + 6)) (c + 1) (c + 6) = some nxt := by
          rw [htake]
          exact window?_five_of_extract (by omega)
            (extract_of_five hg1 (by simpa [Nat.add_assoc] using hg2)
              (by simpa [Nat.add_assoc] using hg3) (by simpa [Nat.add_assoc] using hg4)
              (by simpa [Nat.add_assoc] using hg5)) hk_123 hde
        have hwin3 : Center.window? ys.toAltSeq.items (c + 1) (c + 4) =
            some ⟨c + 1, sC1, sC2, s3, [], hk_123, by simp⟩ :=
          window?_three_of_extract (by omega)
            (extract_of_three hg1 (by simpa [Nat.add_assoc] using hg2)
              (by simpa [Nat.add_assoc] using hg3)) hk_123
        have hnt : firstSeedFrom (ys.toAltSeq.items.take (c + 6)) c = some (c + 1) := by
          rw [htake]
          exact firstSeedFrom_next (by omega) (by rw [window?_prefix hpre (by omega), hn1])
            (by rw [hwin3]; rfl)
        have hexp : expandsWith zMax nxt = true := by
          have hcore_lt : nxt.core.hi < zMax.core.lo :=
            lt_of_le_of_lt (core_hi_le_b nxt) (lt_trans hlc_gt (lt_of_le_of_lt leave.range.ordered hdn))
          have hs5_mem : s5 ∈ nxt.zSegs := by
            simp [nxt, Center.zSegs, Center.cover, hd_c1, s5, mkZigSeg_dir]
          have hhi_ge : zMax.core.hi ≤ nxt.zZone.hull.hi := (zZone_hull_le_hi_of_mem_zSegs nxt hs5_mem).2
          have hz_lo : zMax.zZone.hull.lo ≤ zMax.core.hi :=
            le_trans (zZone_core_eq zMax ▸ zMax.zZone.inside.1) zMax.core.ordered
          exact expandsWith_of_down hcore_lt (le_trans hz_lo hhi_ge)
        have hneq := not_winners_of_post_window hpre hseed hw hord (by omega) hlt9 hzw hlv hnot
          (by omega) (by omega) hnt hwnt (by simp [nxt, Center.cover]) hexp
          (hno10_outside hpre (by omega) (Or.inr hout))
        exact hneq (hfin ys hpre)

end

end ChanLab.Tower
