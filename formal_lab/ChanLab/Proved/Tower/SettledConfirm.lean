module

public import ChanLab.Proved.Tower.WiderConfirm
import Chan.Proofs.CenterBasics
import Chan.Proofs.OrderIntervals

/-!
# 默认九段规则的后枢停延普通块稳定与更宽确认塔（#2634）

本模块围绕默认九段规则 `carryNineRule CarryNineParams.default`，
将 #2693 的 3 段脱核稳定推广到核延伸后才脱核的普通块（块尾 `j` 满足 `seed + 3 ≤ j < seed + 9`）：

1. **后枢停延且未扩张条件 `isSettledOrdinary`**：
   从起点 `i` 起首次成核于 `seed`，前枢最大窗口 `Center.window? xs seed j = some zMax` 在 `j` 处脱核
   （`xs[j]? = some leave` 且 `¬ zMax.extendsWith leave`），`zMax` 已在 `xs` 上发生第三类离开事件
   `k`（`zMax.departureIndex? .up xs <|> zMax.departureIndex? .down xs = some k`），
   离开后首个成核的后枢 `n = firstSeedFrom xs (k + 1)` 已在 `m = n + extRun xs n` 处脱核停延
   （`xs[m]? = some nextLeave` 且 `¬ nextMax.extendsWith nextLeave`），
   且前枢 `zMax` 与后枢长度 3 至 `min (m - n) 9` 的全部窗口之间都不存在扩张（`expandsWith = false`）。
   注：因离开事件 `k` 已在 `xs` 中确立，前缀保持与买卖互斥直接锁死离开位置，
   故本条件对**任意**段列成立，不需要额外的 `Zigzag` 或局部共端交替前提。

2. **可读成因拆解与一般稳定定理**：
   - 前枢脱核后，一切 `t > j` 的同核窗口均为 `none`，特别地九段封顶窗口 `seed + 9` 为 `none`；
   - 一切 `t ≤ j` 的候选在延长下保持原有 `carryClass` 与 `carryScore`；
   - 途径二 `earlyTimingPullback ys seed t` 对任意延长 `ys` 与任意 `t` 恒为 `false`：
     前枢更短窗口因紧后段仍在核内而无第三类离开，更长窗口不存在；最大窗口 `zMax` 的离开位置
     在任意截断前缀上若存在必为 `k`，首个后枢起点必为 `n`，后枢已停延使窗口不再超过 `m`，
     未扩张由前缀继承；
   - 因此对任意延长 `xs <+: ys`、任意层深 `k'`、任意既往切点表 `past'`，
     唯一占优块尾恒为 `[j]`，且 `isSettledOrdinary` 自身在前缀延长下保持为真。

3. **更宽的已确认塔 `settledConfirmed*`**：
   定义 `settledConfirmed := widerConfirmed || isSettledOrdinary`，并构造对应的行走、单行与整塔
   `settledConfirmedWalk`、`settledConfirmedRow`、`settledConfirmedCuts`。
   证明它们对任意段列前缀延长逐层稳定，且始终以 `widerConfirmedRow`、`widerConfirmedCuts`
   （从而也以原 `confirmedRow`、`confirmedCuts`）为前缀。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws
open Chan.Proofs.OrderIntervals

universe u

@[expose] public section

/-- 后枢已停延且未扩张的普通块条件（可判定、可求值，适用于任意段列）。
刻画从 `i` 起首成核于 `seed`、在 `j`（`seed + 3 ≤ j < seed + 9`）处首次脱核的普通块：
前枢最大窗口已确立第三类离开事件 `k`，离开后首个成核的后枢 `n` 已在其最大延伸边界 `m`
处出现脱核段 `xs[m]?` 从而停延，且前枢与后枢所有不超过 9 段的窗口均无扩张。 -/
def isSettledOrdinary {P : Type u} [LinearOrder P] (xs : List (Seg P)) (i j : Nat) : Bool :=
  match firstSeedFrom xs i with
  | none => false
  | some seed =>
    decide (seed + 3 ≤ j ∧ j < seed + 9) &&
      match Center.window? xs seed j, xs[j]? with
      | some zMax, some leave =>
        decide (¬ zMax.extendsWith leave) &&
          match zMax.departureIndex? .up xs <|> zMax.departureIndex? .down xs with
          | none => false
          | some k =>
            match firstSeedFrom xs (k + 1) with
            | none => false
            | some n =>
              let m := n + extRun xs n
              match Center.window? xs n m, xs[m]? with
              | some nextMax, some nextLeave =>
                decide (¬ nextMax.extendsWith nextLeave) &&
                  (List.range (min (m - n - 2) 7)).all fun extra2 =>
                    match Center.window? xs n (n + 3 + extra2) with
                    | none => true
                    | some next => !expandsWith zMax next
              | _, _ => false
      | _, _ => false

/-- 默认九段规则的扩展确认条件：在 `widerConfirmed` 基础上并上 `isSettledOrdinary`。 -/
def settledConfirmed {P : Type u} [LinearOrder P] (k : Nat)
    (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Bool :=
  widerConfirmed k xs past i j || isSettledOrdinary xs i j

/-- 默认九段规则的扩展已确认行走：沿 `walkRow` 轨迹推进，遇到首个不满足 `settledConfirmed` 的占优块即停。 -/
def settledConfirmedWalk {P : Type u} [LinearOrder P] (k : Nat)
    (xs : List (Seg P)) (past : List Nat) (i : Nat) : List Nat :=
  match _h : winners (carryNineRule CarryNineParams.default) k xs past i with
  | [j] =>
    if settledConfirmed k xs past i j then j :: settledConfirmedWalk k xs (i :: past) j else []
  | _ => []
termination_by xs.length - i
decreasing_by
  obtain ⟨_, hm⟩ := winner_mem _ k xs _h
  obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
  omega

/-- 层深 `k` 上从起点 0、空历史出发的扩展已确认切点行（不含起点 0）。 -/
def settledConfirmedRow {P : Type u} [LinearOrder P] (k : Nat)
    (xs : List (Seg P)) : List Nat :=
  settledConfirmedWalk k xs [] 0

/-- 带层深燃料的扩展已确认塔：每层取 `settledConfirmedRow`，映射回底层原始坐标后经 `Stage.ascend`
粗化上升。写法与 `widerConfirmedCutsGo` 逐项平行。 -/
def settledConfirmedCutsGo {P : Type u} [LinearOrder P] (dir : CoarseDirPolicy)
    (k : Nat) (s : Stage P) : Nat → List (List Nat)
  | 0 => []
  | fuel + 1 =>
    match settledConfirmedRow k s.items with
    | [] => []
    | j :: js =>
      let raw := (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0)
      match s.ascend dir raw with
      | some (_, up) => raw :: settledConfirmedCutsGo dir (k + 1) up fuel
      | none => []

/-- 整座扩展已确认塔的切点：从 `Stage.bottom base`、层深 0 起算，层深燃料取 `base.items.length`。 -/
def settledConfirmedCuts {P : Type u} [LinearOrder P] (dir : CoarseDirPolicy)
    (base : AltSeq P) : List (List Nat) :=
  settledConfirmedCutsGo dir 0 (Stage.bottom base) base.items.length

end

public section

variable {P : Type u} [LinearOrder P]

/-! ## 一、脱核停延与窗口上限引理 -/

/-- 可读引理（脱核封顶）：中枢窗口 `xs[s..j)` 的紧后段 `xs[j]` 不延伸其核时，
任何更长的同起点窗口 `t > j` 均返回 `none`。 -/
theorem window?_none_of_not_extendsWith {xs : List (Seg P)} {s j : Nat}
    {z : Center P} {leave : Seg P}
    (hz : Center.window? xs s j = some z)
    (hlv : xs[j]? = some leave)
    (hnot : ¬ z.extendsWith leave)
    {t : Nat} (ht : j < t) :
    Center.window? xs s t = none := by
  cases h : Center.window? xs s t with
  | none => rfl
  | some z' =>
    exact False.elim (hnot (before_longer hz h ht hlv))

/-- 推论（核已脱离后九段封顶不成立）：当 `j < seed + 9` 且 `xs[j]` 脱离前枢核时，
在任意前缀延长 `ys` 上，九段封顶窗口 `Center.window? ys seed (seed + 9)` 恒为 `none`。 -/
theorem cap_window?_none_of_not_extendsWith {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {seed j : Nat} {z : Center P} {leave : Seg P}
    (hz : Center.window? xs seed j = some z)
    (hlv : xs[j]? = some leave)
    (hnot : ¬ z.extendsWith leave)
    (hlt9 : j < seed + 9) :
    Center.window? ys seed (seed + 9) = none := by
  have hlt : j < xs.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hzy : Center.window? ys seed j = some z := by
    rw [window?_prefix hpre (by omega), hz]
  have hlvy : ys[j]? = some leave := by
    rw [← getElem?_of_prefix hpre hlt, hlv]
  exact window?_none_of_not_extendsWith hzy hlvy hnot hlt9

/-- 可读引理（停延后最大延伸不变）：若从 `n` 起的中枢窗口 `n..m` 已在 `m` 处脱核，
则在 `xs` 及其任意前缀延长 `ys` 上，`extRun` 均等于 `m - n`，后枢停延位置不再变化。 -/
theorem extRun_eq_of_not_extendsWith {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {n m : Nat} {z : Center P} {leave : Seg P}
    (hz : Center.window? xs n m = some z)
    (hlv : xs[m]? = some leave)
    (hnot : ¬ z.extendsWith leave) :
    extRun xs n = m - n ∧ extRun ys n = m - n := by
  have htw : ∀ {α : Type _} (p : α → Bool) {l r : List α} {k : Nat} {x : α},
      l[k]? = some x → (∀ i, i < k → ∀ y, l[i]? = some y → p y = true) → p x = false →
      (l ++ r).takeWhile p = l.takeWhile p ∧ (l.takeWhile p).length = k := by
    intro α p l
    induction l with
    | nil =>
      intro r k x hk _ _
      simp at hk
    | cons a t ih =>
      intro r k x hk hall hpx
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
        subst hk
        simp [hpx]
      | succ k' =>
        have hpa : p a = true := hall 0 (by omega) a (by simp)
        have ht : t[k']? = some x := by simpa using hk
        have hall' : ∀ i, i < k' → ∀ y, t[i]? = some y → p y = true := fun i hi y hy =>
          hall (i + 1) (by omega) y (by simpa using hy)
        obtain ⟨happ, hlen⟩ := ih (r := r) ht hall' hpx
        simp only [List.cons_append, List.takeWhile_cons, hpa, ↓reduceIte, List.length_cons]
        exact ⟨congrArg (a :: ·) happ, congrArg Nat.succ hlen⟩
  have hwf := win_fields hz
  have hmlt : m < xs.length := (List.getElem?_eq_some_iff.mp hlv).1
  obtain ⟨r, rfl⟩ := hpre
  have hdrop : xs.drop n = z.a :: z.b :: z.c :: (z.more ++ xs.drop m) := by
    have h1 : xs.drop n = (xs.drop n).take (m - n) ++ (xs.drop n).drop (m - n) :=
      (List.take_append_drop (m - n) (xs.drop n)).symm
    have htake : (xs.drop n).take (m - n) = z.cover := by
      simpa [List.extract] using hwf.1
    have hdrop2 : (xs.drop n).drop (m - n) = xs.drop m := by
      rw [List.drop_drop, show n + (m - n) = m by omega]
    rw [h1, htake, hdrop2]
    rfl
  have hdrop_y : (xs ++ r).drop n = z.a :: z.b :: z.c :: ((z.more ++ xs.drop m) ++ r) := by
    rw [List.drop_append_of_le_length (by omega), hdrop]
    simp [List.append_assoc]
  have htail_get : (z.more ++ xs.drop m)[z.more.length]? = some leave := by
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_drop, Nat.add_zero]
    exact hlv
  have htail_true : ∀ i, i < z.more.length → ∀ y,
      (z.more ++ xs.drop m)[i]? = some y →
        decide (overlaps (⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ : Bar P)
          y.range) = true := by
    intro i hi y hy
    rw [List.getElem?_append_left hi] at hy
    exact decide_eq_true (z.extension y (List.mem_of_getElem? hy))
  have htail_false :
      decide (overlaps (⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ : Bar P)
        leave.range) = false :=
    decide_eq_false hnot
  obtain ⟨happ, hlen⟩ := htw
    (fun s => decide (overlaps (⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ : Bar P)
      s.range)) (r := r)
    htail_get htail_true htail_false
  have hmore_len : 3 + z.more.length = m - n := by
    have hl := congrArg List.length hwf.1
    simp [List.extract, Center.cover] at hl
    omega
  constructor
  · unfold extRun
    rw [hdrop]
    simp only [z.seed, ↓reduceDIte, hlen, hmore_len]
  · unfold extRun
    rw [hdrop_y]
    simp only [z.seed, ↓reduceDIte, happ, hlen, hmore_len]

/-! ## 二、块尾 `t ≤ j` 评分在延长下不变 -/

/-- 可读引理（前缀内分类不变）：当 `xs <+: ys`、`firstSeedFrom xs i = some seed`、
`j < xs.length` 且 `j < seed + 9` 时，对任意 `t ≤ j` 与任意 `past`，
延长不改变 `carryClass CarryNineParams.default` 在 `t` 处的分类结果。 -/
theorem carryClass_le_prefix {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {i seed j t : Nat} (hseed : firstSeedFrom xs i = some seed)
    (hjlen : j < xs.length) (hj9 : j < seed + 9) (htj : t ≤ j) (past : List Nat) :
    carryClass CarryNineParams.default ys past i t =
      carryClass CarryNineParams.default xs past i t := by
  have hseedx : carrySeed? CarryNineParams.default xs (carryStart CarryNineParams.default i) = some seed := by
    simpa [carrySeed?, carryStart, CarryNineParams.default] using hseed
  have hseedy : carrySeed? CarryNineParams.default ys (carryStart CarryNineParams.default i) = some seed := by
    simpa [carrySeed?, carryStart, CarryNineParams.default] using firstSeedFrom_prefix hpre hseed
  have htlen : t ≤ xs.length := by omega
  have hylen : xs.length ≤ ys.length := hpre.length_le
  have hlt9 : ¬ (seed + 9 ≤ t) := by omega
  have hgt_x : ¬ (t > xs.length) := by omega
  have hgt_y : ¬ (t > ys.length) := by omega
  unfold carryClass
  rw [hseedx, hseedy]
  simp only [Option.bind_eq_bind, Option.bind_some, hgt_x, hgt_y, decide_false, Bool.false_or, hlt9,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  by_cases hlt3 : t < seed + 3
  · simp [hlt3]
  · have hpull := earlyTimingPullback_prefix hpre (seed := seed) htlen
    have hext := extract_prefix hpre (i := i) htlen
    have hwin := window?_prefix hpre (i := seed) htlen
    have hget := getElem?_of_prefix hpre (show t < xs.length by omega)
    simp only [hlt3, decide_false, Bool.false_eq_true, ↓reduceIte, hpull, hext, hwin, hget]

/-- 可读引理（前缀内评分不变）：同条件下，对任意 `t ≤ j` 与任意 `past`，
延长不改变 `carryScore CarryNineParams.default` 在 `t` 处的评分。 -/
theorem carryScore_le_prefix {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {i seed j t : Nat} (hseed : firstSeedFrom xs i = some seed)
    (hjlen : j < xs.length) (hj9 : j < seed + 9) (htj : t ≤ j) (past : List Nat) :
    carryScore CarryNineParams.default ys past i t =
      carryScore CarryNineParams.default xs past i t := by
  unfold carryScore
  rw [carryClass_le_prefix hpre hseed hjlen hj9 htj past]
  cases carryClass CarryNineParams.default xs past i t with
  | none => rfl
  | some c =>
    cases c with
    | zero => rfl
    | succ c' =>
      cases c' with
      | zero =>
        have hany : ((List.range t).any fun u => carryClass CarryNineParams.default ys past i u == some 1) =
            ((List.range t).any fun u => carryClass CarryNineParams.default xs past i u == some 1) := by
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, List.mem_range]
          constructor
          · rintro ⟨u, hu, h1⟩
            rw [carryClass_le_prefix hpre hseed hjlen hj9 (by omega) past] at h1
            exact ⟨u, hu, h1⟩
          · rintro ⟨u, hu, h1⟩
            refine ⟨u, hu, ?_⟩
            rw [carryClass_le_prefix hpre hseed hjlen hj9 (by omega) past]
            exact h1
        simp only [hany]
      | succ _ => rfl

/-! ## 三、第三类离开的前缀保持与唯一锁定 -/

/-- 可读引理（前枢较短窗口无离开）：若同一起点 `seed` 存在更长中枢窗口 `zMax`（`w < j`），
则较短窗口 `z` 的紧后段 `ys[w]` 仍在核内，因此在任意截断前缀 `ys.take t` 上 `z.departureIndex?` 恒为 `none`。 -/
theorem departureIndex?_none_of_longer_window {ys : List (Seg P)} {seed w j t : Nat}
    {z zMax : Center P}
    (hw : Center.window? ys seed w = some z)
    (hmax : Center.window? ys seed j = some zMax)
    (hlt : w < j) (d : Dir) :
    z.departureIndex? d (ys.take t) = none := by
  cases hdep : z.departureIndex? d (ys.take t) with
  | none => rfl
  | some k =>
    exfalso
    have hcov := window?_cover hw
    have hwf := win_fields hw
    have hwfMax := win_fields hmax
    have hstop : z.stop = w := by
      have hl : z.cover.length = w - seed := by
        rw [hcov.2]; simp [List.extract]; omega
      simp only [Center.stop, hcov.1, hl]; omega
    have hget_w : ys[w]? = some (ys[w]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have hext_w : z.extendsWith (ys[w]'(by omega)) := before_longer hw hmax hlt hget_w
    have ht3 := (departureIndex?_eq_some_iff z d (ys.take t) k).mp hdep
    have hsh := thirdAt_imp_thirdShapeAt ht3
    cases d with
    | up =>
      obtain ⟨_, lv, bk, hlv, hbk, hpos, hbuy⟩ := (thirdShapeAt_up_iff z (ys.take t) k).mp hsh
      rcases hpos with h1 | ⟨h2, hlu⟩
      · have hkw : k + 1 = w := h1.trans hstop
        rw [hkw] at hbk
        have hlt_t : w < (ys.take t).length := (List.getElem?_eq_some_iff.mp hbk).1
        have hbk_y : ys[w]? = some bk := by
          rw [← getElem?_of_prefix (List.take_prefix t ys) hlt_t, hbk]
        rw [hget_w] at hbk_y
        cases hbk_y
        exact thirdBuyEvent_back_not_extendsWith hbuy hext_w
      · have hkw : k = w := h2.trans hstop
        rw [hkw] at hlv
        have hlt_t : w < (ys.take t).length := (List.getElem?_eq_some_iff.mp hlv).1
        have hlv_y : ys[w]? = some lv := by
          rw [← getElem?_of_prefix (List.take_prefix t ys) hlt_t, hlv]
        rw [hget_w] at hlv_y
        cases hlv_y
        exact (not_extendsWith_iff z _).mpr (Or.inl hlu) hext_w
    | down =>
      obtain ⟨_, lv, bk, hlv, hbk, hpos, hsell⟩ := (thirdShapeAt_down_iff z (ys.take t) k).mp hsh
      rcases hpos with h1 | ⟨h2, hld⟩
      · have hkw : k + 1 = w := h1.trans hstop
        rw [hkw] at hbk
        have hlt_t : w < (ys.take t).length := (List.getElem?_eq_some_iff.mp hbk).1
        have hbk_y : ys[w]? = some bk := by
          rw [← getElem?_of_prefix (List.take_prefix t ys) hlt_t, hbk]
        rw [hget_w] at hbk_y
        cases hbk_y
        exact thirdSellEvent_back_not_extendsWith hsell hext_w
      · have hkw : k = w := h2.trans hstop
        rw [hkw] at hlv
        have hlt_t : w < (ys.take t).length := (List.getElem?_eq_some_iff.mp hlv).1
        have hlv_y : ys[w]? = some lv := by
          rw [← getElem?_of_prefix (List.take_prefix t ys) hlt_t, hlv]
        rw [hget_w] at hlv_y
        cases hlv_y
        exact (not_extendsWith_iff z _).mpr (Or.inr hld) hext_w

/-- 辅助引理：当 `z.stop ≤ xs.length` 且 `q + 1 < xs.length` 时，`thirdShapeAt` 在前缀延长下取值相同。 -/
theorem thirdShapeAt_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {d : Dir} {q : Nat}
    (hstop : z.stop ≤ xs.length) (hq : q + 1 < xs.length) :
    z.thirdShapeAt d ys q = z.thirdShapeAt d xs q := by
  unfold Center.thirdShapeAt
  rw [extract_prefix hpre hstop,
    ← getElem?_of_prefix hpre (show q < xs.length by omega),
    ← getElem?_of_prefix hpre hq]

/-- 可读引理（第三类离开前缀保持）：已确立的 `z.departureIndex? d xs = some k`
在任意前缀延长 `xs <+: ys` 上仍为 `some k`。 -/
theorem departureIndex?_prefix {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {d : Dir} {k : Nat}
    (h : z.departureIndex? d xs = some k) :
    z.departureIndex? d ys = some k := by
  have ht := (departureIndex?_eq_some_iff z d xs k).mp h
  obtain ⟨hge, hsh, hpos⟩ := (thirdAt_iff z d xs k).mp ht
  have hstop_ge : z.start + 3 ≤ z.stop := by simp [Center.stop, Center.cover]
  have hbounds : z.stop ≤ xs.length ∧ k + 1 < xs.length := by
    cases d with
    | up =>
      obtain ⟨hext, _, _, _, hbk, _, _⟩ := (thirdShapeAt_up_iff z xs k).mp hsh
      have hcovlen := congrArg List.length hext
      simp only [List.extract, List.length_take, List.length_drop] at hcovlen
      have hcl : z.cover.length = z.stop - z.start := by simp [Center.stop]
      have hstop_le : z.stop ≤ xs.length := by omega
      exact ⟨hstop_le, (List.getElem?_eq_some_iff.mp hbk).1⟩
    | down =>
      obtain ⟨hext, _, _, _, hbk, _, _⟩ := (thirdShapeAt_down_iff z xs k).mp hsh
      have hcovlen := congrArg List.length hext
      simp only [List.extract, List.length_take, List.length_drop] at hcovlen
      have hcl : z.cover.length = z.stop - z.start := by simp [Center.stop]
      have hstop_le : z.stop ≤ xs.length := by omega
      exact ⟨hstop_le, (List.getElem?_eq_some_iff.mp hbk).1⟩
  apply (departureIndex?_eq_some_iff z d ys k).mpr
  apply (thirdAt_iff z d ys k).mpr
  refine ⟨hge, ?_, ?_⟩
  · rw [thirdShapeAt_prefix_eq hpre hbounds.1 hbounds.2, hsh]
  · rcases hpos with h1 | ⟨rfl, hprev⟩
    · exact Or.inl h1
    · refine Or.inr ⟨rfl, ?_⟩
      have hq : z.stop - 1 + 1 < xs.length := by omega
      rw [thirdShapeAt_prefix_eq hpre hbounds.1 hq, hprev]

/-- 辅助引理：任一方向上的第三类离开在前缀延长下保持，且 `<|>` 合并结果不变。 -/
theorem departureIndex?_or_prefix {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {k : Nat}
    (h : (z.departureIndex? .up xs <|> z.departureIndex? .down xs) = some k) :
    (z.departureIndex? .up ys <|> z.departureIndex? .down ys) = some k := by
  cases hu : z.departureIndex? .up xs with
  | some ku =>
    rw [hu] at h
    have hku : ku = k := Option.some.inj h
    subst hku
    have huy := departureIndex?_prefix hpre hu
    simp [huy]
  | none =>
    rw [hu] at h
    have hd : z.departureIndex? .down xs = some k := h
    have hdy := departureIndex?_prefix hpre hd
    have huy : z.departureIndex? .up ys = none := by
      cases hu' : z.departureIndex? .up ys with
      | none => rfl
      | some _ =>
        exact False.elim (departureIndex?_up_down_exclusive z ys ⟨by simp [hu'], by simp [hdy]⟩)
    simp [huy, hdy]

/-- 可读引理（截断前缀上的离开位置唯一锁定）：若 `xs <+: ys` 且 `z` 在 `xs` 上已有离开 `k`，
则在任意截断前缀 `ys.take t` 上若出现离开 `k'`，必有 `k' = k`。 -/
theorem departureIndex?_or_take_eq {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {k k' t : Nat}
    (hx : (z.departureIndex? .up xs <|> z.departureIndex? .down xs) = some k)
    (ht : (z.departureIndex? .up (ys.take t) <|> z.departureIndex? .down (ys.take t)) = some k') :
    k' = k := by
  have hy1 := departureIndex?_or_prefix hpre hx
  have hy2 := departureIndex?_or_prefix (List.take_prefix t ys) ht
  rw [hy1] at hy2
  exact Option.some.inj hy2.symm

/-! ## 四、途径二恒假与占优块尾稳定 -/

/-- 可读引理（途径二封死）：在前枢已脱核、离开 `k` 已确立、首个后枢 `n` 已在 `m` 处脱核停延，
且前枢与后枢不超过 9 段的全部窗口均未扩张时，对任意前缀延长 `ys` 与任意目标块尾 `t`，
`earlyTimingPullback ys seed t` 恒为 `false`。 -/
theorem earlyTimingPullback_false_of_settled {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {seed j k n m : Nat} {zMax nextMax : Center P} {leave nextLeave : Seg P}
    (hz : Center.window? xs seed j = some zMax)
    (hlv : xs[j]? = some leave)
    (hnot : ¬ zMax.extendsWith leave)
    (hdep : (zMax.departureIndex? .up xs <|> zMax.departureIndex? .down xs) = some k)
    (hn : firstSeedFrom xs (k + 1) = some n)
    (hnext : Center.window? xs n m = some nextMax)
    (hnlv : xs[m]? = some nextLeave)
    (hnnot : ¬ nextMax.extendsWith nextLeave)
    (hnoexp : ∀ extra2, extra2 < min (m - n - 2) 7 →
      ∀ next, Center.window? xs n (n + 3 + extra2) = some next → expandsWith zMax next = false)
    (t : Nat) :
    earlyTimingPullback ys seed t = false := by
  have hjlt : j < xs.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hmlt : m < xs.length := (List.getElem?_eq_some_iff.mp hnlv).1
  have hzy : Center.window? ys seed j = some zMax := by
    rw [window?_prefix hpre (by omega), hz]
  have hlvy : ys[j]? = some leave := by
    rw [← getElem?_of_prefix hpre hjlt, hlv]
  have hny : firstSeedFrom ys (k + 1) = some n := firstSeedFrom_prefix hpre hn
  have hnexty : Center.window? ys n m = some nextMax := by
    rw [window?_prefix hpre (by omega), hnext]
  have hnlvy : ys[m]? = some nextLeave := by
    rw [← getElem?_of_prefix hpre hmlt, hnlv]
  unfold earlyTimingPullback
  apply List.any_eq_false.mpr
  intro extra _
  cases hw : Center.window? (ys.take t) seed (seed + 3 + extra) with
  | none => simp
  | some z =>
    have hlen_w := (window?_le_len hw).2
    have hwy : Center.window? ys seed (seed + 3 + extra) = some z := by
      rw [window?_prefix (List.take_prefix t ys) hlen_w, hw]
    by_cases hgt : j < seed + 3 + extra
    · rw [window?_none_of_not_extendsWith hzy hlvy hnot hgt] at hwy
      cases hwy
    · by_cases hlt : seed + 3 + extra < j
      · have hdu := departureIndex?_none_of_longer_window hwy hzy hlt .up (t := t)
        have hdd := departureIndex?_none_of_longer_window hwy hzy hlt .down (t := t)
        simp [hdu, hdd]
      · have heq : seed + 3 + extra = j := by omega
        rw [heq, hzy] at hwy
        cases hwy
        cases hdt : zMax.departureIndex? .up (ys.take t) <|> zMax.departureIndex? .down (ys.take t) with
        | none =>
          simp only [hdt, Option.bind_none, Option.any_none, Bool.false_eq_true, not_false_eq_true]
        | some k' =>
          have hk' : k' = k := departureIndex?_or_take_eq hpre hdep hdt
          rcases hk'.symm with rfl
          simp only [hdt, Option.bind_some]
          cases hnt : firstSeedFrom (ys.take t) (k + 1) with
          | none => simp
          | some n' =>
            have hn'y : firstSeedFrom ys (k + 1) = some n' :=
              firstSeedFrom_prefix (List.take_prefix t ys) hnt
            rw [hny] at hn'y
            have hn' : n' = n := Option.some.inj hn'y.symm
            rcases hn'.symm with rfl
            simp only [Option.any_some]
            cases hwt : Center.window? (ys.take t) n t with
            | none => simp
            | some next =>
              simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq, not_and]
              intro hlen9
              have hwf_next := win_fields hwt
              have hty : Center.window? ys n t = some next := by
                rw [window?_prefix (List.take_prefix t ys) hwf_next.2.2, hwt]
              have htle_m : t ≤ m := by
                by_contra hgt_m
                have hnone := window?_none_of_not_extendsWith hnexty hnlvy hnnot (t := t) (by omega)
                rw [hnone] at hty
                cases hty
              have htx : Center.window? xs n t = some next := by
                rw [window?_prefix hpre (by omega)] at hty
                exact hty
              have hty_len : t ≤ ys.length := by
                have := hwf_next.2.2
                simp only [List.length_take] at this
                omega
              have hcovlen : next.cover.length = t - n := by
                have hl := congrArg List.length hwf_next.1
                simp [List.extract] at hl
                omega
              have he2_lt : t - n - 3 < min (m - n - 2) 7 := by omega
              have hteq : n + 3 + (t - n - 3) = t := by omega
              rw [← hteq] at htx
              simp [hnoexp (t - n - 3) he2_lt next htx]

/-- 辅助引理（展开 `isSettledOrdinary = true` 的全部见证）。 -/
theorem isSettledOrdinary_causes {xs : List (Seg P)} {i j : Nat}
    (hs : isSettledOrdinary xs i j = true) :
    ∃ (seed k n m : Nat) (zMax nextMax : Center P) (leave nextLeave : Seg P),
      firstSeedFrom xs i = some seed ∧
      seed + 3 ≤ j ∧ j < seed + 9 ∧
      Center.window? xs seed j = some zMax ∧
      xs[j]? = some leave ∧ ¬ zMax.extendsWith leave ∧
      (zMax.departureIndex? .up xs <|> zMax.departureIndex? .down xs) = some k ∧
      firstSeedFrom xs (k + 1) = some n ∧
      m = n + extRun xs n ∧
      Center.window? xs n m = some nextMax ∧
      xs[m]? = some nextLeave ∧ ¬ nextMax.extendsWith nextLeave ∧
      (∀ extra2, extra2 < min (m - n - 2) 7 →
        ∀ next, Center.window? xs n (n + 3 + extra2) = some next →
          expandsWith zMax next = false) := by
  unfold isSettledOrdinary at hs
  cases hseed : firstSeedFrom xs i with
  | none => simp [hseed] at hs
  | some seed =>
    simp only [hseed, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨hj3, hj9⟩, hm1⟩ := hs
    cases hz : Center.window? xs seed j with
    | none => simp [hz] at hm1
    | some zMax =>
      cases hlv : xs[j]? with
      | none => simp [hz, hlv] at hm1
      | some leave =>
        simp only [hz, hlv, Bool.and_eq_true, decide_eq_true_eq] at hm1
        obtain ⟨hnot, hm2⟩ := hm1
        cases hdep : zMax.departureIndex? .up xs <|> zMax.departureIndex? .down xs with
        | none => simp [hdep] at hm2
        | some k =>
          simp only [hdep] at hm2
          cases hn : firstSeedFrom xs (k + 1) with
          | none => simp [hn] at hm2
          | some n =>
            simp only [hn] at hm2
            cases hnext : Center.window? xs n (n + extRun xs n) with
            | none => simp [hnext] at hm2
            | some nextMax =>
              cases hnlv : xs[n + extRun xs n]? with
              | none => simp [hnext, hnlv] at hm2
              | some nextLeave =>
                simp only [hnext, hnlv, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true] at hm2
                obtain ⟨hnnot, hall⟩ := hm2
                refine ⟨seed, k, n, n + extRun xs n, zMax, nextMax, leave, nextLeave,
                  rfl, hj3, hj9, hz, rfl, hnot, hdep, hn, rfl, hnext, hnlv, hnnot, ?_⟩
                intro extra2 he2 next hwn
                have hmem : extra2 ∈ List.range (min (n + extRun xs n - n - 2) 7) :=
                  List.mem_range.mpr he2
                have hres := hall extra2 hmem
                simp only [hwn, Bool.not_eq_true'] at hres
                exact hres

/-- `isSettledOrdinary` 在任意段列前缀延长下无条件单调保持。 -/
theorem isSettledOrdinary_prefix {xs ys : List (Seg P)} (hpre : xs <+: ys) {i j : Nat}
    (hs : isSettledOrdinary xs i j = true) :
    isSettledOrdinary ys i j = true := by
  obtain ⟨seed, k, n, m, zMax, nextMax, leave, nextLeave,
    hseed, hj3, hj9, hz, hlv, hnot, hdep, hn, hm_eq, hnext, hnlv, hnnot, hnoexp⟩ :=
    isSettledOrdinary_causes hs
  have hjlt : j < xs.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hmlt : m < xs.length := (List.getElem?_eq_some_iff.mp hnlv).1
  have hseedy := firstSeedFrom_prefix hpre hseed
  have hzy : Center.window? ys seed j = some zMax := by
    rw [window?_prefix hpre (by omega), hz]
  have hlvy : ys[j]? = some leave := by
    rw [← getElem?_of_prefix hpre hjlt, hlv]
  have hdepy := departureIndex?_or_prefix hpre hdep
  have hny := firstSeedFrom_prefix hpre hn
  have hext := extRun_eq_of_not_extendsWith hpre hnext hnlv hnnot
  have hmy : n + extRun ys n = m := by
    have hwf := win_fields hnext
    omega
  have hnexty : Center.window? ys n m = some nextMax := by
    rw [window?_prefix hpre (by omega), hnext]
  have hnlvy : ys[m]? = some nextLeave := by
    rw [← getElem?_of_prefix hpre hmlt, hnlv]
  unfold isSettledOrdinary
  simp only [hseedy, hj3, hj9, and_self, decide_true, Bool.true_and, hzy, hlvy,
    decide_eq_true hnot, hdepy, hny, hmy, hnexty, hnlvy, decide_eq_true hnnot, List.all_eq_true]
  intro extra2 he2
  have he2_lt : extra2 < min (m - n - 2) 7 := List.mem_range.mp he2
  have hwn_eq : Center.window? ys n (n + 3 + extra2) = Center.window? xs n (n + 3 + extra2) :=
    window?_prefix hpre (by omega)
  rw [hwn_eq]
  cases hwn : Center.window? xs n (n + 3 + extra2) with
  | none => rfl
  | some next =>
    simp [hnoexp extra2 he2_lt next hwn]

/-- 可读引理（分类唯一）：满足 `isSettledOrdinary xs i j` 时，在任意延长 `xs <+: ys`、
任意既往切点表 `past'` 下，`carryClass CarryNineParams.default` 仅在 `t = j` 返回 `some 0`，
其余 `t` 皆返回 `none`。 -/
theorem carryClass_eq_of_isSettledOrdinary {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {i j : Nat} (hs : isSettledOrdinary xs i j = true) (past' : List Nat) (t : Nat) :
    carryClass CarryNineParams.default ys past' i t =
      if t = j then some 0 else none := by
  obtain ⟨seed, k, n, m, zMax, nextMax, leave, nextLeave,
    hseed, hj3, hj9, hz, hlv, hnot, hdep, hn, _, hnext, hnlv, hnnot, hnoexp⟩ :=
    isSettledOrdinary_causes hs
  have hjlt : j < xs.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hylen : xs.length ≤ ys.length := hpre.length_le
  have hseedy : carrySeed? CarryNineParams.default ys (carryStart CarryNineParams.default i) = some seed := by
    simpa [carrySeed?, carryStart, CarryNineParams.default] using firstSeedFrom_prefix hpre hseed
  have hzy : Center.window? ys seed j = some zMax := by
    rw [window?_prefix hpre (by omega), hz]
  have hlvy : ys[j]? = some leave := by
    rw [← getElem?_of_prefix hpre hjlt, hlv]
  have hcap : Center.window? ys seed (seed + 9) = none :=
    cap_window?_none_of_not_extendsWith hpre hz hlv hnot hj9
  have hpull : earlyTimingPullback ys seed t = false :=
    earlyTimingPullback_false_of_settled hpre hz hlv hnot hdep hn hnext hnlv hnnot hnoexp t
  unfold carryClass
  rw [hseedy]
  simp only [Option.bind_eq_bind, Option.bind_some, hcap, Option.isSome_none, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, hpull, Bool.false_and]
  by_cases ht : t = j
  · rcases ht with rfl
    have hcond : (decide (t > ys.length) || decide (t < seed + 3)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hncap : ¬ (seed + 9 ≤ t) := by omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, hncap, CarryNineParams.default,
      hzy, hlvy, decide_eq_true hnot]
  · simp only [ht, ↓reduceIte]
    by_cases hbad : t > ys.length ∨ t < seed + 3
    · have hcond : (decide (t > ys.length) || decide (t < seed + 3)) = true := by
        simp [hbad]
      simp [hcond]
    · have hcond : (decide (t > ys.length) || decide (t < seed + 3)) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      by_cases hge9 : seed + 9 ≤ t
      · simp [hge9]
      · simp only [hge9, ↓reduceIte, CarryNineParams.default]
        by_cases hltj : t < j
        · cases hwt : Center.window? ys seed t with
          | none => simp
          | some zt =>
            have hget : ys[t]? = some (ys[t]'(by omega)) := List.getElem?_eq_getElem (by omega)
            have hext : zt.extendsWith (ys[t]'(by omega)) := before_longer hwt hzy hltj hget
            simp [hget, hext]
        · have hwt : Center.window? ys seed t = none :=
            window?_none_of_not_extendsWith hzy hlvy hnot (by omega)
          simp [hwt]

/-- 推论（评分唯一）：同条件下，`carryScore` 仅在 `t = j` 返回 `some 0`，其余 `t` 皆返回 `none`。 -/
theorem carryScore_eq_of_isSettledOrdinary {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {i j : Nat} (hs : isSettledOrdinary xs i j = true) (past' : List Nat) (t : Nat) :
    carryScore CarryNineParams.default ys past' i t =
      if t = j then some 0 else none := by
  unfold carryScore
  rw [carryClass_eq_of_isSettledOrdinary hpre hs past' t]
  by_cases ht : t = j <;> simp [ht]

/-- 核心稳定定理（任意段列、任意层深与任意既往切点表）：
若 `xs <+: ys` 且 `isSettledOrdinary xs i j = true`，则在任意延长 `ys`、任意层深 `k'`
与任意既往切点表 `past'` 下，默认九段规则从 `i` 起的唯一占优块尾恒为 `[j]`，
`walkRow` 从 `i` 起的首块恒为 `j`。 -/
theorem settled_stable_of_isSettledOrdinary {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {i j : Nat} (hs : isSettledOrdinary xs i j = true) (k' : Nat) (past' : List Nat) :
    winners (carryNineRule CarryNineParams.default) k' ys past' i = [j] ∧
      (walkRow (carryNineRule CarryNineParams.default) k' ys past' i).head? = some j := by
  obtain ⟨seed, _, _, _, _, _, leave, _, hseed, hj3, _, _, hlv, _, _, _, _, _, _, _, _⟩ :=
    isSettledOrdinary_causes hs
  have hiseed : i ≤ seed := (firstSeedFrom_info hseed).1
  have hjlt : j < xs.length := (List.getElem?_eq_some_iff.mp hlv).1
  have hylen : xs.length ≤ ys.length := hpre.length_le
  have hsc : ∀ t, carryScore CarryNineParams.default ys past' i t =
      if t = j then some 0 else none :=
    carryScore_eq_of_isSettledOrdinary hpre hs past'
  have hmem : (j, 0) ∈ (carryNineRule CarryNineParams.default).ends k' ys past' i := by
    apply List.mem_filterMap.mpr
    refine ⟨j, List.mem_range.mpr (by omega), ?_⟩
    simp [carryNineRule, show i < j by omega, hsc j]
  have hpref : (carryNineRule CarryNineParams.default).preferred k' ys past' i j = true := by
    unfold BlockRule.preferred
    simp only [carryNineRule, hsc j, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro q hq
    obtain ⟨_, _, hr⟩ := mem_ends _ k' ys hq
    change carryScore CarryNineParams.default ys past' i q.1 = some q.2 at hr
    rw [hsc q.1] at hr
    split at hr
    · simp only [Option.some.injEq] at hr; omega
    · cases hr
  have hwin_mem : j ∈ winners (carryNineRule CarryNineParams.default) k' ys past' i :=
    List.mem_map.mpr ⟨(j, 0), List.mem_filter.mpr ⟨hmem, hpref⟩, rfl⟩
  have hne : (carryNineRule CarryNineParams.default).ends k' ys past' i ≠ [] :=
    List.ne_nil_of_mem hmem
  have hlen1 : (winners (carryNineRule CarryNineParams.default) k' ys past' i).length = 1 := by
    simpa [winners] using carry_det k' ys past' i hne
  obtain ⟨j', hj'⟩ := List.length_eq_one_iff.mp hlen1
  have hwy : winners (carryNineRule CarryNineParams.default) k' ys past' i = [j] := by
    rw [hj'] at hwin_mem ⊢
    simp only [List.mem_singleton] at hwin_mem
    subst hwin_mem
    rfl
  exact ⟨hwy, (walkRow_head?_eq_some_iff _ k' ys past' i j).mpr hwy⟩

/-! ## 五、扩展确认条件、扩展行走与扩展已确认塔（任意段列逐层稳定） -/

/-- `widerConfirmed` 蕴含 `settledConfirmed`。 -/
theorem settledConfirmed_of_widerConfirmed {k : Nat} {xs : List (Seg P)} {past : List Nat}
    {i j : Nat} (hc : widerConfirmed k xs past i j = true) :
    settledConfirmed k xs past i j = true := by
  simp [settledConfirmed, hc]

/-- 原 `confirmed` 蕴含 `settledConfirmed`。 -/
theorem settledConfirmed_of_confirmed {k : Nat} {xs : List (Seg P)} {past : List Nat}
    {i j : Nat} (hc : (carryNineRule CarryNineParams.default).confirmed k xs past i j = true) :
    settledConfirmed k xs past i j = true :=
  settledConfirmed_of_widerConfirmed (widerConfirmed_of_confirmed hc)

/-- 辅助引理：`settledConfirmedWalk` 要么为空，要么是唯一占优且满足 `settledConfirmed` 的一步接着递归。 -/
theorem settledConfirmedWalk_cases (k : Nat) (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    settledConfirmedWalk k xs past i = [] ∨
      ∃ j, winners (carryNineRule CarryNineParams.default) k xs past i = [j] ∧
        settledConfirmed k xs past i j = true ∧
        settledConfirmedWalk k xs past i = j :: settledConfirmedWalk k xs (i :: past) j := by
  rw [settledConfirmedWalk]
  split
  · rename_i j hw
    by_cases hc : settledConfirmed k xs past i j = true
    · refine Or.inr ⟨j, hw, hc, ?_⟩
      simp only [hc, ↓reduceIte]
    · left
      simp [hc]
  · exact Or.inl rfl

/-- 同一段列上，`settledConfirmedWalk` 是 `walkRow` 的前缀。 -/
theorem settledConfirmedWalk_prefix_walkRow (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) :
    settledConfirmedWalk k xs past i <+:
      walkRow (carryNineRule CarryNineParams.default) k xs past i := by
  rcases settledConfirmedWalk_cases k xs past i with h | ⟨j, hw, _, h⟩
  · rw [h]; exact List.nil_prefix
  · obtain ⟨_, hm⟩ := winner_mem _ k xs hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
    rw [h, walkRow_cons _ k xs hw]
    exact List.cons_prefix_cons.mpr ⟨rfl, settledConfirmedWalk_prefix_walkRow k xs (i :: past) j⟩
termination_by xs.length - i

/-- 同一段列上，`widerConfirmedWalk` 始终是 `settledConfirmedWalk` 的前缀。 -/
theorem widerConfirmedWalk_prefix_settledConfirmedWalk (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) :
    widerConfirmedWalk k xs past i <+: settledConfirmedWalk k xs past i := by
  rcases widerConfirmedWalk_cases k xs past i with h | ⟨j, hw, hc, h⟩
  · rw [h]; exact List.nil_prefix
  · obtain ⟨_, hm⟩ := winner_mem _ k xs hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
    have hsc : settledConfirmed k xs past i j = true := settledConfirmed_of_widerConfirmed hc
    have hstep : settledConfirmedWalk k xs past i =
        j :: settledConfirmedWalk k xs (i :: past) j := by
      rcases settledConfirmedWalk_cases k xs past i with hw0 | ⟨j', hw', _, h'⟩
      · rw [settledConfirmedWalk] at hw0
        split at hw0
        · rename_i j'' h''
          rw [hw] at h''
          simp only [List.cons.injEq, and_true] at h''
          subst h''
          simp [hsc] at hw0
        · rename_i hne
          exact False.elim (hne j hw)
      · rw [hw] at hw'
        simp only [List.cons.injEq, and_true] at hw'
        subst hw'
        exact h'
    rw [h, hstep]
    exact List.cons_prefix_cons.mpr
      ⟨rfl, widerConfirmedWalk_prefix_settledConfirmedWalk k xs (i :: past) j⟩
termination_by xs.length - i

/-- 同一段列上，`widerConfirmedRow` 始终是 `settledConfirmedRow` 的前缀。 -/
theorem widerConfirmedRow_prefix_settledConfirmedRow (k : Nat) (xs : List (Seg P)) :
    widerConfirmedRow k xs <+: settledConfirmedRow k xs :=
  widerConfirmedWalk_prefix_settledConfirmedWalk k xs [] 0

/-- 同一段列上，原 `confirmedRow` 始终是 `settledConfirmedRow` 的前缀。 -/
theorem confirmedRow_prefix_settledConfirmedRow (k : Nat) (xs : List (Seg P)) :
    confirmedRow (carryNineRule CarryNineParams.default) k xs <+: settledConfirmedRow k xs :=
  List.IsPrefix.trans (confirmedRow_prefix_widerConfirmedRow k xs)
    (widerConfirmedRow_prefix_settledConfirmedRow k xs)

/-- 辅助引理：`settledConfirmedWalk` 从 `i ≤ xs.length` 出发严格递增且不越界。 -/
theorem settledConfirmedWalk_geometry (k : Nat) (xs : List (Seg P))
    (past : List Nat) (i : Nat) (hi : i ≤ xs.length) :
    (i :: settledConfirmedWalk k xs past i).IsChain (· < ·) ∧
      ∀ a ∈ i :: settledConfirmedWalk k xs past i, a ≤ xs.length := by
  rcases settledConfirmedWalk_cases k xs past i with h | ⟨j, hw, _, h⟩
  · rw [h]; exact ⟨.singleton _, by simpa⟩
  · obtain ⟨_, hm⟩ := winner_mem _ k xs hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
    obtain ⟨ch, bd⟩ := settledConfirmedWalk_geometry k xs (i :: past) j hjlen
    rw [h]
    exact ⟨.cons_cons hij ch, by simpa using And.intro hi bd⟩
termination_by xs.length - i

/-- 单步稳定（任意段列）：`xs <+: ys` 时，`xs` 上满足 `settledConfirmed` 的唯一占优块尾 `j`
在 `ys` 上仍是唯一占优块尾，且仍满足 `settledConfirmed`。 -/
theorem settledConfirmed_winners_stable (k : Nat) {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {past : List Nat} {i j : Nat}
    (hw : winners (carryNineRule CarryNineParams.default) k xs past i = [j])
    (hc : settledConfirmed k xs past i j = true) :
    winners (carryNineRule CarryNineParams.default) k ys past i = [j] ∧
      settledConfirmed k ys past i j = true := by
  unfold settledConfirmed at hc
  rcases Bool.or_eq_true_iff.mp hc with hwide | hset
  · obtain ⟨hwy, hcy⟩ := widerConfirmed_winners_stable k hpre hw hwide
    exact ⟨hwy, settledConfirmed_of_widerConfirmed hcy⟩
  · have hwy := (settled_stable_of_isSettledOrdinary hpre hset k past).1
    have hset_y := isSettledOrdinary_prefix hpre hset
    exact ⟨hwy, by simp [settledConfirmed, hset_y]⟩

/-- 行走稳定（任意段列）：`xs <+: ys` 时，`xs` 上的 `settledConfirmedWalk` 同时是
`ys` 上 `walkRow` 与 `settledConfirmedWalk` 的前缀。 -/
theorem settledConfirmedWalk_stable (k : Nat) {xs ys : List (Seg P)} (hpre : xs <+: ys)
    (past : List Nat) (i : Nat) :
    settledConfirmedWalk k xs past i <+:
        walkRow (carryNineRule CarryNineParams.default) k ys past i ∧
      settledConfirmedWalk k xs past i <+: settledConfirmedWalk k ys past i := by
  rcases settledConfirmedWalk_cases k xs past i with h | ⟨j, hw, hc, h⟩
  · rw [h]; exact ⟨List.nil_prefix, List.nil_prefix⟩
  · obtain ⟨_, hm⟩ := winner_mem _ k xs hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
    obtain ⟨hwy, hcy⟩ := settledConfirmed_winners_stable k hpre hw hc
    obtain ⟨ih1, ih2⟩ := settledConfirmedWalk_stable k hpre (i :: past) j
    have hy_step : settledConfirmedWalk k ys past i =
        j :: settledConfirmedWalk k ys (i :: past) j := by
      rcases settledConfirmedWalk_cases k ys past i with hy | ⟨j', hw', _, hy⟩
      · rw [settledConfirmedWalk] at hy
        split at hy
        · rename_i j'' h''
          rw [hwy] at h''
          simp only [List.cons.injEq, and_true] at h''
          subst h''
          simp [hcy] at hy
        · rename_i hne
          exact False.elim (hne j hwy)
      · rw [hwy] at hw'
        simp only [List.cons.injEq, and_true] at hw'
        subst hw'
        exact hy
    rw [h, hy_step, walkRow_cons _ k ys hwy]
    exact ⟨List.cons_prefix_cons.mpr ⟨rfl, ih1⟩, List.cons_prefix_cons.mpr ⟨rfl, ih2⟩⟩
termination_by xs.length - i

/-- 单行稳定（任意段列）：`xs <+: ys` 时，`settledConfirmedRow k xs` 同时是
`walkRow (carryNineRule CarryNineParams.default) k ys [] 0` 与 `settledConfirmedRow k ys` 的前缀。 -/
theorem settledConfirmedRow_stable (k : Nat) {xs ys : List (Seg P)} (hpre : xs <+: ys) :
    settledConfirmedRow k xs <+:
        walkRow (carryNineRule CarryNineParams.default) k ys [] 0 ∧
      settledConfirmedRow k xs <+: settledConfirmedRow k ys :=
  settledConfirmedWalk_stable k hpre [] 0

/-- 高层逐层稳定（阶段形式，任意段列）：两良构阶段的段列与原始边界分别成前缀、
燃料不多于对方时，`settledConfirmedCutsGo` 每一行都是对方规范塔与对方扩展已确认塔对应行的前缀。 -/
theorem settledConfirmedCutsGo_stable {dir : CoarseDirPolicy} :
    ∀ (fuel fuel' k : Nat) {n n' : Nat} (s s' : Stage P), Good n s → Good n' s' →
      s.items <+: s'.items → s.raw <+: s'.raw → fuel ≤ fuel' →
      ∀ (m : Nat) (row : List Nat), (settledConfirmedCutsGo dir k s fuel)[m]? = some row →
        (∃ row', (canonicalCutsGo (carryNineRule CarryNineParams.default) dir k s' fuel')[m]? =
            some row' ∧ row <+: row') ∧
        (∃ row', (settledConfirmedCutsGo dir k s' fuel')[m]? = some row' ∧ row <+: row')
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [settledConfirmedCutsGo] at h
  | f + 1, fuel', k, n, n', s, s', g, g', hi, hr, hf, m, row, h => by
    obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
    cases hsc : settledConfirmedRow k s.items with
    | nil => simp [settledConfirmedCutsGo, hsc] at h
    | cons j js =>
      have geo := settledConfirmedWalk_geometry k s.items [] 0 (Nat.zero_le _)
      change (0 :: settledConfirmedRow k s.items).IsChain _ ∧
        ∀ a ∈ 0 :: settledConfirmedRow k s.items, _ at geo
      rw [hsc] at geo
      have hstab := settledConfirmedRow_stable k hi
      have hpw := hstab.1
      rw [hsc] at hpw
      obtain ⟨tw, hw⟩ := hpw
      have geoW := walkRow_geometry carry_det k s'.items dir (past := []) (Nat.zero_le _)
      rw [← hw] at geoW
      have hpc := hstab.2
      rw [hsc] at hpc
      obtain ⟨tc, hcc⟩ := hpc
      have geoC := settledConfirmedWalk_geometry k s'.items [] 0 (Nat.zero_le _)
      change (0 :: settledConfirmedRow k s'.items).IsChain _ ∧
        ∀ a ∈ 0 :: settledConfirmedRow k s'.items, _ at geoC
      rw [← hcc] at geoC
      obtain ⟨bs, bsW, asc, ascW, good, goodW, pbW, prW⟩ :=
        ascend_prefix dir g g' hi hr (List.prefix_append js tw) geo.1 geo.2 geoW.1 geoW.2
      obtain ⟨bs2, bsC, asc2, ascC, _, goodC, pbC, prC⟩ :=
        ascend_prefix dir g g' hi hr (List.prefix_append js tc) geo.1 geo.2 geoC.1 geoC.2
      rw [asc] at asc2
      simp only [Option.some.injEq, Prod.mk.injEq, Stage.mk.injEq, true_and, and_true] at asc2
      subst asc2
      have hL : settledConfirmedCutsGo dir k s (f + 1) =
          (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0) ::
            settledConfirmedCutsGo dir (k + 1)
              ⟨bs, (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0)⟩ f := by
        simp only [settledConfirmedCutsGo, hsc, asc]
      have hW : canonicalCutsGo (carryNineRule CarryNineParams.default) dir k s' (f' + 1) =
          (0 :: j :: (js ++ tw)).map (fun idx => s'.raw[idx]?.getD 0) ::
            canonicalCutsGo (carryNineRule CarryNineParams.default) dir (k + 1)
              ⟨bsW, (0 :: j :: (js ++ tw)).map (fun idx => s'.raw[idx]?.getD 0)⟩ f' := by
        simp only [canonicalCutsGo, ← hw, List.cons_append, ascW]
      have hC : settledConfirmedCutsGo dir k s' (f' + 1) =
          (0 :: j :: (js ++ tc)).map (fun idx => s'.raw[idx]?.getD 0) ::
            settledConfirmedCutsGo dir (k + 1)
              ⟨bsC, (0 :: j :: (js ++ tc)).map (fun idx => s'.raw[idx]?.getD 0)⟩ f' := by
        simp only [settledConfirmedCutsGo, ← hcc, List.cons_append, ascC]
      rw [hL] at h
      rw [hW, hC]
      cases m with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨⟨_, rfl, prW⟩, ⟨_, rfl, prC⟩⟩
      | succ m =>
        simp only [List.getElem?_cons_succ] at h ⊢
        exact ⟨(settledConfirmedCutsGo_stable f f' (k + 1) _ _ good goodW pbW prW (by omega) m row h).1,
          (settledConfirmedCutsGo_stable f f' (k + 1) _ _ good goodC pbC prC (by omega) m row h).2⟩

/-- 整塔稳定（扩展已确认塔）：底层段列 `base.items <+: base'.items` 时，
`settledConfirmedCuts dir base` 的每一行都是延拓后规范塔 `canonicalCuts` 与
扩展已确认塔 `settledConfirmedCuts` 对应行的前缀。 -/
theorem settledConfirmedCuts_stable {dir : CoarseDirPolicy} {base base' : AltSeq P}
    (hp : base.items <+: base'.items) (m : Nat) {row : List Nat}
    (h : (settledConfirmedCuts dir base)[m]? = some row) :
    (∃ row', (canonicalCuts (carryNineRule CarryNineParams.default) dir base')[m]? =
        some row' ∧ row <+: row') ∧
      (∃ row', (settledConfirmedCuts dir base')[m]? = some row' ∧ row <+: row') :=
  settledConfirmedCutsGo_stable _ _ 0 _ _ (good_bottom base) (good_bottom base') hp
    (bottom_raw_prefix hp) hp.length_le m row h

/-- 阶段包含：同一良构阶段上，`widerConfirmedCutsGo` 的每一行都是 `settledConfirmedCutsGo` 对应行的前缀。 -/
theorem widerConfirmedCutsGo_prefix_settledConfirmedCutsGo {dir : CoarseDirPolicy} :
    ∀ (fuel k : Nat) {n : Nat} (s s' : Stage P), Good n s → Good n s' →
      s.items <+: s'.items → s.raw <+: s'.raw →
      ∀ (m : Nat) (row : List Nat),
        (widerConfirmedCutsGo dir k s fuel)[m]? = some row →
        ∃ row', (settledConfirmedCutsGo dir k s' fuel)[m]? = some row' ∧ row <+: row'
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [widerConfirmedCutsGo] at h
  | f + 1, k, n, s, s', g, g', hi, hr, m, row, h => by
    cases hwc : widerConfirmedRow k s.items with
    | nil => simp [widerConfirmedCutsGo, hwc] at h
    | cons j js =>
      have geo := widerConfirmedWalk_geometry k s.items [] 0 (Nat.zero_le _)
      change (0 :: widerConfirmedRow k s.items).IsChain _ ∧
        ∀ a ∈ 0 :: widerConfirmedRow k s.items, _ at geo
      rw [hwc] at geo
      have hpw : widerConfirmedRow k s.items <+: settledConfirmedRow k s'.items :=
        List.IsPrefix.trans (widerConfirmedRow_prefix_settledConfirmedRow k s.items)
          (settledConfirmedRow_stable k hi).2
      rw [hwc] at hpw
      obtain ⟨tw, hw⟩ := hpw
      have geoW := settledConfirmedWalk_geometry k s'.items [] 0 (Nat.zero_le _)
      change (0 :: settledConfirmedRow k s'.items).IsChain _ ∧
        ∀ a ∈ 0 :: settledConfirmedRow k s'.items, _ at geoW
      rw [← hw] at geoW
      obtain ⟨bs, bsW, asc, ascW, good, goodW, pbW, prW⟩ :=
        ascend_prefix dir g g' hi hr (List.prefix_append js tw) geo.1 geo.2 geoW.1 geoW.2
      have hL : widerConfirmedCutsGo dir k s (f + 1) =
          (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0) ::
            widerConfirmedCutsGo dir (k + 1)
              ⟨bs, (0 :: j :: js).map (fun idx => s.raw[idx]?.getD 0)⟩ f := by
        simp only [widerConfirmedCutsGo, hwc, asc]
      have hW : settledConfirmedCutsGo dir k s' (f + 1) =
          (0 :: j :: (js ++ tw)).map (fun idx => s'.raw[idx]?.getD 0) ::
            settledConfirmedCutsGo dir (k + 1)
              ⟨bsW, (0 :: j :: (js ++ tw)).map (fun idx => s'.raw[idx]?.getD 0)⟩ f := by
        simp only [settledConfirmedCutsGo, ← hw, List.cons_append, ascW]
      rw [hL] at h
      rw [hW]
      cases m with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨_, rfl, prW⟩
      | succ m =>
        simp only [List.getElem?_cons_succ] at h ⊢
        exact widerConfirmedCutsGo_prefix_settledConfirmedCutsGo f (k + 1) _ _ good goodW pbW prW m row h

/-- 整塔包含（宽于 `widerConfirmedCuts`）：对任意底层 `AltSeq`，`widerConfirmedCuts` 的每一行都是
`settledConfirmedCuts` 对应行的前缀。 -/
theorem widerConfirmedCuts_prefix_settledConfirmedCuts {dir : CoarseDirPolicy} (base : AltSeq P)
    (m : Nat) {row : List Nat}
    (h : (widerConfirmedCuts dir base)[m]? = some row) :
    ∃ row', (settledConfirmedCuts dir base)[m]? = some row' ∧ row <+: row' :=
  widerConfirmedCutsGo_prefix_settledConfirmedCutsGo _ 0 _ _ (good_bottom base) (good_bottom base)
    (List.prefix_refl _) (List.prefix_refl _) m row h

/-- 整塔包含（宽于原 `confirmedCuts`）：对任意底层 `AltSeq`，原 `confirmedCuts` 的每一行都是
`settledConfirmedCuts` 对应行的前缀。 -/
theorem confirmedCuts_prefix_settledConfirmedCuts {dir : CoarseDirPolicy} (base : AltSeq P)
    (m : Nat) {row : List Nat}
    (h : (confirmedCuts (carryNineRule CarryNineParams.default) dir base)[m]? = some row) :
    ∃ row', (settledConfirmedCuts dir base)[m]? = some row' ∧ row <+: row' := by
  obtain ⟨row1, h1, hp1⟩ := confirmedCuts_prefix_widerConfirmedCuts base m h
  obtain ⟨row2, h2, hp2⟩ := widerConfirmedCuts_prefix_settledConfirmedCuts base m h1
  exact ⟨row2, h2, List.IsPrefix.trans hp1 hp2⟩

end

end ChanLab.Tower
