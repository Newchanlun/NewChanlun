module

public import Chan.Defs.Limits.Liveness
public import Chan.Proofs.CanonicalTowerExistence
public import ChanLab.Proved.Tower.LiveTail
public import ChanLab.Proved.Tower.RewriteDynamics
public import ChanLab.Proved.Tower.ThirdDeparturePersist
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws

/-!
# S1：正股在线回测的无前视性与不重画性（#2634 猜想第三批己）

记默认九段规则 `R := carryNineRule CarryNineParams.default`。
定义「现行在线取法」`onlineConfirmedRow k xs`：取去掉末段后的规范行再去掉末切点
`(walkRow R k xs.dropLast [] 0).dropLast` 与 `liveConfirmedRow k xs` 中较长者。
并在前缀长度 `t` 上定义只读前缀交易规则 `onlineOrdersAt k xs t`：
对 `onlineConfirmedRow k (xs.take t)` 相对前一步 `t - 1` 新增的每个切点块 `(i, c)`，
若该块满足「向下脱核离开后的普通块尾」或「首枢第三类离开确立」（`isS1OrderTrigger`），
则在时刻 `t` 下单。

本文件证明：
1. **在线取法稳定性与前缀单调性**：对任意 `Zigzag P`、任意层深 `k`、任意前缀延长 `xs <+: ys`
   （乃至末段沿方向延伸后再延长 `ExtendsLastSeg xs xs' ∧ xs' <+: ys`），
   `onlineConfirmedRow k xs <+: walkRow R k ys [] 0`，且随前缀长 `t` 单调前缀增长；
2. **S1 (a) 无前视（前缀可观测）**：`onlineOrdersAt k xs t` 只依赖 `xs.take t`
   （`onlineOrdersAt_take_eq`），并在无限价格路径 `InfPath P` 上直接满足主线
   `Chan.Defs.Limits.PrefixObservable`（`onlineOrderTriggeredAt_prefixObservable_of_extract`、
   `onlineOrderTriggeredAt_prices_prefixObservable`）；
3. **S1 (b) 不重画且块型不变**：每笔在时刻 `t` 下单所依据的块 `(i, c)`，
   在任意一般段列延长 `ys` 的规范行 `walkRow R k ys [] 0` 中仍作为同一块 `(i, c)` 存在，
   其 `carryClass` 块型保持不变，且下单触发条件 `isS1OrderTrigger` 在 `ys` 上仍为真。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws

universe u

@[expose] public section

/-- 现行在线取法：取去掉末段后的规范行再去掉最后一个切点，与 `liveConfirmedRow k xs` 中较长者。 -/
def onlineConfirmedRow {P : Type u} [LinearOrder P] (k : Nat) (xs : List (Seg P)) : List Nat :=
  let r1 := (walkRow (carryNineRule CarryNineParams.default) k xs.dropLast [] 0).dropLast
  let r2 := liveConfirmedRow k xs
  if r2.length > r1.length then r2 else r1

/-- 把切点行 `row` 拆成逐块的 `(块首, 块尾)` 对列表（首块起于 `0`）。 -/
def rowBlocks (row : List Nat) : List (Nat × Nat) :=
  (0 :: row).zip row

/-- 块 `(i, c)` 是否为默认九段规则下的「向下脱核离开后的普通块尾」。 -/
def isDownBreakBlock {P : Type u} [LinearOrder P] (xs : List (Seg P)) (i c : Nat) : Bool :=
  match firstSeedFrom xs i with
  | none => false
  | some seed =>
    carryClass CarryNineParams.default xs [] i c == some 0 &&
      match Center.window? xs seed c, xs[c]? with
      | some z, some leave => decide (z.leavesDown leave)
      | _, _ => false

/-- 块 `(i, c)` 的首枢最大连续延伸窗口（截断于 `c`）是否已在 `xs` 上确立第三类离开（任一方向）。 -/
def isThirdDepBlock {P : Type u} [LinearOrder P] (xs : List (Seg P)) (i c : Nat) : Bool :=
  match firstSeedFrom xs i with
  | none => false
  | some seed =>
    let stop := min c (seed + extRun xs seed)
    match Center.window? xs seed stop with
    | some z => z.destroyed xs
    | none => false

/-- S1 下单块触发条件：向下脱核离开后的普通块尾，或首枢第三类离开已确立。 -/
def isS1OrderTrigger {P : Type u} [LinearOrder P] (xs : List (Seg P)) (i c : Nat) : Bool :=
  isDownBreakBlock xs i c || isThirdDepBlock xs i c

/-- 前缀长 `t` 相对 `t - 1` 由 `onlineConfirmedRow` 新确认的切点块 `(i, c)` 列表。 -/
def onlineNewBlocksAt {P : Type u} [LinearOrder P] (k : Nat) (xs : List (Seg P)) :
    Nat → List (Nat × Nat)
  | 0 => []
  | t + 1 =>
    let prev := onlineConfirmedRow k (xs.take t)
    let curr := onlineConfirmedRow k (xs.take (t + 1))
    (rowBlocks curr).drop prev.length

/-- S1 只读前缀交易规则：在前缀长 `t` 上，返回所有新增且满足触发条件的下单依据块 `(i, c)`。 -/
def onlineOrdersAt {P : Type u} [LinearOrder P] (k : Nat) (xs : List (Seg P)) (t : Nat) :
    List (Nat × Nat) :=
  (onlineNewBlocksAt k xs t).filter (fun p => isS1OrderTrigger (xs.take t) p.1 p.2)

/-- S1 只读前缀交易规则在时刻 `t` 是否触发至少一笔下单。 -/
def onlineOrderTriggeredAt {P : Type u} [LinearOrder P] (k : Nat) (xs : List (Seg P)) (t : Nat) :
    Bool :=
  !(onlineOrdersAt k xs t).isEmpty

end

public section

variable {P : Type u} [LinearOrder P]

/-! ## 一、基础辅助引理：列表前缀、块对与 `carryClass` 前缀保持 -/

theorem prefix_of_prefix_same_len {α : Type _} {a b w : List α}
    (ha : a <+: w) (hb : b <+: w) (hlen : a.length ≤ b.length) :
    a <+: b := by
  obtain ⟨ta, rfl⟩ := ha
  have htake : (a ++ ta).take b.length = b := by
    obtain ⟨tb, htb⟩ := hb
    rw [← htb, List.take_left]
  rw [← htake, List.take_append, List.take_of_length_le hlen]
  exact List.prefix_append _ _

theorem zip_cons_prefix_append (rest : List Nat) :
    ∀ (x : Nat) (xs : List Nat), (x :: xs).zip xs <+: (x :: (xs ++ rest)).zip (xs ++ rest)
  | _, [] => List.nil_prefix
  | x, y :: ys => by
    simp only [List.cons_append, List.zip_cons_cons, List.cons_prefix_cons, true_and]
    exact zip_cons_prefix_append rest y ys

theorem rowBlocks_prefix_subset {a b : List Nat} (hpre : a <+: b) :
    ∀ p ∈ rowBlocks a, p ∈ rowBlocks b := by
  obtain ⟨rest, rfl⟩ := hpre
  exact (zip_cons_prefix_append rest 0 a).subset

theorem mem_rowBlocks_mem_row {row : List Nat} {i c : Nat}
    (hmem : (i, c) ∈ rowBlocks row) : c ∈ row := by
  unfold rowBlocks at hmem
  exact (List.of_mem_zip hmem).2

theorem mem_rowBlocks_winners {r : BlockRule.{u}} {k : Nat} {xs : List (Seg P)}
    (hd : DeterministicRule r) {i c : Nat}
    (hmem : (i, c) ∈ rowBlocks (walkRow r k xs [] 0)) :
    ∃ past, winners r k xs past i = [c] := by
  have hw := walkRow_walk r k xs hd [] 0
  suffices ∀ (past : List Nat) (start : Nat) (tail : List Nat),
      Walk r k xs past start tail →
      ∀ p ∈ (start :: tail).zip tail, ∃ past', winners r k xs past' p.1 = [p.2] from
    this [] 0 (walkRow r k xs [] 0) hw (i, c) hmem
  intro past start tail w
  induction w with
  | @stop p s _ =>
    intro q hq; simp at hq
  | @step p s j js hwin _ ih =>
    intro q hq
    simp only [List.zip_cons_cons, List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact ⟨p, hwin⟩
    · exact ih q hq'

/-- 辅助引理：`Zigzag` 上任意前缀延长下 `walkRow` 的长度单调不减。 -/
theorem walkRow_length_mono_zigzag {xs : Zigzag P} {ys : List (Seg P)}
    (hpre : xs.toAltSeq.items <+: ys) (k : Nat) (past : List Nat) (i : Nat) :
    (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).length ≤
      (walkRow (carryNineRule CarryNineParams.default) k ys past i).length := by
  rcases walkRow_prefix_or_firstDiff_lt (k := k) hpre past i with hrow | ⟨m, _, _, _, hmx, hmy, _⟩
  · exact hrow.length_le
  · have hdl := walkRow_dropLast_prefix_zigzag hpre k past i
    have hlt_y : m < (walkRow (carryNineRule CarryNineParams.default) k ys past i).length :=
      (List.getElem?_eq_some_iff.mp hmy).1
    have hlen_x : m < (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).length :=
      (List.getElem?_eq_some_iff.mp hmx).1
    by_cases hlast : m + 1 = (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).length
    · omega
    · exfalso
      have hlt_dl : m < (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).dropLast.length := by
        simp; omega
      have hget := hdl.getElem hlt_dl
      have hdl_get : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i).dropLast[m]'hlt_dl =
          (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i)[m]'hlen_x := by
        simp [List.dropLast_eq_take]
      rw [hdl_get] at hget
      have h1 : (walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i)[m]? =
          some ((walkRow (carryNineRule CarryNineParams.default) k xs.toAltSeq.items past i)[m]'hlen_x) :=
        List.getElem?_eq_getElem hlen_x
      have h2 : (walkRow (carryNineRule CarryNineParams.default) k ys past i)[m]? =
          some ((walkRow (carryNineRule CarryNineParams.default) k ys past i)[m]'hlt_y) :=
        List.getElem?_eq_getElem hlt_y
      rw [h1] at hmx; rw [h2] at hmy
      injection hmx with hx'; injection hmy with hy'
      omega

/-- 辅助引理：`earlyTimingPullback` 只依赖 `xs.take j`，故在任意 `xs <+: ys` 且 `j ≤ xs.length` 时不变。 -/
theorem earlyTimingPullback_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {seed j : Nat} (hj : j ≤ xs.length) :
    earlyTimingPullback ys seed j = earlyTimingPullback xs seed j := by
  unfold earlyTimingPullback
  obtain ⟨rest, rfl⟩ := hpre
  rw [List.take_append_of_le_length hj]

/-- 辅助引理：`extract a b` 在 `b ≤ xs.length` 时前缀不变。 -/
theorem extract_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {a b : Nat} (hb : b ≤ xs.length) :
    ys.extract a b = xs.extract a b := by
  obtain ⟨rest, rfl⟩ := hpre
  rw [List.extract_eq_take_drop, List.extract_eq_take_drop]
  by_cases ha : a ≤ xs.length
  · rw [List.drop_append_of_le_length ha,
      List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  · have h0 : b - a = 0 := by omega
    simp [h0]

/-- 辅助引理：`blockExtWithin` 只依赖 `xs.extract i j`，故在任意 `xs <+: ys` 且 `j ≤ xs.length` 时不变。 -/
theorem blockExtWithin_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {bound i j : Nat} (hj : j ≤ xs.length) :
    blockExtWithin bound (ys.extract i j) = blockExtWithin bound (xs.extract i j) := by
  rw [extract_prefix_eq hpre hj]

/-- 辅助引理：`BlockRule.coarsen` 只依赖 `xs.extract a b`，在 `b ≤ xs.length` 时前缀不变。 -/
theorem coarsen_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {a b : Nat} {dir : CoarseDirPolicy} (hb : b ≤ xs.length) :
    BlockRule.coarsen ys a b dir = BlockRule.coarsen xs a b dir := by
  have hlen_le := hpre.length_le
  have hex := extract_prefix_eq hpre (a := a) hb
  unfold BlockRule.coarsen
  have hb' : b ≤ ys.length := Nat.le_trans hb hlen_le
  simp only [hb, hb', and_true, hex]

/-- 辅助引理：`nineEnd?` 只依赖 `seed + 9` 以内的段，故在 `seed + 9 ≤ xs.length` 时前缀不变。 -/
theorem nineEnd?_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {seed : Nat} (h9 : seed + 9 ≤ xs.length) :
    nineEnd? CarryNineParams.default ys seed = nineEnd? CarryNineParams.default xs seed := by
  unfold nineEnd? nineAt
  have hw := window?_prefix hpre (i := seed) (j := seed + 9) h9
  have hc1 := coarsen_prefix_eq hpre (a := seed) (b := seed + 3) (dir := CoarseDirPolicy.firstSegment) (by omega)
  have hc2 := coarsen_prefix_eq hpre (a := seed + 3) (b := seed + 6) (dir := CoarseDirPolicy.firstSegment) (by omega)
  have hc3 := coarsen_prefix_eq hpre (a := seed + 6) (b := seed + 9) (dir := CoarseDirPolicy.firstSegment) (by omega)
  simp only [hw, hc1, hc2, hc3]

/-- **块型前缀不变引理（任意段列、无需 `Zigzag`）**：
默认九段规则下，只要 `carryClass default xs past i c = some cls`，
则在任意前缀延长 `xs <+: ys` 上 `carryClass default ys past i c = some cls`。 -/
theorem carryClass_prefix_eq_of_isSome {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {past : List Nat} {i c cls : Nat}
    (hcls : carryClass CarryNineParams.default xs past i c = some cls) :
    carryClass CarryNineParams.default ys past i c = some cls := by
  unfold carryClass at hcls ⊢
  have hcs_x : carrySeed? CarryNineParams.default xs (carryStart CarryNineParams.default i) =
      firstSeedFrom xs i := by
    simp [carryStart, CarryNineParams.default, carrySeed?]
  have hcs_y : carrySeed? CarryNineParams.default ys (carryStart CarryNineParams.default i) =
      firstSeedFrom ys i := by
    simp [carryStart, CarryNineParams.default, carrySeed?]
  rw [hcs_x] at hcls
  rw [hcs_y]
  simp only [bind, Option.bind] at hcls ⊢
  cases hs : firstSeedFrom xs i with
  | none => rw [hs] at hcls; cases hcls
  | some seed =>
    rw [hs] at hcls
    rw [firstSeedFrom_prefix hpre hs]
    dsimp only at hcls ⊢
    have hlen_le : xs.length ≤ ys.length := hpre.length_le
    by_cases hbad : c > xs.length ∨ c < seed + 3
    · have hbad' : (decide (c > xs.length) || decide (c < seed + 3)) = true := by
        rcases hbad with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [hbad'] at hcls; cases hcls
    · have hcle : c ≤ xs.length := Nat.le_of_not_lt (fun h => hbad (Or.inl h))
      have hge3 : seed + 3 ≤ c := Nat.le_of_not_lt (fun h => hbad (Or.inr h))
      have hokx : (decide (c > xs.length) || decide (c < seed + 3)) = false := by simp; omega
      have hoky : (decide (c > ys.length) || decide (c < seed + 3)) = false := by simp; omega
      rw [hokx] at hcls
      rw [hoky]
      simp only [Bool.false_eq_true, ↓reduceIte] at hcls ⊢
      by_cases hcap : seed + 9 ≤ c
      · have hw9 := window?_prefix hpre (i := seed) (j := seed + 9) (by omega)
        have hcond : (decide (seed + 9 ≤ c) && (Center.window? ys seed (seed + 9)).isSome) =
            (decide (seed + 9 ≤ c) && (Center.window? xs seed (seed + 9)).isSome) := by
          rw [hw9]
        rw [hcond]
        split at hcls
        · rename_i h9x
          simp only [h9x, ↓reduceIte]
          split at hcls
          · cases hcls
          · rename_i hneq
            rw [ite_eq_right (fun h => False.elim (hneq h))]
            have hne := nineEnd?_prefix_eq hpre (seed := seed) (by omega)
            rw [hne]
            exact hcls
        · rename_i h9x
          rw [ite_eq_right (fun h => False.elim (h9x h))]
          rw [earlyTimingPullback_prefix_eq hpre hcle, blockExtWithin_prefix_eq hpre hcle]
          simp only [hcap, ↓reduceIte] at hcls ⊢
          exact hcls
      · have hcapx : (decide (seed + 9 ≤ c) && (Center.window? xs seed (seed + 9)).isSome) = false := by
          simp [hcap]
        have hcapy : (decide (seed + 9 ≤ c) && (Center.window? ys seed (seed + 9)).isSome) = false := by
          simp [hcap]
        rw [hcapx] at hcls
        rw [hcapy]
        simp only [Bool.false_eq_true, ↓reduceIte] at hcls ⊢
        rw [earlyTimingPullback_prefix_eq hpre hcle, blockExtWithin_prefix_eq hpre hcle]
        split at hcls
        · rename_i hup; simp only [hup, ↓reduceIte]; exact hcls
        · rename_i hup
          rw [ite_eq_right (fun h => False.elim (hup h))]
          simp only [hcap, ↓reduceIte, CarryNineParams.default] at hcls ⊢
          rw [window?_prefix hpre hcle]
          cases hw : Center.window? xs seed c with
          | none => rw [hw] at hcls; cases hcls
          | some z =>
            rw [hw] at hcls
            cases hl : xs[c]? with
            | none => rw [hl] at hcls; cases hcls
            | some lv =>
              rw [hl] at hcls
              have hclt : c < xs.length := (List.getElem?_eq_some_iff.mp hl).1
              have hly : ys[c]? = some lv := by
                rw [List.getElem?_eq_getElem (by omega), ← hpre.getElem hclt,
                  ← List.getElem?_eq_getElem hclt, hl]
              rw [hly]
              exact hcls

/-- 辅助引理：`extRun` 随前缀延长单调不减。 -/
theorem extRun_prefix_le {xs ys : List (Seg P)} (hpre : xs <+: ys) (seed : Nat) :
    extRun xs seed ≤ extRun ys seed := by
  by_cases hcs : CanSeedCenter xs seed = true
  · have h3 : 3 ≤ extRun xs seed := by
      have hwin := (canSeedCenter_iff_window3 xs seed).mp hcs
      exact (extRun_ge_iff_window?_isSome (xs := xs) (s := seed) (k := 3) (le_refl 3)).mpr hwin
    have hwinx : (Center.window? xs seed (seed + extRun xs seed)).isSome = true :=
      (extRun_ge_iff_window?_isSome h3).mp (le_refl _)
    have hle_len : seed + extRun xs seed ≤ xs.length := by
      have hle := extRun_le_length xs seed
      have hsle : seed + 3 ≤ xs.length := by
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((canSeedCenter_iff_window3 xs seed).mp hcs)
        exact (window?_info hz).2.2.2.1
      omega
    have hwiny : (Center.window? ys seed (seed + extRun xs seed)).isSome = true := by
      rw [window?_prefix hpre hle_len]; exact hwinx
    exact (extRun_ge_iff_window?_isSome h3).mpr hwiny
  · have he0 : extRun xs seed = 0 := by
      unfold extRun
      cases hdrop : xs.drop seed with
      | nil => rfl
      | cons a t1 =>
        cases t1 with
        | nil => rfl
        | cons b t2 =>
          cases t2 with
          | nil => rfl
          | cons c tail =>
            have hnot : ¬ (Center.seedBounds a b c).1 ≤ (Center.seedBounds a b c).2 := by
              intro hle
              have hwin3 : (Center.window? xs seed (seed + 3)).isSome = true := by
                unfold Center.window?
                have hlen_drop : 3 ≤ (xs.drop seed).length := by rw [hdrop]; simp
                have hlt : ¬ (seed + 3 > xs.length) := by
                  simp only [List.length_drop] at hlen_drop; omega
                have hex : xs.extract seed (seed + 3) = [a, b, c] := by
                  rw [List.extract_eq_take_drop, hdrop, Nat.add_sub_cancel_left]; rfl
                simp [hlt, hex, hle]
              exact hcs ((canSeedCenter_iff_window3 xs seed).mpr hwin3)
            simp [hnot]
    omega

/-- S1 触发条件前缀保持（向下脱核普通块）。 -/
theorem isDownBreakBlock_prefix_true {xs ys : List (Seg P)} (hpre : xs <+: ys) {i c : Nat}
    (h : isDownBreakBlock xs i c = true) :
    isDownBreakBlock ys i c = true := by
  unfold isDownBreakBlock at h ⊢
  cases hs : firstSeedFrom xs i with
  | none => rw [hs] at h; cases h
  | some seed =>
    rw [hs] at h
    rw [firstSeedFrom_prefix hpre hs]
    simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
    obtain ⟨hcls, hrest⟩ := h
    refine ⟨carryClass_prefix_eq_of_isSome hpre hcls, ?_⟩
    cases hw : Center.window? xs seed c with
    | none => rw [hw] at hrest; cases hrest
    | some z =>
      rw [hw] at hrest
      cases hl : xs[c]? with
      | none => rw [hl] at hrest; cases hrest
      | some lv =>
        rw [hl] at hrest
        have hcle := (window?_info hw).2.2.2.1
        have hclt := (List.getElem?_eq_some_iff.mp hl).1
        have hlen_le := hpre.length_le
        have hly : ys[c]? = some lv := by
          rw [List.getElem?_eq_getElem (by omega), ← hpre.getElem hclt,
            ← List.getElem?_eq_getElem hclt, hl]
        rw [window?_prefix hpre hcle, hw, hly]
        exact hrest

/-- 辅助引理：`z.destroyed xs = true` 蕴含 `xs[z.stop]? = some lv` 且 `¬ z.extendsWith lv`。 -/
theorem destroyed_exists_break {xs : List (Seg P)} {z : Center P}
    (hdes : z.destroyed xs = true) :
    ∃ lv, xs[z.stop]? = some lv ∧ ¬ z.extendsWith lv := by
  unfold Center.destroyed at hdes
  simp only [Bool.or_eq_true, Option.isSome_iff_exists] at hdes
  rcases hdes with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hth := (departureIndex?_eq_some_iff z .up xs k).mp hk
    have hsh := ((thirdAt_iff z .up xs k).mp hth).2.1
    obtain ⟨_, lv, bk, hlv, hbk, hpos, hev⟩ := (thirdShapeAt_up_iff z xs k).mp hsh
    rcases hpos with h1 | ⟨h2, hup⟩
    · have hbk' : xs[z.stop]? = some bk := by rw [← h1]; exact hbk
      exact ⟨bk, hbk', (not_extendsWith_iff_leaves z bk).mpr (Or.inl hev.2.2)⟩
    · have hlv' : xs[z.stop]? = some lv := by rw [← h2]; exact hlv
      exact ⟨lv, hlv', (not_extendsWith_iff_leaves z lv).mpr (Or.inl hup)⟩
  · have hth := (departureIndex?_eq_some_iff z .down xs k).mp hk
    have hsh := ((thirdAt_iff z .down xs k).mp hth).2.1
    obtain ⟨_, lv, bk, hlv, hbk, hpos, hev⟩ := (thirdShapeAt_down_iff z xs k).mp hsh
    rcases hpos with h1 | ⟨h2, hdn⟩
    · have hbk' : xs[z.stop]? = some bk := by rw [← h1]; exact hbk
      exact ⟨bk, hbk', (not_extendsWith_iff_leaves z bk).mpr (Or.inr hev.2.2)⟩
    · have hlv' : xs[z.stop]? = some lv := by rw [← h2]; exact hlv
      exact ⟨lv, hlv', (not_extendsWith_iff_leaves z lv).mpr (Or.inr hdn)⟩

/-- S1 触发条件前缀保持（首枢第三类离开已确立）。 -/
theorem isThirdDepBlock_prefix_true {xs ys : List (Seg P)} (hpre : xs <+: ys) {i c : Nat}
    (h : isThirdDepBlock xs i c = true) :
    isThirdDepBlock ys i c = true := by
  unfold isThirdDepBlock at h ⊢
  cases hs : firstSeedFrom xs i with
  | none => rw [hs] at h; cases h
  | some seed =>
    rw [hs] at h
    rw [firstSeedFrom_prefix hpre hs]
    dsimp only at h ⊢
    cases hw : Center.window? xs seed (min c (seed + extRun xs seed)) with
    | none => rw [hw] at h; cases h
    | some z =>
      rw [hw] at h
      have hstop_eq : min c (seed + extRun ys seed) = min c (seed + extRun xs seed) := by
        by_cases hcm : c ≤ seed + extRun xs seed
        · have hle := extRun_prefix_le hpre seed
          omega
        · have hmin_eq : min c (seed + extRun xs seed) = seed + extRun xs seed := by omega
          rw [hmin_eq] at hw
          obtain ⟨lv, hlv, hnot⟩ := destroyed_exists_break h
          rw [(window?_info hw).2.1] at hlv
          have hex_y := (extRun_eq_of_not_extendsWith hpre hw hlv hnot).2
          omega
      have hle_x := (window?_info hw).2.2.2.1
      rw [hstop_eq, window?_prefix hpre hle_x, hw]
      exact destroyed_prefix hpre h

/-- S1 下单总触发条件前缀保持（任意段列、无需 `Zigzag`）。 -/
theorem isS1OrderTrigger_prefix_true {xs ys : List (Seg P)} (hpre : xs <+: ys) {i c : Nat}
    (h : isS1OrderTrigger xs i c = true) :
    isS1OrderTrigger ys i c = true := by
  unfold isS1OrderTrigger at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with h1 | h2
  · exact Or.inl (isDownBreakBlock_prefix_true hpre h1)
  · exact Or.inr (isThirdDepBlock_prefix_true hpre h2)

/-! ## 二、现行在线取法的稳定性与前缀单调性 -/

/-- **现行在线取法在末段延伸与任意前缀延长下不重画（`Zigzag`，任意层深）**：
对任意 `zz : Zigzag P`、末段延伸 `ExtendsLastSeg zz.toAltSeq.items xs'`、
任意一般段列延长 `xs' <+: ys` 与任意层深 `k`，
`onlineConfirmedRow k zz.toAltSeq.items <+: walkRow R k ys [] 0`。 -/
theorem onlineConfirmedRow_stable_of_extendsLastSeg (zz : Zigzag P)
    {xs' ys : List (Seg P)}
    (hext : ExtendsLastSeg zz.toAltSeq.items xs') (hpre : xs' <+: ys) (k : Nat) :
    onlineConfirmedRow k zz.toAltSeq.items <+:
      walkRow (carryNineRule CarryNineParams.default) k ys [] 0 := by
  unfold onlineConfirmedRow
  dsimp only
  split
  · exact (zigzag_liveConfirmedRow_stable_of_extendsLastSeg zz hext hpre k).1
  · obtain ⟨zz', hzz'⟩ := zigzag_take zz (zz.toAltSeq.items.length - 1)
    have hdl : zz.toAltSeq.items.dropLast = zz'.toAltSeq.items := by
      rw [List.dropLast_eq_take, hzz']
    have hpre_dl : zz'.toAltSeq.items <+: ys := by
      rw [← hdl]
      exact (extendsLastSeg_dropLast_prefix hext).trans hpre
    rw [hdl]
    exact walkRow_dropLast_prefix_zigzag hpre_dl k [] 0

/-- 辅助引理：任意非空段列满足反身末段延伸 `ExtendsLastSeg xs xs`。 -/
theorem extendsLastSeg_refl {xs : List (Seg P)} (hne : xs ≠ []) :
    ExtendsLastSeg xs xs := by
  refine ⟨xs.dropLast, xs.getLast hne, xs.getLast hne, ?_, ?_, ?_⟩
  · exact (List.dropLast_append_getLast hne).symm
  · exact (List.dropLast_append_getLast hne).symm
  · exact ⟨rfl, rfl, fun _ => le_rfl, fun _ => le_rfl⟩

/-- **现行在线取法在任意前缀延长下不重画（`Zigzag`，任意层深）**：
对任意 `zz : Zigzag P` 与任意一般段列延长 `ys`（`zz.toAltSeq.items <+: ys`），
`onlineConfirmedRow k zz.toAltSeq.items <+: walkRow R k ys [] 0`。 -/
theorem onlineConfirmedRow_prefix_walkRow (zz : Zigzag P) {ys : List (Seg P)}
    (hpre : zz.toAltSeq.items <+: ys) (k : Nat) :
    onlineConfirmedRow k zz.toAltSeq.items <+:
      walkRow (carryNineRule CarryNineParams.default) k ys [] 0 := by
  by_cases hne : zz.toAltSeq.items = []
  · have hempty : onlineConfirmedRow k ([] : List (Seg P)) = [] := by
      unfold onlineConfirmedRow liveConfirmedRow isLiveSafeExtra settledConfirmedRow
      have hsc : settledConfirmedWalk k ([] : List (Seg P)) [] 0 = [] := by
        rw [settledConfirmedWalk]
        have hw : winners (carryNineRule CarryNineParams.default) k ([] : List (Seg P)) [] 0 = [] := by
          simp [winners, BlockRule.ends, carryNineRule, carryScore, carryClass, carrySeed?, firstSeedFrom]
        simp [hw]
      have hwk : walkRow (carryNineRule CarryNineParams.default) k ([] : List (Seg P)) [] 0 = [] := by
        rw [walkRow]
        have hw : winners (carryNineRule CarryNineParams.default) k ([] : List (Seg P)) [] 0 = [] := by
          simp [winners, BlockRule.ends, carryNineRule, carryScore, carryClass, carrySeed?, firstSeedFrom]
        simp [hw]
      have hcf : (carryNineRule CarryNineParams.default).confirmed 0 ([] : List (Seg P)) [] 0 0 = false := by
        simp [carryNineRule, carryScore, carryClass, carrySeed?, firstSeedFrom, atCarryCap]
      simp [hsc, hwk, hcf]
    rw [hne, hempty]
    exact List.nil_prefix
  · exact onlineConfirmedRow_stable_of_extendsLastSeg zz (extendsLastSeg_refl hne) hpre k

/-- **现行在线取法随前缀长度单调前缀增长（`Zigzag`，任意层深）**：
对任意 `zz : Zigzag P`、任意层深 `k` 与 `t₁ ≤ t₂`，
`onlineConfirmedRow k (zz.toAltSeq.items.take t₁) <+: onlineConfirmedRow k (zz.toAltSeq.items.take t₂)`。 -/
theorem onlineConfirmedRow_prefix_mono (zz : Zigzag P) (k : Nat) {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) :
    onlineConfirmedRow k (zz.toAltSeq.items.take t₁) <+:
      onlineConfirmedRow k (zz.toAltSeq.items.take t₂) := by
  set xs := zz.toAltSeq.items
  by_cases hsame : xs.take t₁ = xs.take t₂
  · rw [hsame]
  · have ht1_lt_len : t₁ < xs.length := by
      by_contra hge
      have hge' : xs.length ≤ t₁ := Nat.le_of_not_lt hge
      have h1 : xs.take t₁ = xs := List.take_of_length_le hge'
      have h2 : xs.take t₂ = xs := List.take_of_length_le (by omega)
      exact hsame (h1.trans h2.symm)
    have ht1_lt_t2 : t₁ < t₂ := by
      by_contra hge; exact hsame (by congr 1; omega)
    obtain ⟨z1, hz1⟩ := zigzag_take zz t₁
    obtain ⟨z2, hz2⟩ := zigzag_take zz t₂
    have hpre12 : z1.toAltSeq.items <+: z2.toAltSeq.items := by
      rw [hz1, hz2]
      have : xs.take t₁ = (xs.take t₂).take t₁ := by rw [List.take_take, Nat.min_eq_left hle]
      rw [this]; exact List.take_prefix _ _
    have h1w := onlineConfirmedRow_prefix_walkRow z1 hpre12 k
    have h2w := onlineConfirmedRow_prefix_walkRow z2 (List.prefix_refl _) k
    rw [hz1] at h1w
    rw [hz2] at h1w h2w
    apply prefix_of_prefix_same_len h1w h2w
    -- 只需证长度不减：r1 与 r2 各自单调不减
    have hr1_le : ((walkRow (carryNineRule CarryNineParams.default) k (xs.take t₁).dropLast [] 0).dropLast).length ≤
        ((walkRow (carryNineRule CarryNineParams.default) k (xs.take t₂).dropLast [] 0).dropLast).length := by
      obtain ⟨zd1, hzd1⟩ := zigzag_take zz ((xs.take t₁).length - 1)
      have hdl1 : (xs.take t₁).dropLast = zd1.toAltSeq.items := by
        rw [List.dropLast_eq_take, List.take_take, hzd1]
        congr 1; simp
      have hpre_dl : zd1.toAltSeq.items <+: (xs.take t₂).dropLast := by
        rw [← hdl1, List.dropLast_eq_take, List.dropLast_eq_take, List.take_take, List.take_take]
        have heq : xs.take (min ((xs.take t₁).length - 1) t₁) =
            (xs.take (min ((xs.take t₂).length - 1) t₂)).take (min ((xs.take t₁).length - 1) t₁) := by
          rw [List.take_take]; congr 1; simp; omega
        rw [heq]; exact List.take_prefix _ _
      have hml := walkRow_length_mono_zigzag hpre_dl k [] 0
      rw [← hdl1] at hml
      simp only [List.length_dropLast]
      omega
    have hr2_le : (liveConfirmedRow k (xs.take t₁)).length ≤ (liveConfirmedRow k (xs.take t₂)).length := by
      have hpre_t1_dl2 : xs.take t₁ <+: (xs.take t₂).dropLast := by
        rw [List.dropLast_eq_take, List.take_take]
        have hle' : t₁ ≤ min ((xs.take t₂).length - 1) t₂ := by
          simp only [List.length_take]; omega
        have heq : xs.take t₁ = (xs.take (min ((xs.take t₂).length - 1) t₂)).take t₁ := by
          rw [List.take_take, Nat.min_eq_left hle']
        rw [heq]; exact List.take_prefix _ _
      have h1 := liveConfirmedRow_prefix_settledConfirmedRow k (xs.take t₁)
      have h2 := (settledConfirmedRow_stable k hpre_t1_dl2).2
      have h3 := settledConfirmedRow_dropLast_prefix_liveConfirmedRow k (xs.take t₂)
      exact (h1.trans (h2.trans h3)).length_le
    dsimp only [xs] at hr1_le hr2_le
    unfold onlineConfirmedRow
    dsimp only
    split <;> split <;> omega

/-! ## 三、S1 (a) 回测规则无前视性与主线 `PrefixObservable` -/

/-- **S1 (a) 有限前缀决定性（无前视）**：
对任意两条段列 `xs ys`（无需 `Zigzag`），只要前 `t` 段相同（`xs.take t = ys.take t`），
时刻 `t` 的下单列表 `onlineOrdersAt k xs t` 与触发标志 `onlineOrderTriggeredAt k xs t` 逐项相等。 -/
theorem onlineOrdersAt_take_eq (k t : Nat) {xs ys : List (Seg P)}
    (h : xs.take t = ys.take t) :
    onlineOrdersAt k xs t = onlineOrdersAt k ys t ∧
      onlineOrderTriggeredAt k xs t = onlineOrderTriggeredAt k ys t := by
  have hord : onlineOrdersAt k xs t = onlineOrdersAt k ys t := by
    cases t with
    | zero => simp [onlineOrdersAt, onlineNewBlocksAt]
    | succ t' =>
      have ht' : xs.take t' = ys.take t' := by
        have h1 : xs.take t' = (xs.take (t' + 1)).take t' := by rw [List.take_take]; simp
        have h2 : ys.take t' = (ys.take (t' + 1)).take t' := by rw [List.take_take]; simp
        rw [h1, h, ← h2]
      simp only [onlineOrdersAt, onlineNewBlocksAt, h, ht']
  exact ⟨hord, by unfold onlineOrderTriggeredAt; rw [hord]⟩

/-- **S1 (a) 仅依赖自身前 `t` 段推论**：`onlineOrdersAt k xs t = onlineOrdersAt k (xs.take t) t`。 -/
theorem onlineOrdersAt_eq_self_take (k t : Nat) (xs : List (Seg P)) :
    onlineOrdersAt k xs t = onlineOrdersAt k (xs.take t) t :=
  (onlineOrdersAt_take_eq k t (by rw [List.take_take, Nat.min_self])).1

/-- **S1 (a) 主线 `PrefixObservable` 形式（固定时刻 `t`，任意前缀抽取器）**：
对任意把有限价格历史转为段列的抽取器 `extract`，
固定时刻 `t` 处「S1 交易规则触发下单」这一无限路径性质满足主线 `Chan.Defs.Limits.PrefixObservable`。 -/
theorem onlineOrderTriggeredAt_prefixObservable_of_extract (k t m : Nat)
    (extract : Chan.Defs.Path.History P → List (Seg P)) :
    PrefixObservable (fun x : InfPath P =>
      onlineOrderTriggeredAt k (extract (prefixOf x m)) t = true) := by
  intro x hx
  refine ⟨m, fun y hy => ?_⟩
  dsimp only
  rw [hy]
  exact hx

/-- **S1 (a) 主线 `PrefixObservable` 实例（用主线自然数折线抽取器 `prices`）**：
前 `t + 1` 个价格构成前 `t` 段，因此时刻 `t` 下单事件以 `n = t + 1` 见证 `PrefixObservable`；
存在某时刻 `t` 触发下单同样是 `PrefixObservable`。 -/
theorem onlineOrderTriggeredAt_prices_prefixObservable (k t : Nat) :
    PrefixObservable (fun x : InfPath Nat =>
      onlineOrderTriggeredAt k (prices (prefixOf x (t + 1))) t = true) :=
  onlineOrderTriggeredAt_prefixObservable_of_extract k t (t + 1) prices

theorem exists_onlineOrderTriggered_prices_prefixObservable (k : Nat) :
    PrefixObservable (fun x : InfPath Nat =>
      ∃ t, onlineOrderTriggeredAt k (prices (prefixOf x (t + 1))) t = true) := by
  intro x ⟨t, ht⟩
  refine ⟨t + 1, fun y hy => ⟨t, ?_⟩⟩
  rw [hy]
  exact ht

/-! ## 四、S1 (b) 下单依据切点不重画且块型不变 -/

/-- **S1 (b) 主定理（任意 `Zigzag P`、任意层深 `k`、任意一般段列延长 `ys`）**：
设在前缀长 `t` 上，S1 只读前缀规则依据块 `(i, c)` 下单（`(i, c) ∈ onlineOrdersAt k zz.toAltSeq.items t`）。
则对任意一般段列延长 `ys`（`zz.toAltSeq.items <+: ys`）：
1. `(i, c)` 仍在 `ys` 的规范行块列表 `rowBlocks (walkRow R k ys [] 0)` 中
   （从而切点 `c ∈ walkRow R k ys [] 0` 且块首 `i` 不变）；
2. 该块的分类 `carryClass` 在 `ys` 上与下单时刻前缀 `zz.toAltSeq.items.take t` 完全相同（块型不变）；
3. 下单触发条件 `isS1OrderTrigger` 在 `ys` 上仍为真。 -/
theorem onlineOrdersAt_no_repaint (zz : Zigzag P) {ys : List (Seg P)}
    (hpre : zz.toAltSeq.items <+: ys) (k t : Nat) {i c : Nat}
    (hord : (i, c) ∈ onlineOrdersAt k zz.toAltSeq.items t) :
    (i, c) ∈ rowBlocks (walkRow (carryNineRule CarryNineParams.default) k ys [] 0) ∧
      c ∈ walkRow (carryNineRule CarryNineParams.default) k ys [] 0 ∧
      carryClass CarryNineParams.default ys [] i c =
        carryClass CarryNineParams.default (zz.toAltSeq.items.take t) [] i c ∧
      isS1OrderTrigger ys i c = true := by
  unfold onlineOrdersAt at hord
  rw [List.mem_filter] at hord
  obtain ⟨hnew, htrig⟩ := hord
  have hmem_onl : (i, c) ∈ rowBlocks (onlineConfirmedRow k (zz.toAltSeq.items.take t)) := by
    cases t with
    | zero => simp [onlineNewBlocksAt] at hnew
    | succ t' =>
      unfold onlineNewBlocksAt at hnew
      exact List.mem_of_mem_drop hnew
  obtain ⟨zt, hzt⟩ := zigzag_take zz t
  have hpre_t_xs : zt.toAltSeq.items <+: zz.toAltSeq.items := by
    rw [hzt]; exact List.take_prefix t _
  have hpre_t_ys : zt.toAltSeq.items <+: ys := hpre_t_xs.trans hpre
  have honl_pre_t : onlineConfirmedRow k (zz.toAltSeq.items.take t) <+:
      walkRow (carryNineRule CarryNineParams.default) k (zz.toAltSeq.items.take t) [] 0 := by
    rw [← hzt]
    exact onlineConfirmedRow_prefix_walkRow zt (List.prefix_refl _) k
  have honl_pre_ys : onlineConfirmedRow k (zz.toAltSeq.items.take t) <+:
      walkRow (carryNineRule CarryNineParams.default) k ys [] 0 := by
    rw [← hzt]
    exact onlineConfirmedRow_prefix_walkRow zt hpre_t_ys k
  have hblk_ys : (i, c) ∈ rowBlocks (walkRow (carryNineRule CarryNineParams.default) k ys [] 0) :=
    rowBlocks_prefix_subset honl_pre_ys (i, c) hmem_onl
  have hblk_t : (i, c) ∈ rowBlocks (walkRow (carryNineRule CarryNineParams.default) k
      (zz.toAltSeq.items.take t) [] 0) :=
    rowBlocks_prefix_subset honl_pre_t (i, c) hmem_onl
  obtain ⟨past, hwin_t⟩ := mem_rowBlocks_winners carry_det hblk_t
  obtain ⟨sc, hmem_ends⟩ := winner_mem _ k (zz.toAltSeq.items.take t) hwin_t
  obtain ⟨_, _, hrank⟩ := mem_ends _ k (zz.toAltSeq.items.take t) hmem_ends
  have hrank0 : carryScore CarryNineParams.default (zz.toAltSeq.items.take t) [] i c = some sc := by
    simpa [carryNineRule, carryScore_past_indep CarryNineParams.default _ past [] i c] using hrank
  obtain ⟨cls, hcls_t⟩ : ∃ cls, carryClass CarryNineParams.default (zz.toAltSeq.items.take t) [] i c = some cls := by
    unfold carryScore at hrank0
    cases hc : carryClass CarryNineParams.default (zz.toAltSeq.items.take t) [] i c with
    | none => rw [hc] at hrank0; cases hrank0
    | some v => exact ⟨v, rfl⟩
  have hcls_ys : carryClass CarryNineParams.default ys [] i c = some cls := by
    rw [← hzt] at hcls_t
    exact carryClass_prefix_eq_of_isSome hpre_t_ys hcls_t
  refine ⟨hblk_ys, mem_rowBlocks_mem_row hblk_ys, ?_, ?_⟩
  · rw [hcls_ys, hcls_t]
  · rw [← hzt] at htrig
    exact isS1OrderTrigger_prefix_true hpre_t_ys htrig

/-- **S1 (b) 实盘末段延伸推论**：
若在前缀 `xs` 上触发下单（`t = xs.length`），即便末段仍在沿方向推远（`ExtendsLastSeg xs xs'`）
且随后任意延长（`xs' <+: ys`），所依据的切点 `(i, c)` 仍在 `walkRow R k ys [] 0` 中、不重画。 -/
theorem onlineOrdersAt_no_repaint_extendsLastSeg (zz : Zigzag P)
    {xs' ys : List (Seg P)}
    (hext : ExtendsLastSeg zz.toAltSeq.items xs') (hpre : xs' <+: ys) (k : Nat)
    {i c : Nat}
    (hord : (i, c) ∈ onlineOrdersAt k zz.toAltSeq.items zz.toAltSeq.items.length) :
    (i, c) ∈ rowBlocks (walkRow (carryNineRule CarryNineParams.default) k ys [] 0) ∧
      c ∈ walkRow (carryNineRule CarryNineParams.default) k ys [] 0 := by
  unfold onlineOrdersAt at hord
  rw [List.mem_filter] at hord
  have hnew := hord.1
  have hmem_onl : (i, c) ∈ rowBlocks (onlineConfirmedRow k zz.toAltSeq.items) := by
    cases hlen : zz.toAltSeq.items.length with
    | zero => rw [hlen] at hnew; simp [onlineNewBlocksAt] at hnew
    | succ t' =>
      rw [hlen] at hnew
      simp only [onlineNewBlocksAt] at hnew
      have htake : zz.toAltSeq.items.take (t' + 1) = zz.toAltSeq.items :=
        List.take_of_length_le (by omega)
      rw [htake] at hnew
      exact List.mem_of_mem_drop hnew
  have hpre_ys := onlineConfirmedRow_stable_of_extendsLastSeg zz hext hpre k
  have hblk_ys := rowBlocks_prefix_subset hpre_ys (i, c) hmem_onl
  exact ⟨hblk_ys, mem_rowBlocks_mem_row hblk_ys⟩

end

end ChanLab.Tower
