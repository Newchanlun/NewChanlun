module

public import Chan.Defs.Signal.Points
public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Level.Canonical
public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.NoCap
public import Chan.Defs.Level.SameLevel
public import ChanLab.Proved.Tower.Evaluator
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.CanonicalTowerBase
import Chan.Proofs.CanonicalTowerExistence

/-!
# 信号求值入口：单层账本认证器、规范塔分解构造器与幅度力度代理

本模块把主线的阶段与买卖点定义（`StageLedger`、`Decomposition`、`ofTowerStage?`、`phaseAt`、
`firstPoint`、`secondStrength?`、`thirdPoint`、`oscillationPoint` 等）接入研究库，提供：

1. **两种块内/尾部中枢口径（`CenterPolicy`）**：
   - `.maxExt`（默认主口径）：从区间内最早可成核点起沿固定核取最大连续延伸窗口 `min hi (s + extRun xs s)`，
     再从该窗口右端起贪心覆盖剩余可成核位置。与 `carryNineRule`、`noCapRule` 实际检查的延伸中枢一致，
     在途径二双枢扩张块内可同时登记前枢与后枢，且在任意段列上恒满足 `Finished.accounted`。
   - `.minSeed`（替代口径）：每次在最早可成核点只登记三段最小核 `[s, s + 3)`，再从 `s + 3` 起贪心覆盖。
     同样恒满足 `Finished.accounted`，用于对照建模口径对阶段与信号的影响。

2. **单层认证器 `certifyStage` 与深度 0 / 深度 1 分解入口**：
   - `certifyStage pol r depth origin xs marks`：仅在边界处校验 `origin ≤ xs.length`、`validMarks`、
     `legal`，其余块与中枢证书由静态证明直接填入，兼具总成功与高效求值特性。
   - `decompAtDepth0? pol r origin xs`：取规范行 `0 :: walkRow r 0 xs [] 0`，得到深度 0 的 `Decomposition P`。
   - `canonicalTower? r dir base` 与 `decompAtDepth? pol r dir depth origin base` / `decompAtDepth1?`：
     直接构造主线 `LevelTower r dir base`，再调用主线 `Decomposition.ofTowerStage?` 提取深度 0、深度 1
     及任意层的 `Decomposition P`。
   - `Decomposition.withOrigin?`：在同一份已完成认证的分解上 O(1) 切换观察起点 `origin`。
   - `origin` 取法：全局扫描默认取 `origin = 0`；聚焦检验某切点 `cut` 处的一买、二买与后续新走势时取 `origin = cut`。

3. **幅度力度代理（`ampStrengthNat`、`ampStrengthInt`）**：
   以单段端点差绝对值 `|exit - entry|` 为代理，比较传入的单个连接段 `i` 与离开段 `j`。
   与主线 `divJudge` 的口径差异：不合并两枢间全部连接段为整窗 `b`，不合并末枢后全部段为整窗 `c`，
   也不内含 `MakesNewExtreme` 与原始价格序列 `h : List ℚ`。
-/

namespace ChanLab.Signal

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Chan.Proofs.CanonicalTower ChanLab.Tower

universe u

@[expose] public section

/-- 账本登记块内及尾部中枢的口径。 -/
inductive CenterPolicy where
  /-- 最大连续延伸口径（主口径）：从最早成核点起沿固定核延伸至脱核或块尾。 -/
  | maxExt
  /-- 最小三段核口径（替代口径）：每个中枢只取三段成核窗口 `[s, s + 3)`。 -/
  | minSeed
  deriving DecidableEq

/-- 在 `[pos, hi)` 内寻找最早满足 `s + 3 ≤ hi` 且 `CanSeedCenter xs s = true` 的成核点。 -/
def firstSeedIn {P : Type u} [LinearOrder P] (xs : List (Seg P)) (pos hi : Nat) : Option Nat :=
  if pos + 3 ≤ hi then
    ((List.range (hi - 2 - pos)).map (pos + ·)).find? (fun s => CanSeedCenter xs s)
  else none

/-- 计算单个中枢按口径 `pol` 截取后的右开边界。 -/
def centerStop {P : Type u} [LinearOrder P] (pol : CenterPolicy) (xs : List (Seg P))
    (s hi : Nat) : Nat :=
  match pol with
  | .maxExt => min hi (s + extRun xs s)
  | .minSeed => s + 3

/-- 按所选口径在 `[pos, hi)` 内贪心构造时间不交、覆盖全部可成核点的中枢列。 -/
def greedyCenters {P : Type u} [LinearOrder P] (pol : CenterPolicy) (xs : List (Seg P))
    (pos hi : Nat) : List (Center P) :=
  match _h : firstSeedIn xs pos hi with
  | none => []
  | some s =>
    let stop := centerStop pol xs s hi
    match Center.window? xs s stop with
    | none => []
    | some z =>
      if _hlt : pos < stop then
        z :: greedyCenters pol xs stop hi
      else []
termination_by hi - pos
decreasing_by
  have hmem : s ∈ (List.range (hi - 2 - pos)).map (pos + ·) := by
    unfold firstSeedIn at _h
    split at _h
    · exact (List.find?_eq_some_iff_append.mp _h).2 |> fun ⟨_, _, h1, _⟩ => by
        rw [h1]; simp
    · cases _h
  simp only [List.mem_map, List.mem_range] at hmem
  rcases hmem with ⟨k, hk, rfl⟩
  omega

/-- 在已有分解上仅切换观察起点 `origin`（保持步表、切点、完成块与中枢账本不变）。 -/
def withOrigin? {P : Type u} [LinearOrder P] (d : Decomposition P) (origin : Nat) :
    Option (Decomposition P) :=
  if hOrg : origin ≤ d.steps.length then
    some { d with ledger := { d.ledger with origin := origin, originBounded := hOrg } }
  else none

/-- `Nat` 价格下的段幅度代理：终点与起点之差的绝对值。 -/
def segAmpNat (s : Seg Nat) : Nat :=
  if s.entry ≤ s.exit then s.exit - s.entry else s.entry - s.exit

/-- `Int` 价格下的段幅度代理：终点与起点之差的绝对值。 -/
def segAmpInt (s : Seg Int) : Nat :=
  (s.exit - s.entry).natAbs

/-- `Nat` 价格上的幅度代理力度判据（`StrengthJudge Nat`）：
比较传入的连接段 `i` 与离开段 `j`，离开段幅度严格小于连接段幅度时判为力度衰减。 -/
def ampStrengthNat : StrengthJudge Nat :=
  fun d _z i j =>
    match d.steps[i]?, d.steps[j]? with
    | some comp, some leave => decide (segAmpNat leave < segAmpNat comp)
    | _, _ => false

/-- `Int` 价格上的幅度代理力度判据（`StrengthJudge Int`）：
比较传入的连接段 `i` 与离开段 `j`，离开段幅度严格小于连接段幅度时判为力度衰减。 -/
def ampStrengthInt : StrengthJudge Int :=
  fun d _z i j =>
    match d.steps[i]?, d.steps[j]? with
    | some comp, some leave => decide (segAmpInt leave < segAmpInt comp)
    | _, _ => false

end

/-! ## 贪心中枢与账本证书构造引理 -/

public theorem mem_takeWhile_true {α : Type u} {p : α → Bool} :
    ∀ {l : List α} {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, hx => nomatch hx
  | a :: t, x, hx => by
    unfold List.takeWhile at hx
    cases hp : p a with
    | false => simp [hp] at hx
    | true =>
      simp only [hp, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact hp
      · exact mem_takeWhile_true hx'

public theorem win_fields_exact {P : Type u} [LinearOrder P] {xs : List (Seg P)} {s j : Nat}
    {z : Center P} (h : Center.window? xs s j = some z) :
    z.start = s ∧ z.stop = j ∧ xs.extract s j = z.cover ∧ s + 3 ≤ j ∧ j ≤ xs.length := by
  unfold Center.window? at h
  split at h
  · contradiction
  · rename_i hle
    have hjle : j ≤ xs.length := by omega
    cases hex : xs.extract s j with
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
          · rename_i hseed
            split at h
            · rename_i hext
              simp only [Option.some.injEq] at h
              subst h
              have hlen : (a :: b :: c :: tail).length = j - s := by
                rw [← hex]; simp [List.extract]; omega
              have hs3 : s + 3 ≤ j := by
                simp only [List.length_cons] at hlen; omega
              have hstop : (⟨s, a, b, c, tail, hseed, hext⟩ : Center P).stop = j := by
                simp only [Center.stop, Center.cover]
                omega
              exact ⟨rfl, hstop, rfl, hs3, hjle⟩
            · contradiction
          · contradiction

public theorem firstSeedIn_none_iff {P : Type u} [LinearOrder P] (xs : List (Seg P))
    (pos hi : Nat) :
    firstSeedIn xs pos hi = none →
      ∀ i, pos ≤ i → i + 3 ≤ hi → CanSeedCenter xs i = false := by
  intro h i hpi hi3
  unfold firstSeedIn at h
  have hpos3 : pos + 3 ≤ hi := by omega
  simp only [hpos3, ↓reduceIte] at h
  have hall := List.find?_eq_none.mp h
  have hmem : i ∈ (List.range (hi - 2 - pos)).map (pos + ·) := by
    rw [List.mem_map]
    exact ⟨i - pos, List.mem_range.mpr (by omega), by omega⟩
  have hnt := hall i hmem
  cases hc : CanSeedCenter xs i with
  | false => rfl
  | true => exact absurd hc hnt

public theorem firstSeedIn_some_info {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    {pos hi s : Nat} (h : firstSeedIn xs pos hi = some s) :
    pos ≤ s ∧ s + 3 ≤ hi ∧ CanSeedCenter xs s = true ∧
      ∀ i, pos ≤ i → i < s → CanSeedCenter xs i = false := by
  unfold firstSeedIn at h
  split at h
  · rename_i hpos3
    obtain ⟨hcs, l1, l2, hsplit, hbefore⟩ := List.find?_eq_some_iff_append.mp h
    have hmem : s ∈ (List.range (hi - 2 - pos)).map (pos + ·) := by
      rw [hsplit]; simp
    simp only [List.mem_map, List.mem_range] at hmem
    rcases hmem with ⟨k, hk, rfl⟩
    refine ⟨by omega, by omega, hcs, ?_⟩
    intro i hpi hilt
    have hlen1 : l1.length = k := by
      have hget := congrArg (fun l => l[l1.length]?) hsplit
      simp only [List.getElem?_append_right (le_refl l1.length), Nat.sub_self,
        List.getElem?_cons_zero] at hget
      have hltl : l1.length < hi - 2 - pos := by
        have hlen := congrArg List.length hsplit
        simp at hlen
        omega
      rw [List.getElem?_eq_getElem (by simp; exact hltl)] at hget
      simp only [List.getElem_map, List.getElem_range, Option.some.injEq] at hget
      omega
    have hi_in : i ∈ l1 := by
      have hlti : i - pos < l1.length := by omega
      have hget := congrArg (fun l => l[i - pos]?) hsplit
      rw [List.getElem?_append_left hlti] at hget
      have hgetL : ((List.range (hi - 2 - pos)).map (pos + ·))[i - pos]? = some i := by
        rw [List.getElem?_eq_getElem (by simp; omega)]
        simp; omega
      rw [hgetL] at hget
      have hge := (List.getElem?_eq_some_iff.mp hget.symm).2
      rw [← hge]
      exact List.getElem_mem hlti
    have hnt := hbefore i hi_in
    cases hc : CanSeedCenter xs i with
    | false => rfl
    | true => rw [hc] at hnt; cases hnt
  · cases h

public theorem window?_of_extRun_range {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    {s stop : Nat} (hcs : CanSeedCenter xs s = true)
    (h3 : s + 3 ≤ stop) (hExt : stop ≤ s + extRun xs s) (hLen : stop ≤ xs.length) :
    (Center.window? xs s stop).isSome = true := by
  have h1 := Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 xs s
  obtain ⟨z3, hz3⟩ := Option.isSome_iff_exists.mp (h1.mp hcs)
  have _hz3f := win_fields_exact hz3
  unfold Center.window?
  simp only [show ¬ (stop > xs.length) by omega, ↓reduceIte]
  unfold extRun at hExt
  cases hdrop : xs.drop s with
  | nil => simp [hdrop] at hExt; omega
  | cons a t1 =>
    cases t1 with
    | nil => simp [hdrop] at hExt; omega
    | cons b t2 =>
      cases t2 with
      | nil => simp [hdrop] at hExt; omega
      | cons c tail =>
        simp only [hdrop] at hExt
        split at hExt
        · rename_i hseed
          have hex : xs.extract s stop = a :: b :: c :: tail.take (stop - s - 3) := by
            have htk : xs.extract s stop = (xs.drop s).take (stop - s) := by
              simp [List.extract]
            rw [htk, hdrop]
            have hsub : stop - s = (stop - s - 3) + 3 := by omega
            rw [hsub]
            simp [List.take_succ_cons]
          rw [hex]
          simp only [hseed, ↓reduceDIte]
          have hov : ∀ x ∈ tail.take (stop - s - 3),
              overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ : Bar P) x.range := by
            intro x hx
            have hk_le : stop - s - 3 ≤ (tail.takeWhile (fun seg =>
                decide (overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ : Bar P) seg.range))).length := by
              omega
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hx
            have hidx_tw : idx < (tail.takeWhile (fun seg =>
                decide (overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ : Bar P) seg.range))).length := by
              simp only [List.length_take] at hidx
              omega
            have hmem_tw : (tail.takeWhile (fun seg =>
                decide (overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ : Bar P) seg.range)))[idx]'hidx_tw ∈
                tail.takeWhile (fun seg =>
                  decide (overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ : Bar P) seg.range)) :=
              List.getElem_mem hidx_tw
            have hpref : tail.takeWhile (fun seg =>
                decide (overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ : Bar P) seg.range)) <+: tail :=
              List.takeWhile_prefix _
            have hEq : (tail.takeWhile (fun seg =>
                decide (overlaps (⟨(seedBounds a b c).1, (seedBounds a b c).2, hseed⟩ : Bar P) seg.range)))[idx]'hidx_tw = x := by
              rw [← hget, List.getElem_take]
              exact hpref.getElem hidx_tw
            rw [hEq] at hmem_tw
            exact of_decide_eq_true (mem_takeWhile_true (α := Seg P) hmem_tw)
          rw [dite_eq_left hov]
          rfl
        · omega

public section

/-- 贪心中枢规格定理：在两种中枢口径 `.maxExt` 与 `.minSeed` 下，对任意段列与任意合法区间 `[pos, hi)`，
`greedyCenters` 产出的中枢均落入区间、按时间不交、与段列提取一致且覆盖区间内一切可成核位置。 -/
theorem greedyCenters_spec {P : Type u} [LinearOrder P] (pol : CenterPolicy)
    (xs : List (Seg P)) (pos hi : Nat) (hhi : hi ≤ xs.length) :
    (∀ z ∈ greedyCenters pol xs pos hi, pos ≤ z.start ∧ z.stop ≤ hi ∧ xs.extract z.start z.stop = z.cover) ∧
    (greedyCenters pol xs pos hi).Pairwise (fun u v => u.stop ≤ v.start) ∧
    (∀ i, pos ≤ i → i + 3 ≤ hi → CanSeedCenter xs i = true →
      (greedyCenters pol xs pos hi).any (fun z => decide (i < z.stop ∧ z.start < i + 3)) = true) := by
  rw [greedyCenters]
  cases hfs : firstSeedIn xs pos hi with
  | none =>
    simp only [List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, true_and]
    intro i hpi hi3 hcs
    have hf := firstSeedIn_none_iff xs pos hi hfs i hpi hi3
    rw [hcs] at hf; cases hf
  | some s =>
    have hinfo := firstSeedIn_some_info hfs
    have hext3 : 3 ≤ extRun xs s := by
      have hw3 := (Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 xs s).mp hinfo.2.2.1
      obtain ⟨z3, hz3⟩ := Option.isSome_iff_exists.mp hw3
      have hz3f := win_fields_exact hz3
      unfold extRun
      cases hdrop : xs.drop s with
      | nil =>
        have : (xs.extract s (s + 3)).length = 0 := by simp [List.extract, hdrop]
        rw [hz3f.2.2.1] at this; simp [Center.cover] at this
      | cons a t1 =>
        cases t1 with
        | nil =>
          have : (xs.extract s (s + 3)).length ≤ 1 := by simp [List.extract, hdrop]
          rw [hz3f.2.2.1] at this; simp [Center.cover] at this
        | cons b t2 =>
          cases t2 with
          | nil =>
            have : (xs.extract s (s + 3)).length ≤ 2 := by simp [List.extract, hdrop]
            rw [hz3f.2.2.1] at this; simp [Center.cover] at this
          | cons c tail =>
            have hex3 : xs.extract s (s + 3) = [a, b, c] := by
              simp [List.extract, hdrop]
            rw [hex3] at hz3f
            have hsd : (seedBounds a b c).1 ≤ (seedBounds a b c).2 := by
              have habc := hz3f.2.2.1
              simp only [Center.cover, List.cons.injEq] at habc
              rcases habc with ⟨rfl, rfl, rfl, _⟩
              exact z3.seed
            simp [hsd]
    have hstop_ge : s + 3 ≤ centerStop pol xs s hi := by
      cases pol <;> simp only [centerStop] <;> omega
    have hstop_le_hi : centerStop pol xs s hi ≤ hi := by
      cases pol <;> simp only [centerStop] <;> omega
    have hstop_le_ext : centerStop pol xs s hi ≤ s + extRun xs s := by
      cases pol <;> simp only [centerStop] <;> omega
    have hwin_some : (Center.window? xs s (centerStop pol xs s hi)).isSome = true :=
      window?_of_extRun_range hinfo.2.2.1 hstop_ge hstop_le_ext (by omega)
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hwin_some
    have hzf := win_fields_exact hz
    have hpos_lt : pos < centerStop pol xs s hi := by omega
    have hstep :
        (match Center.window? xs s (centerStop pol xs s hi) with
         | none => []
         | some z => if _hlt : pos < centerStop pol xs s hi then z :: greedyCenters pol xs (centerStop pol xs s hi) hi else []) =
        z :: greedyCenters pol xs (centerStop pol xs s hi) hi := by
      rw [hz]; exact dite_eq_left hpos_lt
    dsimp only
    rw [hstep]
    have _hdec : hi - centerStop pol xs s hi < hi - pos := by omega
    obtain ⟨ihIn, ihOrd, ihAcc⟩ := greedyCenters_spec pol xs (centerStop pol xs s hi) hi hhi
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact ⟨by omega, by omega, by rw [hzf.1, hzf.2.1]; exact hzf.2.2.1⟩
      · have hwi := ihIn w hw'
        exact ⟨by omega, hwi.2.1, hwi.2.2⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, ihOrd⟩
      intro w hw
      have hwi := ihIn w hw
      omega
    · intro i hpi hi3 hcs
      by_cases hlt : i < centerStop pol xs s hi
      · rw [List.any_cons, Bool.or_eq_true]
        left
        have hsle : s ≤ i := by
          by_contra hgt
          have hf := hinfo.2.2.2 i hpi (by omega)
          rw [hcs] at hf; cases hf
        simp only [decide_eq_true_eq]
        omega
      · rw [List.any_cons, Bool.or_eq_true]
        right
        exact ihAcc i (by omega) hi3 hcs
termination_by hi - pos

end

public theorem isChain_lt_trans {l : List Nat} (h : l.IsChain (· < ·)) :
    l.Pairwise (· < ·) :=
  List.isChain_iff_pairwise.mp h

public theorem mem_lt_or_ge_of_pair {marks : List Nat} (hch : marks.IsChain (· < ·))
    {a b : Nat} (hab : (a, b) ∈ marks.zip marks.tail) {j : Nat} (hj : j ∈ marks) :
    j ≤ a ∨ b ≤ j := by
  have hpw := isChain_lt_trans hch
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hab
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hj
  have hk1 : k < marks.length := by
    simp only [List.length_zip, List.length_tail] at hk; omega
  have hk2 : k + 1 < marks.length := by
    simp only [List.length_zip, List.length_tail] at hk; omega
  have ha : marks[k]'hk1 = a := by
    have := congrArg Prod.fst hget
    simpa [List.getElem_zip] using this
  have hb : marks[k + 1]'hk2 = b := by
    have := congrArg Prod.snd hget
    simpa [List.getElem_zip, List.getElem_tail] using this
  by_cases hmk : m ≤ k
  · left
    rw [← ha]
    rcases Nat.lt_or_eq_of_le hmk with hlt | rfl
    · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hpw m k hm hk1 hlt)
    · exact le_rfl
  · right
    rw [← hb]
    have hle : k + 1 ≤ m := by omega
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hpw (k + 1) m hk2 hm hlt)
    · exact le_rfl

public theorem mem_le_getLast {marks : List Nat} (hne : marks ≠ []) (hch : marks.IsChain (· < ·))
    {j : Nat} (hj : j ∈ marks) : j ≤ marks.getLast hne := by
  have hpw := isChain_lt_trans hch
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hj
  rw [List.getLast_eq_getElem]
  have hlen : marks.length - 1 < marks.length := by
    cases marks with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  rcases Nat.lt_or_eq_of_le (show m ≤ marks.length - 1 by omega) with hlt | heq
  · exact Nat.le_of_lt (List.pairwise_iff_getElem.mp hpw m (marks.length - 1) hm hlen hlt)
  · simp [heq]

public theorem zip_tail_le_getLast {marks : List Nat} (hne : marks ≠ [])
    (hch : marks.IsChain (· < ·)) {a b : Nat} (hab : (a, b) ∈ marks.zip marks.tail) :
    b ≤ marks.getLast hne := by
  have hb : b ∈ marks := List.mem_of_mem_tail (List.of_mem_zip hab).2
  exact mem_le_getLast hne hch hb

public theorem blocks_pairwise_of_isChain {P : Type u} [LinearOrder P] {xs : List (Seg P)} :
    ∀ (blocks : List (Finished xs)),
      blocks.IsChain (fun b1 b2 => b1.stop ≤ b2.first) →
      blocks.Pairwise (fun x y => x.stop ≤ y.first)
  | [], _ => List.Pairwise.nil
  | [b], _ => List.pairwise_singleton _ _
  | b :: c :: cs, hch => by
    obtain ⟨hbc, hrest⟩ := List.isChain_cons_cons.mp hch
    have ih := blocks_pairwise_of_isChain (c :: cs) hrest
    rw [List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hbc
    · have hcy := (List.pairwise_cons.mp ih).1 y hy'
      have hcf := c.bounded.1
      omega

public theorem pairwise_flatMap_centers {P : Type u} [LinearOrder P] {xs : List (Seg P)} :
    ∀ (blocks : List (Finished xs)),
      blocks.IsChain (fun b1 b2 => b1.stop ≤ b2.first) →
      (blocks.flatMap Finished.centers).Pairwise (fun u v => u.stop ≤ v.start)
  | [], _ => List.Pairwise.nil
  | b :: rest, hch => by
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨b.ordered, pairwise_flatMap_centers rest (List.IsChain.tail hch), ?_⟩
    intro u hu v hv
    obtain ⟨b2, hb2, hv2⟩ := List.mem_flatMap.mp hv
    have hbu := b.inside u hu
    have hbv := b2.inside v hv2
    have hpw := blocks_pairwise_of_isChain (b :: rest) hch
    have hle : b.stop ≤ b2.first := (List.pairwise_cons.mp hpw).1 b2 hb2
    omega

public theorem blocks_isChain_of_aligned {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    {blocks : List (Finished xs)} {marks : List Nat}
    (hal : blocks.map (fun b => (b.first, b.stop)) = marks.zip marks.tail) :
    blocks.IsChain (fun b1 b2 => b1.stop ≤ b2.first) := by
  induction blocks generalizing marks with
  | nil => simp
  | cons b1 rest ih =>
    cases rest with
    | nil => simp
    | cons b2 rest2 =>
      cases marks with
      | nil => simp at hal
      | cons m0 ms =>
        cases ms with
        | nil => simp at hal
        | cons m1 ms2 =>
          cases ms2 with
          | nil => simp at hal
          | cons m2 ms3 =>
            simp only [List.map_cons, List.tail_cons, List.zip_cons_cons, List.cons.injEq,
              Prod.mk.injEq] at hal
            rcases hal with ⟨⟨_, h12⟩, ⟨h21, h22⟩, hrest⟩
            apply List.isChain_cons_cons.mpr
            refine ⟨by omega, ih (marks := m1 :: m2 :: ms3) ?_⟩
            simp only [List.map_cons, List.tail_cons, List.zip_cons_cons, List.cons.injEq,
              Prod.mk.injEq]
            exact ⟨⟨h21, h22⟩, hrest⟩

public theorem filter_centers_of_blocks {P : Type u} [LinearOrder P] {xs : List (Seg P)}
    (blocks : List (Finished xs)) (tailCenters : List (Center P))
    (hch : blocks.IsChain (fun b1 b2 => b1.stop ≤ b2.first))
    (htail : ∀ b ∈ blocks, ∀ z ∈ tailCenters, b.stop ≤ z.start) :
    ∀ b ∈ blocks,
      ((blocks.flatMap Finished.centers) ++ tailCenters).filter
        (fun z => decide (b.first ≤ z.start ∧ z.stop ≤ b.stop)) = b.centers := by
  have hpw_blocks := blocks_pairwise_of_isChain blocks hch
  intro b hb
  rw [List.filter_append]
  have htail_nil : tailCenters.filter (fun z => decide (b.first ≤ z.start ∧ z.stop ≤ b.stop)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro z hz
    have hle := htail b hb z hz
    have hsz : z.start + 3 ≤ z.stop := by simp [Center.stop, Center.cover]
    simp only [decide_eq_true_eq, not_and]
    intro _; omega
  rw [htail_nil, List.append_nil]
  have haux : ∀ (bs : List (Finished xs)),
      bs.Pairwise (fun x y => x.stop ≤ y.first) →
      b ∈ bs →
      (bs.flatMap Finished.centers).filter
        (fun z => decide (b.first ≤ z.start ∧ z.stop ≤ b.stop)) = b.centers := by
    intro bs hpw hb_in
    induction bs with
    | nil => cases hb_in
    | cons x rest ih =>
      rw [List.flatMap_cons, List.filter_append]
      obtain ⟨hxrest, hrestpw⟩ := List.pairwise_cons.mp hpw
      rcases List.mem_cons.mp hb_in with rfl | hb_rest
      · have hself : b.centers.filter (fun z => decide (b.first ≤ z.start ∧ z.stop ≤ b.stop)) = b.centers := by
          rw [List.filter_eq_self]
          intro z hz
          have hzi := b.inside z hz
          simp [hzi.1, hzi.2.1]
        have hrest_nil : (rest.flatMap Finished.centers).filter
            (fun z => decide (b.first ≤ z.start ∧ z.stop ≤ b.stop)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz
          obtain ⟨y, hy, hzy⟩ := List.mem_flatMap.mp hz
          have hby := hxrest y hy
          have hzi := y.inside z hzy
          have hsz : z.start + 3 ≤ z.stop := by simp [Center.stop, Center.cover]
          simp only [decide_eq_true_eq, not_and]
          intro _; omega
        rw [hself, hrest_nil, List.append_nil]
      · have hx_nil : x.centers.filter (fun z => decide (b.first ≤ z.start ∧ z.stop ≤ b.stop)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz
          have hxb := hxrest b hb_rest
          have hzi := x.inside z hz
          have hsz : z.start + 3 ≤ z.stop := by simp [Center.stop, Center.cover]
          simp only [decide_eq_true_eq, not_and]
          intro _; omega
        rw [hx_nil, List.nil_append]
        exact ih hrestpw hb_rest
  exact haux blocks hpw_blocks hb

@[expose] public section

/-- 单个完成块的静态认证构造（无运行时重复扫描）。 -/
def mkFinished {P : Type u} [LinearOrder P] (pol : CenterPolicy) (xs : List (Seg P))
    (a b : Nat) (hBnd : a < b ∧ b ≤ xs.length) : Finished xs :=
  let cs := greedyCenters pol xs a b
  have hSpec := greedyCenters_spec pol xs a b hBnd.2
  ⟨a, b, hBnd, cs, hSpec.1, hSpec.2.1, fun i _ h1 h2 h3 => hSpec.2.2 i h1 h2 h3⟩

/-- 将已证合法的 `(a, b)` 对列表批量转为 `Finished xs` 列表。 -/
def mkFinishedList {P : Type u} [LinearOrder P] (pol : CenterPolicy) (xs : List (Seg P)) :
    (ps : List (Nat × Nat)) → (∀ p ∈ ps, p.1 < p.2 ∧ p.2 ≤ xs.length) → List (Finished xs)
  | [], _ => []
  | (a, b) :: rest, hps =>
    mkFinished pol xs a b (hps (a, b) List.mem_cons_self) ::
      mkFinishedList pol xs rest (fun q hq => hps q (List.mem_cons_of_mem _ hq))

end

public theorem mkFinishedList_aligned {P : Type u} [LinearOrder P] (pol : CenterPolicy)
    (xs : List (Seg P)) :
    ∀ (ps : List (Nat × Nat)) (hps : ∀ p ∈ ps, p.1 < p.2 ∧ p.2 ≤ xs.length),
      (mkFinishedList pol xs ps hps).map (fun b => (b.first, b.stop)) = ps
  | [], _ => rfl
  | (_, _) :: rest, hps => by
    simp [mkFinishedList, mkFinished, mkFinishedList_aligned pol xs rest]

public section

/-- 由合法递增有界切点行导出的各块起止对满足严格递增与上界约束。 -/
theorem zip_tail_bounds {xsLen : Nat} {marks : List Nat}
    (hch : marks.IsChain (· < ·)) (hbnd : ∀ j ∈ marks, j ≤ xsLen) :
    ∀ p ∈ marks.zip marks.tail, p.1 < p.2 ∧ p.2 ≤ xsLen := by
  intro p hp
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
  have hk1 : k < marks.length := by simp [List.length_zip, List.length_tail] at hk; omega
  have hk2 : k + 1 < marks.length := by simp [List.length_zip, List.length_tail] at hk; omega
  have hlt : marks[k]'hk1 < marks[k + 1]'hk2 :=
    List.pairwise_iff_getElem.mp (isChain_lt_trans hch) k (k + 1) hk1 hk2 (by omega)
  have hle : marks[k + 1]'hk2 ≤ xsLen := hbnd _ (List.getElem_mem hk2)
  rw [← hget]
  simpa [List.getElem_zip, List.getElem_tail] using ⟨hlt, hle⟩

/-- 静态构造的完成块与尾部中枢自动满足 `StageLedger` 的全部一致性字段（对齐、时间序、实际性、切点尊重与逐块归账）。 -/
theorem mkStageLedger_fields {P : Type u} [LinearOrder P] (pol : CenterPolicy)
    (xs : List (Seg P)) (marks : List Nat)
    (hValid : marks ≠ [] ∧ marks.IsChain (· < ·) ∧ (∀ j ∈ marks, j ≤ xs.length)) :
    let hps := zip_tail_bounds hValid.2.1 hValid.2.2
    let blocks := mkFinishedList pol xs (marks.zip marks.tail) hps
    let tailStart := marks.getLast hValid.1
    let tailCenters := greedyCenters pol xs tailStart xs.length
    let allCenters := (blocks.flatMap Finished.centers) ++ tailCenters
    blocks.map (fun b => (b.first, b.stop)) = marks.zip marks.tail ∧
    allCenters.Pairwise (fun u v => u.stop ≤ v.start) ∧
    (∀ z ∈ allCenters, z.stop ≤ xs.length ∧ xs.extract z.start z.stop = z.cover) ∧
    (∀ z ∈ allCenters, ∀ j ∈ marks, j ≤ z.start ∨ z.stop ≤ j) ∧
    (∀ b ∈ blocks,
      allCenters.filter (fun z => decide (b.first ≤ z.start ∧ z.stop ≤ b.stop)) = b.centers) := by
  intro hps blocks tailStart tailCenters allCenters
  have hal : blocks.map (fun b => (b.first, b.stop)) = marks.zip marks.tail :=
    mkFinishedList_aligned pol xs (marks.zip marks.tail) hps
  have htailSpec := greedyCenters_spec pol xs tailStart xs.length le_rfl
  have hblocksChain := blocks_isChain_of_aligned hal
  have htailAfter : ∀ b ∈ blocks, ∀ z ∈ tailCenters, b.stop ≤ z.start := by
    intro b hb z hz
    have hpair : (b.first, b.stop) ∈ marks.zip marks.tail := by
      rw [← hal]; exact List.mem_map_of_mem hb
    have hbLast := zip_tail_le_getLast hValid.1 hValid.2.1 hpair
    have hzIn := htailSpec.1 z hz
    omega
  refine ⟨hal, ?_, ?_, ?_, filter_centers_of_blocks blocks tailCenters hblocksChain htailAfter⟩
  · rw [List.pairwise_append]
    refine ⟨pairwise_flatMap_centers blocks hblocksChain, htailSpec.2.1, ?_⟩
    intro u hu v hv
    obtain ⟨b, hb, hub⟩ := List.mem_flatMap.mp hu
    have hbu := b.inside u hub
    have hbv := htailAfter b hb v hv
    omega
  · intro z hz
    rcases List.mem_append.mp hz with hbl | htl
    · obtain ⟨b, _, hzb⟩ := List.mem_flatMap.mp hbl
      have hbi := b.inside z hzb
      exact ⟨le_trans hbi.2.1 b.bounded.2, hbi.2.2⟩
    · exact ⟨(htailSpec.1 z htl).2.1, (htailSpec.1 z htl).2.2⟩
  · intro z hz j hj
    rcases List.mem_append.mp hz with hbl | htl
    · obtain ⟨b, hb, hzb⟩ := List.mem_flatMap.mp hbl
      have hpair : (b.first, b.stop) ∈ marks.zip marks.tail := by
        rw [← hal]; exact List.mem_map_of_mem hb
      have hbi := b.inside z hzb
      rcases mem_lt_or_ge_of_pair hValid.2.1 hpair hj with hle | hge
      · left; omega
      · right; omega
    · left
      have hjle := mem_le_getLast hValid.1 hValid.2.1 hj
      have hzle := (htailSpec.1 z htl).1
      omega

end

@[expose] public section

/-- 仅在边界校验 `origin ≤ xs.length`、`validMarks`、`legal`，其余证书字段由静态证明直接填入的 `StageLedger` 认证器。 -/
def certifyStage {P : Type u} [LinearOrder P] (pol : CenterPolicy) (r : BlockRule.{u})
    (depth origin : Nat) (xs : List (Seg P)) (marks : List Nat) :
    Option (StageLedger r depth xs marks) :=
  if hOrg : origin ≤ xs.length then
    if hValid : marks ≠ [] ∧ marks.IsChain (· < ·) ∧ (∀ j ∈ marks, j ≤ xs.length) then
      if hLegal : ∀ p ∈ (marks.zip marks.tail).zipIdx,
          (r.rank depth xs (marks.take p.2).reverse p.1.1 p.1.2).isSome = true then
        let hps := zip_tail_bounds hValid.2.1 hValid.2.2
        let blocks := mkFinishedList pol xs (marks.zip marks.tail) hps
        let tailStart := marks.getLast hValid.1
        let tailCenters := greedyCenters pol xs tailStart xs.length
        let allCenters := (blocks.flatMap Finished.centers) ++ tailCenters
        have hf := mkStageLedger_fields pol xs marks hValid
        some {
          validMarks := hValid
          price := fun i => DirectedEndpoints.fromSeg xs[i.val]
          legal := hLegal
          completed := blocks
          aligned := hf.1
          centers := allCenters
          chronological := hf.2.1
          actual := hf.2.2.1
          respectsCuts := hf.2.2.2.1
          accounts := hf.2.2.2.2
          origin := origin
          originBounded := hOrg
        }
      else none
    else none
  else none

/-- 深度 0 信号分解入口：以规范行 `0 :: walkRow r 0 xs [] 0` 认证 `StageLedger` 并构造主线 `Decomposition P`。 -/
def decompAtDepth0? {P : Type u} [LinearOrder P] (pol : CenterPolicy) (r : BlockRule.{u})
    (origin : Nat) (xs : List (Seg P)) : Option (Decomposition P) :=
  let marks := 0 :: walkRow r 0 xs [] 0
  match certifyStage pol r 0 origin xs marks with
  | none => none
  | some ledger =>
    some ⟨0, r, xs, marks, ledger, fun i => xs[i]?.map Seg.dir, fun _ _ => rfl⟩

/-- 把原始切点行 `row` 检查并封装为 `CutChain n`。 -/
def mkCutChain? (n : Nat) (row : List Nat) : Option (CutChain n) :=
  if h1 : row ≠ [] then
    if h2 : row.IsChain (· < ·) then
      if h3 : ∀ j ∈ row, j ≤ n then
        some ⟨row, h1, h2, h3⟩
      else none
    else none
  else none

/-- 由 `canonicalCuts r dir base` 可计算地构造主线 `LevelTower r dir base`。 -/
def canonicalTower? {P : Type u} [LinearOrder P] (r : BlockRule.{u}) (dir : CoarseDirPolicy)
    (base : AltSeq P) : Option (LevelTower r dir base) :=
  let rawRows := canonicalCuts r dir base
  match rawRows.mapM (mkCutChain? base.items.length) with
  | none => none
  | some rows =>
    if hNest : ∀ p ∈ rows.zip rows.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks then
      if hAnch : ∀ row ∈ rows, row.anchoredZero then
        if hReal : (realize dir (Stage.bottom base) (rows.map CutChain.marks)).isSome = true then
          some ⟨⟨rows, hNest⟩, hAnch, hReal⟩
        else none
      else none
    else none

/-- 经主线 `Decomposition.ofTowerStage?` 从规范塔提取任意深度 `depth` 的 `Decomposition P`。 -/
def decompAtDepth? {P : Type u} [LinearOrder P] (pol : CenterPolicy) (r : BlockRule.{u})
    (dir : CoarseDirPolicy) (depth origin : Nat) (base : AltSeq P) : Option (Decomposition P) :=
  match canonicalTower? r dir base with
  | none => none
  | some t => Decomposition.ofTowerStage? t depth (certifyStage pol r depth origin)

/-- 深度 1 信号分解入口：先构造规范塔，再直接调用主线 `Decomposition.ofTowerStage?` 提取深度 1 分解。 -/
def decompAtDepth1? {P : Type u} [LinearOrder P] (pol : CenterPolicy) (r : BlockRule.{u})
    (dir : CoarseDirPolicy) (origin : Nat) (base : AltSeq P) : Option (Decomposition P) :=
  decompAtDepth? pol r dir 1 origin base

end

public theorem walk_marks_valid {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {k : Nat}
    {xs : List (Seg P)} {past : List Nat} {i : Nat} {tail : List Nat}
    (w : Walk r k xs past i tail) (hi : i ≤ xs.length) :
    (i :: tail).IsChain (· < ·) ∧ (∀ j ∈ i :: tail, j ≤ xs.length) := by
  induction w with
  | @stop p i _ =>
    exact ⟨by simp, fun j hj => by rw [List.mem_singleton.mp hj]; exact hi⟩
  | @step p i j js hw wtail ih =>
    obtain ⟨_, hm⟩ := winner_mem r k xs hw
    obtain ⟨hij, hjlen, _⟩ := mem_ends r k xs hm
    obtain ⟨hch, hle⟩ := ih hjlen
    refine ⟨List.isChain_cons_cons.mpr ⟨hij, hch⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hi
    · exact hle x hx'

public theorem walk_marks_legal_aux {P : Type u} [LinearOrder P] {r : BlockRule.{u}} {k : Nat}
    {xs : List (Seg P)} {past : List Nat} {i : Nat} {tail : List Nat}
    (w : Walk r k xs past i tail) :
    ∀ (pre : List Nat), past = pre.reverse →
      ∀ q ∈ ((pre ++ i :: tail).zip (pre ++ i :: tail).tail).zipIdx,
        pre.length ≤ q.2 →
        (r.rank k xs ((pre ++ i :: tail).take q.2).reverse q.1.1 q.1.2).isSome = true := by
  induction w with
  | @stop p i _ =>
    intro pre _ q hq hge
    exfalso
    obtain ⟨m, hm, hget⟩ := List.mem_iff_getElem.mp hq
    have hm_len : m < ((pre ++ [i]).zip (pre ++ [i]).tail).length := by
      simpa [List.length_zipIdx] using hm
    have hq2 : q.2 = m := by rw [← hget]; simp
    have hlen_zip : ((pre ++ [i]).zip (pre ++ [i]).tail).length = pre.length := by
      simp [List.length_zip, List.length_tail]
    omega
  | @step p i j js hw wtail ih =>
    intro pre hrev q hq hge
    subst hrev
    by_cases heq : q.2 = pre.length
    · obtain ⟨sc, hm⟩ := winner_mem r k xs hw
      obtain ⟨_, _, hrank⟩ := mem_ends r k xs hm
      obtain ⟨m, hmIdx, hget⟩ := List.mem_iff_getElem.mp hq
      have hqm : q.2 = m := by rw [← hget]; simp
      have hm_eq : m = pre.length := by omega
      subst hm_eq
      have hpair : q.1 = (i, j) := by
        rw [← hget]
        simp only [List.getElem_zipIdx, List.getElem_zip, List.getElem_tail]
        have h1 : (pre ++ i :: j :: js)[pre.length]'(by simp) = i := by simp
        have h2 : (pre ++ i :: j :: js)[pre.length + 1]'(by simp) = j := by
          rw [List.getElem_append_right (by omega)]
          simp
        simp [h1, h2]
      have htake : (pre ++ i :: j :: js).take pre.length = pre := by
        simp
      rw [heq, hpair, htake, hrank]
      rfl
    · have hgt : (pre ++ [i]).length ≤ q.2 := by simp; omega
      have hassoc : pre ++ i :: j :: js = (pre ++ [i]) ++ j :: js := by simp
      have hrev' : i :: pre.reverse = (pre ++ [i]).reverse := by simp
      rw [hassoc] at hq ⊢
      exact ih (pre ++ [i]) hrev' q hq hgt

public theorem mapM_mkCutChain_of_rows {n : Nat} (rows : List (CutChain n)) :
    (rows.map CutChain.marks).mapM (mkCutChain? n) = some rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    have h1 : mkCutChain? n row.marks = some row := by
      unfold mkCutChain?
      rw [dite_eq_left row.nonempty, dite_eq_left row.increasing, dite_eq_left row.bounded]
    simp [List.map_cons, List.mapM_cons, h1, ih]

public section

/-- 认证器总成功定理（任意合法切点行）：只要 `origin ≤ xs.length`、切点合法且各块经规则合法化，
`certifyStage` 在 `.maxExt` 与 `.minSeed` 两种中枢口径下均返回 `some`。 -/
theorem certifyStage_isSome_of_valid {P : Type u} [LinearOrder P] (pol : CenterPolicy)
    (r : BlockRule.{u}) (depth origin : Nat) (xs : List (Seg P)) (marks : List Nat)
    (hOrg : origin ≤ xs.length)
    (hValid : marks ≠ [] ∧ marks.IsChain (· < ·) ∧ (∀ j ∈ marks, j ≤ xs.length))
    (hLegal : ∀ p ∈ (marks.zip marks.tail).zipIdx,
      (r.rank depth xs (marks.take p.2).reverse p.1.1 p.1.2).isSome = true) :
    (certifyStage pol r depth origin xs marks).isSome = true := by
  unfold certifyStage
  rw [dite_eq_left hOrg, dite_eq_left hValid, dite_eq_left hLegal]
  rfl

/-- 规范行认证总成功定理：在 `DeterministicRule r` 与 `origin ≤ xs.length` 下，
对任意段列 `xs`（特别包含任意 `Zigzag P` 与 `AltSeq P`）与任意中枢口径 `pol`，
`certifyStage pol r depth origin xs (0 :: walkRow r depth xs [] 0)` 恒返回 `some`。 -/
theorem certifyStage_isSome_of_walk {P : Type u} [LinearOrder P] (pol : CenterPolicy)
    (r : BlockRule.{u}) (hd : DeterministicRule r) (depth origin : Nat) (xs : List (Seg P))
    (hOrg : origin ≤ xs.length) :
    (certifyStage pol r depth origin xs (0 :: walkRow r depth xs [] 0)).isSome = true := by
  have hw := walkRow_walk r depth xs hd [] 0
  have hv := walk_marks_valid hw (Nat.zero_le _)
  have hleg := walk_marks_legal_aux hw [] rfl
  exact certifyStage_isSome_of_valid pol r depth origin xs (0 :: walkRow r depth xs [] 0)
    hOrg ⟨List.cons_ne_nil _ _, hv.1, hv.2⟩ (fun p hp => hleg p hp (Nat.zero_le _))

/-- 深度 0 分解总成功定理：在 `DeterministicRule r` 与 `origin ≤ xs.length` 下，
`decompAtDepth0? pol r origin xs` 恒返回 `some`。 -/
theorem decompAtDepth0?_isSome {P : Type u} [LinearOrder P] (pol : CenterPolicy)
    (r : BlockRule.{u}) (hd : DeterministicRule r) (origin : Nat) (xs : List (Seg P))
    (hOrg : origin ≤ xs.length) :
    (decompAtDepth0? pol r origin xs).isSome = true := by
  unfold decompAtDepth0?
  dsimp only
  have hc := certifyStage_isSome_of_walk pol r hd 0 origin xs hOrg
  obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hc
  rw [hL]
  rfl

/-- 默认九段规则实例推论：深度 0 分解在任意 `Zigzag P`（`origin ≤ z.toAltSeq.items.length`）上恒成功。 -/
theorem decompAtDepth0?_carry_isSome {P : Type u} [LinearOrder P] (pol : CenterPolicy)
    (origin : Nat) (z : Zigzag P) (hOrg : origin ≤ z.toAltSeq.items.length) :
    (decompAtDepth0? pol (carryNineRule CarryNineParams.default) origin z.toAltSeq.items).isSome = true :=
  decompAtDepth0?_isSome pol (carryNineRule CarryNineParams.default) carry_det origin z.toAltSeq.items hOrg

/-- 无上限规则实例推论（`Type 0`）：深度 0 分解在任意 `Zigzag P` 上恒成功。 -/
theorem decompAtDepth0?_nocap_isSome {P : Type} [LinearOrder P] (pol : CenterPolicy)
    (origin : Nat) (z : Zigzag P) (hOrg : origin ≤ z.toAltSeq.items.length) :
    (decompAtDepth0? pol noCapRule origin z.toAltSeq.items).isSome = true :=
  decompAtDepth0?_isSome pol noCapRule nocap_det origin z.toAltSeq.items hOrg

/-- 0 级同级别规则实例推论：深度 0 分解在任意 `Zigzag P` 上恒成功。 -/
theorem decompAtDepth0?_sameLevel0_isSome {P : Type u} [LinearOrder P] (pol : CenterPolicy)
    (sub : BlockRule.{u}) (origin : Nat) (z : Zigzag P) (hOrg : origin ≤ z.toAltSeq.items.length) :
    (decompAtDepth0? pol (sameLevelRule 0 sub) origin z.toAltSeq.items).isSome = true :=
  decompAtDepth0?_isSome pol (sameLevelRule 0 sub) (sameLevel_zero_det sub) origin z.toAltSeq.items hOrg

/-- 规范塔可计算构造器总成功定理：在 `DeterministicRule r` 与 `MinThree r` 下，
`canonicalTower? r dir base` 对任意 `AltSeq P` 恒返回 `some t`，且 `t.cuts = canonicalCuts r dir base`。 -/
theorem canonicalTower?_isSome {P : Type u} [LinearOrder P] (r : BlockRule.{u})
    (dir : CoarseDirPolicy) (hd : DeterministicRule r) (hm : MinThree r) (base : AltSeq P) :
    ∃ t : LevelTower r dir base,
      canonicalTower? r dir base = some t ∧
      IsLocalCanonical t = true ∧
      t.cuts = canonicalCuts r dir base := by
  obtain ⟨t0, hloc0, hcuts0⟩ := canonicalCuts_exists_localCanonical (dir := dir) hd hm base
  refine ⟨⟨⟨t0.partition.rows, t0.partition.nested⟩, t0.anchored, t0.realized⟩, ?_, hloc0, hcuts0⟩
  unfold canonicalTower?
  dsimp only
  rw [← hcuts0]
  have hm := mapM_mkCutChain_of_rows t0.partition.rows
  unfold LevelTower.cuts
  rw [hm]
  dsimp only
  rw [dite_eq_left t0.partition.nested, dite_eq_left t0.anchored, dite_eq_left t0.realized]

/-- 深度 0 与主线 `Decomposition.ofTowerStage?` 对齐定理：在 `DeterministicRule r` 与 `MinThree r` 下，
`decompAtDepth0? pol r origin base.items` 与经规范塔调用 `Decomposition.ofTowerStage? t 0` 得到的分解完全相等。 -/
theorem decompAtDepth0?_eq_decompAtDepth0_tower {P : Type u} [LinearOrder P] (pol : CenterPolicy)
    (r : BlockRule.{u}) (dir : CoarseDirPolicy) (hd : DeterministicRule r) (hm : MinThree r)
    (origin : Nat) (base : AltSeq P) :
    decompAtDepth? pol r dir 0 origin base = decompAtDepth0? pol r origin base.items := by
  obtain ⟨t, ht, hloc, _⟩ := canonicalTower?_isSome r dir hd hm base
  unfold decompAtDepth?
  rw [ht]
  dsimp only
  unfold Decomposition.ofTowerStage?
  split
  · rename_i hs
    have hr := t.realized
    unfold LevelTower.stages? LevelTower.cuts at hs
    rw [hs] at hr; simp at hr
  · rename_i levels top hs
    have hMarks0 : (if (0 : Nat) == levels.length then some (top, [0]) else levels[0]?) =
        some (Stage.bottom base, 0 :: walkRow r 0 base.items [] 0) := by
      unfold IsLocalCanonical at hloc
      rw [hs] at hloc
      simp only [Bool.and_eq_true] at hloc
      cases levels with
      | nil =>
        have htop : top = Stage.bottom base := by
          unfold LevelTower.stages? at hs
          cases hct : t.cuts with
          | nil =>
            rw [hct] at hs; simp [realize] at hs; exact hs.symm
          | cons r0 rs =>
            rw [hct] at hs; unfold realize at hs
            cases ha : (Stage.bottom base).ascend dir r0 with
            | none => simp [ha] at hs
            | some q =>
              simp only [ha, bind, Option.bind] at hs
              cases hr : realize dir q.2 rs with
              | none => simp [hr] at hs
              | some qq => simp [hr] at hs
        have hwalk : walkRow r 0 base.items [] 0 = [] := by
          have hends : r.ends 0 top.items [] 0 = [] := by simpa using hloc.2
          rw [htop] at hends
          exact walkRow_eq_of_walk r 0 base.items (.stop hends)
        simp [htop, hwalk]
      | cons lv0 rest =>
        simp only [List.length_cons, beq_iff_eq, Nat.zero_ne_add_one, ↓reduceIte,
          List.getElem?_cons_zero]
        have hlv0_stage : lv0.1 = Stage.bottom base := by
          unfold LevelTower.stages? at hs
          cases hct : t.cuts with
          | nil => rw [hct] at hs; simp [realize] at hs
          | cons r0 rs =>
            rw [hct] at hs; unfold realize at hs
            cases ha : (Stage.bottom base).ascend dir r0 with
            | none => simp [ha] at hs
            | some q =>
              simp only [ha, bind, Option.bind] at hs
              cases hr : realize dir q.2 rs with
              | none => simp [hr] at hs
              | some qq =>
                simp only [hr, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hs
                rw [← hs.1.1]
        have hdet0 : DeterministicBlocks r 0 lv0.1.items lv0.2 = true := by
          have hall := List.all_eq_true.mp hloc.1 (lv0, 0) (by simp)
          exact hall
        rw [hlv0_stage] at hdet0
        obtain ⟨tail, hmarks, hw⟩ := blocks_walk r 0 base.items hdet0
        have hweq := walkRow_eq_of_walk r 0 base.items hw
        rw [← hweq] at hmarks
        rw [show lv0 = (lv0.1, lv0.2) from rfl, hlv0_stage, hmarks]
    split
    · rename_i hnone
      rw [hMarks0] at hnone; cases hnone
    · rename_i stage marks hstage
      rw [hMarks0] at hstage
      simp only [Option.some.injEq, Prod.mk.injEq] at hstage
      rcases hstage with ⟨rfl, rfl⟩
      unfold decompAtDepth0?
      dsimp only [Stage.bottom]
      cases certifyStage pol r 0 origin base.items (0 :: walkRow r 0 base.items [] 0) with
      | none => rfl
      | some L =>
        simp only [Option.some.injEq]
        rfl

/-- 深度 1 分解总成功定理：在 `DeterministicRule r` 与 `MinThree r` 下，只要底层存在一级切点
（`walkRow r 0 base.items [] 0 ≠ []`）且观察起点 `origin = 0`，`decompAtDepth1? pol r dir 0 base` 恒返回 `some`。 -/
theorem decompAtDepth1?_isSome {P : Type u} [LinearOrder P] (pol : CenterPolicy)
    (r : BlockRule.{u}) (dir : CoarseDirPolicy) (hd : DeterministicRule r) (hm : MinThree r)
    (base : AltSeq P) (hNonEmpty : walkRow r 0 base.items [] 0 ≠ []) :
    (decompAtDepth1? pol r dir 0 base).isSome = true := by
  obtain ⟨t, ht, hloc, hcuts⟩ := canonicalTower?_isSome r dir hd hm base
  unfold decompAtDepth1? decompAtDepth?
  rw [ht]
  dsimp only
  unfold Decomposition.ofTowerStage?
  split
  · rename_i hs
    have hr := t.realized
    unfold LevelTower.stages? LevelTower.cuts at hs
    rw [hs] at hr; simp at hr
  · rename_i levels top hs
    unfold IsLocalCanonical at hloc
    rw [hs] at hloc
    simp only [Bool.and_eq_true] at hloc
    have hpos : 0 < levels.length := by
      have hlen : levels.length = t.cuts.length := by
        clear hloc
        unfold LevelTower.stages? at hs
        generalize Stage.bottom base = s0 at hs
        generalize t.cuts = cs at hs
        induction cs generalizing s0 levels with
        | nil => simp [realize] at hs; obtain ⟨rfl, _⟩ := hs; rfl
        | cons c rest ih =>
          unfold realize at hs
          cases ha : s0.ascend dir c with
          | none => simp [ha] at hs
          | some q =>
            simp only [ha, bind, Option.bind] at hs
            cases hr : realize dir q.2 rest with
            | none => simp [hr] at hs
            | some qq =>
              simp only [hr, Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨rfl, rfl⟩ := hs
              simp [ih qq.1 q.2 hr]
      rw [hlen, hcuts]
      unfold canonicalCuts
      cases hlenb : base.items.length with
      | zero =>
        exfalso
        have hw := walkRow_walk r 0 base.items hd [] 0
        cases hwr : walkRow r 0 base.items [] 0 with
        | nil => exact hNonEmpty hwr
        | cons j js =>
          rw [hwr] at hw
          cases hw with
          | step hwin _ =>
            obtain ⟨_, hmem⟩ := winner_mem r 0 base.items hwin
            obtain ⟨hij, hjle, _⟩ := mem_ends r 0 base.items hmem
            omega
      | succ f =>
        unfold canonicalCutsGo
        cases hwr : walkRow r 0 base.items [] 0 with
        | nil => exact absurd hwr hNonEmpty
        | cons j js =>
          have hgb : Good base.items.length (Stage.bottom base) := by
            constructor <;> simp [Stage.bottom, List.pairwise_lt_range]; omega
          have hw := walkRow_walk r 0 base.items hd [] 0
          rw [hwr] at hw
          obtain ⟨row, up, _, _, asc, _, _, _⟩ := lift_row r 0 dir hgb hw
          have hraw := (ascend_info (Stage.bottom base) row.marks (0 :: j :: js) up asc).2
          have hwr' : walkRow r 0 (Stage.bottom base).items [] 0 = j :: js := hwr
          rw [hwr']
          dsimp only
          rw [← hraw, asc]
          simp
    split
    · rename_i hnone
      by_cases h1 : levels.length = 1
      · simp [h1] at hnone
      · have hgt1 : 1 < levels.length := by omega
        simp [show ((1 : Nat) == levels.length) = false by simp; omega,
          List.getElem?_eq_getElem hgt1] at hnone
    · rename_i stage marks hstage
      by_cases h1 : levels.length = 1
      · simp only [h1, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hstage
        rcases hstage with ⟨rfl, rfl⟩
        have hc := certifyStage_isSome_of_valid pol r 1 0 top.items [0] (Nat.zero_le _)
          ⟨by simp, by simp, by simp⟩ (by simp)
        obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hc
        rw [hL]
        rfl
      · have hgt1 : 1 < levels.length := by omega
        simp only [show ((1 : Nat) == levels.length) = false by simp; omega,
          Bool.false_eq_true, ↓reduceIte, List.getElem?_eq_getElem hgt1, Option.some.injEq] at hstage
        have hdet1 : DeterministicBlocks r 1 stage.items marks = true := by
          have hmem : ((stage, marks), 1) ∈ levels.zipIdx := by
            have := List.getElem_mem (l := levels.zipIdx) (n := 1) (by simp; exact hgt1)
            simpa [hstage] using this
          exact List.all_eq_true.mp hloc.1 ((stage, marks), 1) hmem
        obtain ⟨tail, hmarks, hw⟩ := blocks_walk r 1 stage.items hdet1
        have hweq := walkRow_eq_of_walk r 1 stage.items hw
        rw [← hweq] at hmarks
        have hc := certifyStage_isSome_of_walk pol r hd 1 0 stage.items (Nat.zero_le _)
        rw [← hmarks] at hc
        obtain ⟨L, hL⟩ := Option.isSome_iff_exists.mp hc
        rw [hL]
        rfl

end

end ChanLab.Signal
