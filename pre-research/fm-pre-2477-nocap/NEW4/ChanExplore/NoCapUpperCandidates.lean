import ChanExplore.NoCapUpperTheorems

namespace ChanExplore.NoCapUpper

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.Fm10bExpandBranch

section Candidates

variable {P : Type _} [LinearOrder P]

/-- 扩展后枢搜索起点策略。 -/
inductive ExpStartPolicy where
  | afterK     -- 现行：`k + 1`
  | fromStop   -- 候选 C1-1：`z.stop`（`k = z.stop` 时从 `k` 起找，`k = z.stop - 1` 时同 `k + 1`）
  | fromCutEnd -- 候选 C1-2：`cutEnd`（跳空时从 `k` 起找，连续离开时从 `k + 1` 起找）
  deriving DecidableEq

/-- 闭合分支策略。 -/
inductive ClosurePolicy where
  | current      -- 现行：同 `k` 先第三类后扩展（`gateB`）
  | requireThird -- 候选 C2-1：取消独立 `.viaExpand` 闭合，离开位置对齐途径二 `departureIndex?`
  | thirdFirst   -- 候选 C2-2：先查全序列 `departureIndex?`，为 `none` 时再允许 `.viaExpand`（消除离线抢占）
  deriving DecidableEq

/-- 参数化扩展后枢判定：从起点 `start` 搜索首个成核位置，按 `sameSide` 决定是否限同侧。 -/
def hasExpFrom (sameSide : Bool) (xs : List (Seg P)) (z : Center P) (side : Dir) (start : Nat) : Bool :=
  match firstSeedFrom xs start with
  | none => false
  | some n => (List.range (extRun xs n - 2)).any fun extra =>
    (Center.window? xs n (n + 3 + extra)).any fun nxt =>
      if sameSide then sameSideExpands side z nxt else expandsWith z nxt

/-- 计算给定起点策略下的搜索起点。 -/
def expSearchStart (sp : ExpStartPolicy) (z : Center P) (k cutEnd : Nat) : Nat :=
  match sp with
  | .afterK => k + 1
  | .fromStop => z.stop
  | .fromCutEnd => cutEnd

/-- 参数化单步扫描。 -/
def scanStepCand (sp : ExpStartPolicy) (allowExpand : Bool) (sameSide : Bool)
    (xs : List (Seg P)) (z : Center P) (k : Nat) : Option (ScanHit P) := do
  let leave ← xs[k]?
  let back ← xs[k + 1]?
  let side := back.dir.flip
  let (crosses, gap) := match side with
    | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
    | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))
  let third := z.thirdAt side xs k
  let cutEnd := if gap then k else k + 1
  let start := expSearchStart sp z k cutEnd
  let hasExp := hasExpFrom sameSide xs z side start
  if third then some ⟨z, k, side, cutEnd, hasExp, .viaThird⟩
  else if allowExpand && gateB z k && crosses && hasExp then
    some ⟨z, k, side, cutEnd, true, .viaExpand⟩
  else none

/-- 参数化离线结构化扫描器（覆盖现行及全部 C 项候选）。 -/
def scanHitCand? (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) : Option (ScanHit P) := do
  let z ← Center.window? xs seed (seed + extRun xs seed)
  let next ← xs[z.stop]?
  if decide (z.extendsWith next) then none else
    let start := z.stop - 1
    let ks := (List.range (xs.length - start)).map (start + ·)
    match cp with
    | .current => ks.findSome? (scanStepCand sp (!req) sameSide xs z)
    | .requireThird => ks.findSome? (scanStepCand sp false sameSide xs z)
    | .thirdFirst =>
      (ks.findSome? (scanStepCand sp false sameSide xs z)) <|>
        (if !req then ks.findSome? (scanStepCand sp true sameSide xs z) else none)

/-- 参数化离线生产形状返回值 `(cutEnd, hasExp)`。 -/
def firstBreakOrExpandCand? (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) : Option (Nat × Bool) :=
  (scanHitCand? sp cp sameSide xs seed req).map (fun h => (h.cutEnd, h.hasExp))

/-- 参数化在线结构化扫描器。 -/
def onlineScanHitCand? (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) : Option (Nat × ScanHit P) :=
  (List.range (xs.length + 1)).findSome? fun t =>
    (scanHitCand? sp cp sameSide (xs.take t) seed req).map (fun h => (t, h))

/-- 参数化在线生产形状返回值 `(cutEnd, hasExp)`。 -/
def firstOnlineBreakOrExpandCand? (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) : Option (Nat × Bool) :=
  (onlineScanHitCand? sp cp sameSide xs seed req).map (fun p => (p.2.cutEnd, p.2.hasExp))

-- 命名候选实例（对应报告 C 项候选表）
abbrev candBaseline (xs : List (Seg P)) (seed : Nat) (req : Bool) :=
  scanHitCand? .afterK .current false xs seed req
abbrev candC1Stop (xs : List (Seg P)) (seed : Nat) (req : Bool) :=
  scanHitCand? .fromStop .current false xs seed req
abbrev candC1CutEnd (xs : List (Seg P)) (seed : Nat) (req : Bool) :=
  scanHitCand? .fromCutEnd .current false xs seed req
abbrev candC2ReqThird (xs : List (Seg P)) (seed : Nat) (req : Bool) :=
  scanHitCand? .afterK .requireThird false xs seed req
abbrev candC2ThirdFirst (xs : List (Seg P)) (seed : Nat) (req : Bool) :=
  scanHitCand? .afterK .thirdFirst false xs seed req
abbrev candC3SameSide (xs : List (Seg P)) (seed : Nat) (req : Bool) :=
  scanHitCand? .afterK .current true xs seed req
abbrev candC13StopSameSide (xs : List (Seg P)) (seed : Nat) (req : Bool) :=
  scanHitCand? .fromStop .current true xs seed req
abbrev candC123All (xs : List (Seg P)) (seed : Nat) (req : Bool) :=
  scanHitCand? .fromStop .requireThird true xs seed req

/-- 辅助：`hasExpFrom false` 等价于 `hasExpansionAfter`。 -/
theorem hasExpFrom_false_eq (xs : List (Seg P)) (z : Center P) (side : Dir) (k : Nat) :
    hasExpFrom false xs z side (k + 1) = hasExpansionAfter xs z k := by
  rfl

/-- 辅助：`hasExpFrom true` 等价于 `hasSameSideExpansionAfter`。 -/
theorem hasExpFrom_true_eq (xs : List (Seg P)) (z : Center P) (side : Dir) (k : Nat) :
    hasExpFrom true xs z side (k + 1) = hasSameSideExpansionAfter xs z side k := by
  rfl

/-- 基线参数化实例与生产 `scanHitB?` 逐点相等。 -/
theorem candBaseline_eq_scanHitB (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    candBaseline xs seed req = scanHitB? xs seed req := by
  unfold candBaseline scanHitCand? scanHitB? scanHitWith?
  cases Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    simp only [bind, Option.bind]
    cases xs[z.stop]? with
    | none => rfl
    | some next =>
      by_cases hext : z.extendsWith next
      · simp [hext]
      · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte]
        congr 1
        funext k
        unfold scanStepCand scanStep expSearchStart hasExpFrom hasExpansionAfter
        rfl

/-- 基线参数化在线实例与 `onlineScanHitB?` 逐点相等。 -/
theorem candBaseline_online_eq (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    onlineScanHitCand? .afterK .current false xs seed req = onlineScanHitB? xs seed req := by
  unfold onlineScanHitCand? onlineScanHitB? onlineScanHitWith?
  congr 1
  funext t
  have h := candBaseline_eq_scanHitB (xs.take t) seed req
  unfold candBaseline scanHitB? at h
  rw [h]

/-- 辅助引理：在 `Alternating xs ∧ Joined xs` 上，对任意 `z = window? xs seed (seed + extRun xs seed)`、
    `next = xs[z.stop]` 不延伸 `z`，在任何 `k ≥ z.stop - 1` 处，
    `gateB z k && crosses` 与 `thirdAt = false` 不能同时成立（与 `hasExpFrom` 无关）。 -/
private theorem no_cand_expand_step_on_zigzag {xs : List (Seg P)} {seed k : Nat} {z : Center P}
    {next leave back : Seg P}
    (halt : Alternating xs) (hjoin : Joined xs)
    (hw : Center.window? xs seed (seed + extRun xs seed) = some z)
    (hnext : xs[z.stop]? = some next) (hnoext : ¬ z.extendsWith next)
    (hk_ge : z.stop - 1 ≤ k) (hgate : gateB z k = true)
    (hleave : xs[k]? = some leave) (hback : xs[k + 1]? = some back)
    (hnot3 : z.thirdAt back.dir.flip xs k = false)
    (hcross : match back.dir.flip with
      | .up => z.core.hi < leave.range.hi
      | .down => leave.range.lo < z.core.lo) :
    False := by
  have hkle : k ≤ z.stop := of_decide_eq_true (Bool.and_eq_true_iff.mp hgate).1
  have hge3 : z.start + 3 ≤ k := of_decide_eq_true (Bool.and_eq_true_iff.mp hgate).2
  -- Extract window properties directly
  have hwin : z.start = seed ∧ z.stop = seed + extRun xs seed ∧ z.stop ≤ xs.length ∧
      xs.extract z.start z.stop = z.cover := by
    unfold Center.window? at hw
    by_cases hgt : seed + extRun xs seed > xs.length
    · simp [hgt] at hw
    · simp only [hgt, ↓reduceIte] at hw
      cases hex : xs.extract seed (seed + extRun xs seed) with
      | nil => simp [hex] at hw
      | cons a l1 =>
        cases l1 with
        | nil => simp [hex] at hw
        | cons b l2 =>
          cases l2 with
          | nil => simp [hex] at hw
          | cons c tail =>
            simp only [hex] at hw
            split at hw
            · split at hw
              · simp at hw; subst hw
                have hlen : (a :: b :: c :: tail).length = seed + extRun xs seed - seed := by
                  rw [← hex]; simp [List.extract_eq_take_drop]; omega
                simp [Center.stop, Center.cover] at hlen ⊢
                refine ⟨by omega, by omega, by simpa [show seed + (tail.length + 1 + 1 + 1) = seed + extRun xs seed by omega] using hex⟩
              · cases hw
            · cases hw
  obtain ⟨_, _, hlelen, hcov⟩ := hwin
  have hstop_ge : 3 ≤ z.stop := by unfold Center.stop Center.cover; simp; omega
  have hprev_lt : z.stop - 1 < xs.length := by omega
  have hprev : xs[z.stop - 1]? = some xs[z.stop - 1] := List.getElem?_eq_getElem hprev_lt
  set prev := xs[z.stop - 1]
  have hprev_mem : prev ∈ z.cover := by
    rw [← hcov]
    have hget_ex : (xs.extract z.start z.stop)[z.stop - 1 - z.start]? = some prev := by
      rw [List.extract_eq_take_drop, List.getElem?_take_of_lt (by unfold Center.stop Center.cover; simp; omega),
        List.getElem?_drop]
      have : z.start + (z.stop - 1 - z.start) = z.stop - 1 := by unfold Center.stop Center.cover; simp; omega
      rw [this, hprev]
    have hlt_ex : z.stop - 1 - z.start < (xs.extract z.start z.stop).length := by
      simp [List.extract_eq_take_drop]; unfold Center.stop Center.cover at *; simp at *; omega
    have hmem' := List.getElem_mem hlt_ex
    have heq' : (xs.extract z.start z.stop)[z.stop - 1 - z.start] = prev := by
      have := List.getElem?_eq_getElem hlt_ex
      rw [hget_ex] at this; exact (Option.some.inj this).symm
    rw [← heq']; exact hmem'
  have hprev_ov : overlaps z.core prev.range := by
    simp only [Center.cover, List.mem_cons] at hprev_mem
    rcases hprev_mem with rfl | rfl | rfl | hm
    · unfold overlaps Center.core Center.seedBounds
      have h1 : z.a.range.lo ≤ max (max z.a.range.lo z.b.range.lo) z.c.range.lo :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have h2 : min (min z.a.range.hi z.b.range.hi) z.c.range.hi ≤ z.a.range.hi :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      rw [max_eq_left h1, min_eq_left h2]; exact z.seed
    · unfold overlaps Center.core Center.seedBounds
      have h1 : z.b.range.lo ≤ max (max z.a.range.lo z.b.range.lo) z.c.range.lo :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have h2 : min (min z.a.range.hi z.b.range.hi) z.c.range.hi ≤ z.b.range.hi :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      rw [max_eq_left h1, min_eq_left h2]; exact z.seed
    · unfold overlaps Center.core Center.seedBounds
      have h1 : z.c.range.lo ≤ max (max z.a.range.lo z.b.range.lo) z.c.range.lo :=
        le_max_right _ _
      have h2 : min (min z.a.range.hi z.b.range.hi) z.c.range.hi ≤ z.c.range.hi :=
        min_le_right _ _
      rw [max_eq_left h1, min_eq_left h2]; exact z.seed
    · exact z.extension prev hm
  have hidx_eq : z.stop - 1 + 1 = z.stop := by omega
  have hseam : prev.zigEnd = next.zigStart := hjoin hprev (by rwa [hidx_eq])
  have halt_seam : prev.dir ≠ next.dir := halt hprev (by rwa [hidx_eq])
  have hdisj : z.core.hi < next.range.lo ∨ next.range.hi < z.core.lo := by
    unfold Center.extendsWith overlaps at hnoext
    have hlt : min z.core.hi next.range.hi < max z.core.lo next.range.lo := lt_of_not_ge hnoext
    rcases min_lt_iff.mp hlt with hhi | hnhi
    · rcases lt_max_iff.mp hhi with h1 | h2
      · exact False.elim (not_lt.mpr z.core.ordered h1)
      · exact Or.inl h2
    · rcases lt_max_iff.mp hnhi with h1 | h2
      · exact Or.inr h1
      · exact False.elim (not_lt.mpr next.range.ordered h2)
  have hprev_lo_le : prev.range.lo ≤ z.core.hi :=
    le_trans (le_max_right _ _) (le_trans hprev_ov (min_le_left _ _))
  have hcore_lo_le : z.core.lo ≤ prev.range.hi :=
    le_trans (le_max_left _ _) (le_trans hprev_ov (min_le_right _ _))
  have hcases : k = z.stop - 1 ∨ k = z.stop := by omega
  rcases hdisj with hup | hdn
  · have hprev_up : prev.dir = .up := by
      cases hd : prev.dir
      · rfl
      · have he : prev.zigEnd = prev.range.lo := by simp [Seg.zigEnd, hd]
        have hs : next.range.lo ≤ next.zigStart := by
          cases hnd : next.dir <;> simp [Seg.zigStart, hnd, next.range.ordered]
        have : z.core.hi < prev.range.lo := lt_of_lt_of_le hup (by rw [← hseam, he] at hs; exact hs)
        exact False.elim (not_lt.mpr hprev_lo_le this)
    have hnext_dn : next.dir = .down := by
      cases hd : next.dir
      · exact False.elim (halt_seam (hprev_up.trans hd.symm))
      · rfl
    rcases hcases with hk1 | hk2
    · rw [hk1] at hleave hback hnot3 hge3
      have hlp : leave = prev := Option.some.inj (hleave.symm.trans hprev)
      have hbn : back = next := Option.some.inj (hback.symm.trans (by rwa [hidx_eq]))
      rw [hlp, hbn] at hcross
      rw [hbn] at hnot3
      have hflip : next.dir.flip = .up := by simp [hnext_dn, Dir.flip]
      rw [hflip] at hcross hnot3
      have hshape : z.thirdShapeAt .up xs (z.stop - 1) = true := by
        unfold Center.thirdShapeAt Center.thirdBuyEvent Center.leavesUp strictAbove
        simp [hcov, hprev, hidx_eq, hnext, hcross, hnext_dn, hup]
      have hfirst : z.firstShapeIndex? .up xs = some (z.stop - 1) := by
        unfold Center.firstShapeIndex?; simp [hshape]
      have hthird : z.thirdAt .up xs (z.stop - 1) = true := by
        unfold Center.thirdAt; simp [hge3, hfirst]
      exact Bool.noConfusion (hnot3.symm.trans hthird)
    · rw [hk2] at hleave hback hnot3
      have hln : leave = next := Option.some.inj (hleave.symm.trans hnext)
      rw [hln] at hcross
      have hback_up : back.dir = .up := by
        have hne : next.dir ≠ back.dir := halt hnext hback
        cases hd : back.dir
        · rfl
        · exact False.elim (hne (hnext_dn.trans hd.symm))
      have hflip : back.dir.flip = .down := by simp [hback_up, Dir.flip]
      rw [hflip] at hcross
      have : z.core.lo < next.range.lo := lt_of_le_of_lt z.core.ordered hup
      exact not_lt.mpr (le_of_lt this) hcross
  · have hprev_dn : prev.dir = .down := by
      cases hd : prev.dir
      · have he : prev.zigEnd = prev.range.hi := by simp [Seg.zigEnd, hd]
        have hs : next.zigStart ≤ next.range.hi := by
          cases hnd : next.dir <;> simp [Seg.zigStart, hnd, next.range.ordered]
        have : prev.range.hi < z.core.lo := lt_of_le_of_lt (by rw [← hseam, he] at hs; exact hs) hdn
        exact False.elim (not_lt.mpr hcore_lo_le this)
      · rfl
    have hnext_up : next.dir = .up := by
      cases hd : next.dir
      · rfl
      · exact False.elim (halt_seam (hprev_dn.trans hd.symm))
    rcases hcases with hk1 | hk2
    · rw [hk1] at hleave hback hnot3 hge3
      have hlp : leave = prev := Option.some.inj (hleave.symm.trans hprev)
      have hbn : back = next := Option.some.inj (hback.symm.trans (by rwa [hidx_eq]))
      rw [hlp, hbn] at hcross
      rw [hbn] at hnot3
      have hflip : next.dir.flip = .down := by simp [hnext_up, Dir.flip]
      rw [hflip] at hcross hnot3
      have hshape : z.thirdShapeAt .down xs (z.stop - 1) = true := by
        unfold Center.thirdShapeAt Center.thirdSellEvent Center.leavesDown strictBelow
        simp [hcov, hprev, hidx_eq, hnext, hcross, hnext_up, hdn]
      have hfirst : z.firstShapeIndex? .down xs = some (z.stop - 1) := by
        unfold Center.firstShapeIndex?; simp [hshape]
      have hthird : z.thirdAt .down xs (z.stop - 1) = true := by
        unfold Center.thirdAt; simp [hge3, hfirst]
      exact Bool.noConfusion (hnot3.symm.trans hthird)
    · rw [hk2] at hleave hback hnot3
      have hln : leave = next := Option.some.inj (hleave.symm.trans hnext)
      rw [hln] at hcross
      have hback_dn : back.dir = .down := by
        have hne : next.dir ≠ back.dir := halt hnext hback
        cases hd : back.dir
        · exact False.elim (hne (hnext_up.trans hd.symm))
        · rfl
      have hflip : back.dir.flip = .up := by simp [hback_dn, Dir.flip]
      rw [hflip] at hcross
      have : next.range.hi < z.core.hi := lt_of_lt_of_le hdn z.core.ordered
      exact not_lt.mpr (le_of_lt this) hcross

/-- 辅助：`sameSideExpands` 蕴含 `expandsWith`。 -/
private theorem expandsWith_of_sameSideExpands {side : Dir} {z nxt : Center P}
    (h : sameSideExpands side z nxt = true) : expandsWith z nxt = true := by
  unfold sameSideExpands at h
  unfold expandsWith
  cases side <;> cases hrp : relPos z.zZone nxt.zZone <;> simp_all

/-- **C 项核心定理（交替共端底层输入上全部候选与现行逐点恒同，离线）**：
    对任意候选 `(sp, cp, sameSide)` 与任意 `Alternating xs ∧ Joined xs`，
    候选扫描器与生产 `scanHitB?` 逐点完全相等（含切点 `cutEnd` 与扩展标志 `hasExp`）。 -/
theorem cand_eq_scanHitB_on_zigzag (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed : Nat} {req : Bool}
    (halt : Alternating xs) (hjoin : Joined xs) :
    scanHitCand? sp cp sameSide xs seed req = scanHitB? xs seed req := by
  -- 关键：在 Zigzag 上，对每个 k ≥ z.stop - 1，scanStepCand sp allow sameSide xs z k = scanStep gateB xs z req k！
  have hstep_eq : ∀ {z : Center P} {next : Seg P} (allow : Bool),
      Center.window? xs seed (seed + extRun xs seed) = some z →
      xs[z.stop]? = some next → ¬ z.extendsWith next →
      ∀ k, z.stop - 1 ≤ k →
        scanStepCand sp allow sameSide xs z k = scanStep gateB xs z req k := by
    intro z next allow hw hnext hnoext k hk_ge
    unfold scanStepCand scanStep
    cases hk : xs[k]? with
    | none => rfl
    | some leave =>
      cases hk1 : xs[k + 1]? with
      | none => rfl
      | some back =>
        simp only [bind, Option.bind]
        cases ht : z.thirdAt back.dir.flip xs k with
        | false =>
          -- 两边都不可能走 .viaExpand！
          simp only [ht, Bool.false_eq_true, ↓reduceIte]
          have hfalse_cand : (allow && gateB z k &&
              (match back.dir.flip with
                | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
                | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))).1 &&
              hasExpFrom sameSide xs z back.dir.flip
                (expSearchStart sp z k (if (match back.dir.flip with
                  | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
                  | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))).2 then k else k + 1))) = false := by
            cases hc : (allow && gateB z k &&
              (match back.dir.flip with
                | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
                | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))).1 &&
              hasExpFrom sameSide xs z back.dir.flip
                (expSearchStart sp z k (if (match back.dir.flip with
                  | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
                  | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))).2 then k else k + 1))) with
            | false => rfl
            | true =>
              exfalso
              simp only [Bool.and_eq_true] at hc
              have hgate := hc.1.1.2
              have hcr : match back.dir.flip with
                | .up => z.core.hi < leave.range.hi
                | .down => leave.range.lo < z.core.lo := by
                cases hd : back.dir.flip <;> simp [hd] at hc
                · exact hc.1.2
                · exact hc.1.2
              exact no_cand_expand_step_on_zigzag halt hjoin hw hnext hnoext hk_ge hgate hk hk1 ht hcr
          have hfalse_base : ((!req) && gateB z k &&
              (match back.dir.flip with
                | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
                | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))).1 &&
              hasExpansionAfter xs z k) = false := by
            cases hc : ((!req) && gateB z k &&
              (match back.dir.flip with
                | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
                | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))).1 &&
              hasExpansionAfter xs z k) with
            | false => rfl
            | true =>
              exfalso
              simp only [Bool.and_eq_true] at hc
              have hgate := hc.1.1.2
              have hcr : match back.dir.flip with
                | .up => z.core.hi < leave.range.hi
                | .down => leave.range.lo < z.core.lo := by
                cases hd : back.dir.flip <;> simp [hd] at hc
                · exact hc.1.2
                · exact hc.1.2
              exact no_cand_expand_step_on_zigzag halt hjoin hw hnext hnoext hk_ge hgate hk hk1 ht hcr
          simp [hfalse_cand, hfalse_base]
        | true =>
          -- 在 Zigzag 上，thirdAt = true 推出 k + 1 = z.stop，且 gap = false，故 expSearchStart = z.stop = k + 1，
          -- 且 hasSameSideExpansionAfter = hasExpansionAfter！
          simp only [ht, ↓reduceIte]
          -- 先构造 scanHitB? 命中以复用 zigzag_hit_props！
          have hhit_z : scanHitB? xs seed true = some ⟨z, k, back.dir.flip,
              (if (match back.dir.flip with
                | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
                | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))).2 then k else k + 1),
              hasExpansionAfter xs z k, .viaThird⟩ := by
            -- 若 k = z.stop - 1，首项即命中；若 k > z.stop - 1，k 必为 z.stop 且 z.stop - 1 处 thirdAt 为假
            have hstep_k : scanStep gateB xs z true k = some ⟨z, k, back.dir.flip,
                (if (match back.dir.flip with
                  | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
                  | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))).2 then k else k + 1),
                hasExpansionAfter xs z k, .viaThird⟩ := by
              unfold scanStep; simp [hk, hk1, ht]
            -- 直接用 thirdAt 推 k + 1 = z.stop 即可！实际上只需从 scanHitB? xs seed true 非空并证明唯一命中
            have hdep_k : pullbackDep? xs seed = some k := by
              unfold pullbackDep?
              rw [hw]; simp only [Option.bind_some]
              cases hd : back.dir.flip with
              | up => rw [hd] at ht; rw [departureIndex?_eq_some_of_thirdAt ht]; rfl
              | down =>
                rw [hd] at ht
                have hup_none : z.departureIndex? .up xs = none := by
                  cases hu : z.departureIndex? .up xs with
                  | none => rfl
                  | some k' => exact False.elim (thirdAt_dir_exclusive (thirdAt_of_departureIndex?_eq_some hu) ht)
                rw [hup_none, departureIndex?_eq_some_of_thirdAt ht]; rfl
            have hsome := scanHitB?_isSome_of_pullbackDep (req := true) hdep_k
            cases hres : scanHitB? xs seed true with
            | none => rw [hres] at hsome; cases hsome
            | some hit' =>
              have ⟨hbr', _, _⟩ := zigzag_hit_props halt hjoin hres
              have hdep' := viaThird_eq_pullbackDep hres hbr'
              rw [hdep_k] at hdep'
              have hk_eq : hit'.k = k := Option.some.inj hdep'.symm
              -- extract hit'.z = z and scanStep at hit'.k = some hit'
              have hzh : hit'.z = z := by
                unfold scanHitB? scanHitWith? at hres
                rw [hw] at hres; simp only [bind, Option.bind, hnext, decide_eq_false hnoext, Bool.false_eq_true, ↓reduceIte] at hres
                have hst := List.findSome?_eq_some_iff.mp hres
                obtain ⟨_, _, _, _, hstep'⟩ := hst
                unfold scanStep at hstep'
                cases h1 : xs[_]? <;> simp [h1] at hstep'
                cases h2 : xs[_ + 1]? <;> simp [h2] at hstep'
                split at hstep' <;> simp at hstep'
                · exact (hstep'.symm ▸ rfl)
                · split at hstep' <;> simp at hstep'
              -- Simpler: by scanStep at k, hit' = target!
              have hhit'_step : scanStep gateB xs z true k = some hit' := by
                unfold scanHitB? scanHitWith? at hres
                rw [hw] at hres; simp only [bind, Option.bind, hnext, decide_eq_false hnoext, Bool.false_eq_true, ↓reduceIte] at hres
                have hst := List.findSome?_eq_some_iff.mp hres
                obtain ⟨l1, k', l2, _, hstep'⟩ := hst
                -- Show k' = hit'.k = k
                have hk'_eq : k' = k := by
                  unfold scanStep at hstep'
                  cases h1 : xs[k']? <;> simp [h1] at hstep'
                  cases h2 : xs[k' + 1]? <;> simp [h2] at hstep'
                  split at hstep'
                  · simp at hstep'; rw [← hstep'] at hk_eq; exact hk_eq
                  · simp at hstep'
                rw [hk'_eq] at hstep'
                exact hstep'
              rw [hstep_k] at hhit'_step
              cases hhit'_step
              exact hres
          have ⟨_, hk_stop, hsame_imp⟩ := zigzag_hit_props halt hjoin hhit_z
          -- 因为 k + 1 = z.stop，xs[k] 属于 z.cover 与 z.core 重叠，故 gap = false，cutEnd = k + 1 = z.stop！
          have hgap_false : (match back.dir.flip with
              | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
              | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))).2 = false := by
            -- leave = xs[z.stop - 1] ∈ z.cover，故 overlaps z.core leave.range
            have hcov : xs.extract z.start z.stop = z.cover := by
              unfold Center.window? at hw
              by_cases hgt : seed + extRun xs seed > xs.length
              · simp [hgt] at hw
              · simp only [hgt, ↓reduceIte] at hw
                cases hex : xs.extract seed (seed + extRun xs seed) with
                | nil => simp [hex] at hw
                | cons a l1 => cases l1 with | nil => simp [hex] at hw | cons b l2 => cases l2 with | nil => simp [hex] at hw | cons c tail =>
                  simp only [hex] at hw
                  split at hw; · split at hw; · simp at hw; subst hw; have hlen : (a :: b :: c :: tail).length = seed + extRun xs seed - seed := by rw [← hex]; simp [List.extract_eq_take_drop]; omega
                                                  simpa [Center.stop, Center.cover, show seed + (tail.length + 1 + 1 + 1) = seed + extRun xs seed by omega] using hex
                                              · cases hw
                               · cases hw
            have hmem_leave : leave ∈ z.cover := by
              rw [← hcov]
              have hlt_ex : k - z.start < (xs.extract z.start z.stop).length := by
                have hk_ge3 : z.start + 3 ≤ k := by
                  unfold Center.thirdAt at ht; exact of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
                have hle : z.stop ≤ xs.length := by
                  have := List.getElem?_eq_some_iff.mp hnext; omega
                simp [List.extract_eq_take_drop]; omega
              have hget_ex : (xs.extract z.start z.stop)[k - z.start]? = some leave := by
                have hk_ge3 : z.start + 3 ≤ k := by
                  unfold Center.thirdAt at ht; exact of_decide_eq_true (Bool.and_eq_true_iff.mp ht).1
                rw [List.extract_eq_take_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
                have : z.start + (k - z.start) = k := by omega
                rw [this, hk]
              have hmem' := List.getElem_mem hlt_ex
              have heq' : (xs.extract z.start z.stop)[k - z.start] = leave := by
                have := List.getElem?_eq_getElem hlt_ex
                rw [hget_ex] at this; exact (Option.some.inj this).symm
              rw [← heq']; exact hmem'
            have hov : overlaps z.core leave.range := by
              simp only [Center.cover, List.mem_cons] at hmem_leave
              rcases hmem_leave with rfl | rfl | rfl | hm
              · unfold overlaps Center.core Center.seedBounds
                rw [max_eq_left (le_trans (le_max_left _ _) (le_max_left _ _)),
                    min_eq_left (le_trans (min_le_left _ _) (min_le_left _ _))]; exact z.seed
              · unfold overlaps Center.core Center.seedBounds
                rw [max_eq_left (le_trans (le_max_right _ _) (le_max_left _ _)),
                    min_eq_left (le_trans (min_le_left _ _) (min_le_right _ _))]; exact z.seed
              · unfold overlaps Center.core Center.seedBounds
                rw [max_eq_left (le_max_right _ _), min_eq_left (min_le_right _ _)]; exact z.seed
              · exact z.extension leave hm
            cases hd : back.dir.flip with
            | up =>
              simp only [decide_eq_false_iff_not]
              intro hlu
              have h1 : leave.range.lo ≤ z.core.hi := le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
              exact not_lt_of_ge h1 hlu
            | down =>
              simp only [decide_eq_false_iff_not]
              intro hld
              have h1 : z.core.lo ≤ leave.range.hi := le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _))
              exact not_lt_of_ge h1 hld
          have hstart_eq : expSearchStart sp z k (if (match back.dir.flip with
              | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
              | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))).2 then k else k + 1) = k + 1 := by
            rw [hgap_false]; simp only [Bool.false_eq_true, ↓reduceIte]
            cases sp with
            | afterK => rfl
            | fromStop => exact hk_stop.symm
            | fromCutEnd => rfl
          have hhexp_eq : hasExpFrom sameSide xs z back.dir.flip (k + 1) = hasExpansionAfter xs z k := by
            cases sameSide with
            | false => rfl
            | true =>
              rw [hasExpFrom_true_eq]
              cases hraw : hasExpansionAfter xs z k with
              | true => exact hsame_imp hraw
              | false =>
                cases hs : hasSameSideExpansionAfter xs z back.dir.flip k with
                | false => rfl
                | true =>
                  exfalso
                  unfold hasSameSideExpansionAfter at hs
                  unfold hasExpansionAfter at hraw
                  cases hfs : firstSeedFrom xs (k + 1) with
                  | none => rw [hfs] at hs; cases hs
                  | some n =>
                    rw [hfs] at hs hraw
                    simp only [List.any_eq_true, List.mem_range] at hs
                    obtain ⟨extra, hex, hw_any⟩ := hs
                    cases hwn : Center.window? xs n (n + 3 + extra) with
                    | none => rw [hwn] at hw_any; cases hw_any
                    | some nxt =>
                      rw [hwn] at hw_any; simp only [Option.any_some] at hw_any
                      have htrue : (List.range (extRun xs n - 2)).any (fun e =>
                          (Center.window? xs n (n + 3 + e)).any (expandsWith z)) = true := by
                        simp only [List.any_eq_true, List.mem_range]
                        exact ⟨extra, hex, by rw [hwn]; exact expandsWith_of_sameSideExpands hw_any⟩
                      rw [htrue] at hraw; cases hraw
          simp only [hstart_eq, hhexp_eq]
  -- Now compare scanHitCand? vs scanHitB?
  unfold scanHitCand? scanHitB? scanHitWith?
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    simp only [bind, Option.bind]
    cases hnx : xs[z.stop]? with
    | none => rfl
    | some next =>
      by_cases hext : z.extendsWith next
      · simp [hext]
      · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte]
        have hfind_eq : ∀ (allow : Bool),
            ((List.range (xs.length - (z.stop - 1))).map ((z.stop - 1) + ·)).findSome?
              (scanStepCand sp allow sameSide xs z) =
            ((List.range (xs.length - (z.stop - 1))).map ((z.stop - 1) + ·)).findSome?
              (scanStep gateB xs z req) := by
          intro allow
          have hcongr : ∀ l : List Nat, (∀ k ∈ l, z.stop - 1 ≤ k) →
              l.findSome? (scanStepCand sp allow sameSide xs z) = l.findSome? (scanStep gateB xs z req) := by
            intro l hl
            induction l with
            | nil => rfl
            | cons a t ih =>
              simp only [List.findSome?_cons]
              rw [hstep_eq allow hw hnx hext a (hl a (by simp))]
              cases scanStep gateB xs z req a with
              | some v => rfl
              | none => exact ih (fun k hk => hl k (by simp [hk]))
          apply hcongr
          intro k hk
          simp only [List.mem_map, List.mem_range] at hk
          obtain ⟨d, _, rfl⟩ := hk; omega
        cases cp with
        | current => exact hfind_eq (!req)
        | requireThird => exact hfind_eq false
        | thirdFirst =>
          rw [hfind_eq false]
          cases h1 : ((List.range (xs.length - (z.stop - 1))).map ((z.stop - 1) + ·)).findSome?
              (scanStep gateB xs z req) with
          | some v => rfl
          | none =>
            by_cases hr : (!req) = true
            · simp only [hr, ↓reduceIte, Option.none_orElse]
              rw [hfind_eq true, h1]
            · simp [hr]

/-- **C 项核心定理（交替共端底层输入上全部候选与现行逐点恒同，在线）**： -/
theorem cand_online_eq_on_zigzag (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed : Nat} {req : Bool}
    (halt : Alternating xs) (hjoin : Joined xs) :
    onlineScanHitCand? sp cp sameSide xs seed req = onlineScanHitB? xs seed req := by
  unfold onlineScanHitCand? onlineScanHitB? onlineScanHitWith?
  congr 1
  funext t
  have halt_t : Alternating (xs.take t) := by
    intro n a b ha hb
    have hlt : n + 1 < t := by
      have := List.getElem?_eq_some_iff.mp hb
      rw [List.length_take] at this; omega
    rw [List.getElem?_take_of_lt (by omega)] at ha
    rw [List.getElem?_take_of_lt hlt] at hb
    exact halt ha hb
  have hjoin_t : Joined (xs.take t) := by
    intro n a b ha hb
    have hlt : n + 1 < t := by
      have := List.getElem?_eq_some_iff.mp hb
      rw [List.length_take] at this; omega
    rw [List.getElem?_take_of_lt (by omega)] at ha
    rw [List.getElem?_take_of_lt hlt] at hb
    exact hjoin ha hb
  have h := cand_eq_scanHitB_on_zigzag sp cp sameSide (seed := seed) (req := req) halt_t hjoin_t
  unfold scanHitB? at h
  rw [h]

/-- **C 项结构性质 1（`C1-1` `fromStop` 在一般段列上恢复 `Prop1_ConsecutiveCenters`）**：
    使用 `.fromStop` 时，无论 `.viaThird` 还是 `.viaExpand`，绝不会跳过 `[z.stop, n)` 内的任何三段中枢。 -/
theorem cand_fromStop_no_skip_center (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed n m : Nat} {req : Bool} {hit : ScanHit P}
    (h : scanHitCand? .fromStop cp sameSide xs seed req = some hit)
    (hfs : firstSeedFrom xs hit.z.stop = some n)
    (hm_ge : hit.z.stop ≤ m) (hm_lt : m < n) :
    (Center.window? xs m (m + 3)).isNone = true := by
  unfold firstSeedFrom at hfs
  obtain ⟨_, p1, p2, heq_list, hnot_before⟩ := List.find?_eq_some_iff_append.mp hfs
  have hn_mem : n ∈ (List.range (xs.length - hit.z.stop)).map (hit.z.stop + ·) := by
    rw [heq_list]; simp
  simp only [List.mem_map, List.mem_range] at hn_mem
  obtain ⟨d, hd, hdn⟩ := hn_mem
  have hm_mem : m ∈ (List.range (xs.length - hit.z.stop)).map (hit.z.stop + ·) := by
    simp only [List.mem_map, List.mem_range]
    exact ⟨m - hit.z.stop, by omega, by omega⟩
  rw [heq_list] at hm_mem
  simp only [List.mem_append, List.mem_cons] at hm_mem
  rcases hm_mem with h1 | rfl | h2
  · have hfalse := hnot_before m h1
    cases hw : Center.window? xs m (m + 3) <;> simp [hw] at hfalse ⊢
  · omega
  · have hpw : ((List.range (xs.length - hit.z.stop)).map (hit.z.stop + ·)).Pairwise (· < ·) :=
      List.Pairwise.map _ (fun _ _ h => by omega) List.pairwise_lt_range
    rw [heq_list] at hpw
    have := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 m h2
    omega

/-- **C 项结构性质 2（`C2-1` `requireThird` 在一般段列上完全消除 `.viaExpand`，恢复 `Prop3_SameAnchor`）**： -/
theorem cand_requireThird_no_expand (sp : ExpStartPolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (h : scanHitCand? sp .requireThird sameSide xs seed req = some hit) :
    hit.branch = .viaThird := by
  unfold scanHitCand? at h
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => simp [hw] at h
  | some z =>
    simp only [hw, bind, Option.bind] at h
    cases hnx : xs[z.stop]? with
    | none => simp [hnx] at h
    | some next =>
      simp only [hnx] at h
      by_cases hext : z.extendsWith next
      · simp [hext] at h
      · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, k, _, _, hstep⟩ := List.findSome?_eq_some_iff.mp h
        unfold scanStepCand at hstep
        cases h1 : xs[k]? <;> simp [h1] at hstep
        cases h2 : xs[k + 1]? <;> simp [h2] at hstep
        split at hstep
        · simp at hstep; rw [← hstep]
        · simp at hstep

/-- **C 项结构性质 3（`C3-1` `sameSide = true` 在一般段列上恢复 `Prop7_SameSideExpansion`）**： -/
theorem cand_sameSide_prop7 (cp : ClosurePolicy)
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (h : scanHitCand? .afterK cp true xs seed req = some hit)
    (hbr : hit.branch = .viaExpand) :
    hasSameSideExpansionAfter xs hit.z hit.side hit.k = true := by
  have extractStep : ∃ k, scanStepCand .afterK true true xs hit.z k = some hit := by
    unfold scanHitCand? at h
    cases hw : Center.window? xs seed (seed + extRun xs seed) with
    | none => simp [hw] at h
    | some z =>
      simp only [hw, bind, Option.bind] at h
      cases hnx : xs[z.stop]? with
      | none => simp [hnx] at h
      | some next =>
        simp only [hnx] at h
        by_cases hext : z.extendsWith next
        · simp [hext] at h
        · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte] at h
          cases cp with
          | requireThird =>
            exfalso
            have := cand_requireThird_no_expand .afterK true (by unfold scanHitCand?; simp [hw, hnx, decide_eq_false hext, h])
            rw [hbr] at this; cases this
          | current =>
            obtain ⟨_, k, _, _, hstep⟩ := List.findSome?_eq_some_iff.mp h
            unfold scanStepCand at hstep
            cases h1 : xs[k]? <;> simp [h1] at hstep
            cases h2 : xs[k + 1]? <;> simp [h2] at hstep
            split at hstep
            · simp at hstep; rw [← hstep] at hbr; cases hbr
            · split at hstep
              · rename_i hcond
                simp at hstep
                have hreq_f : req = false := by
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                  exact hcond.1.1.1
                subst hreq_f
                have hzz : z = hit.z := by rw [← hstep]
                subst hzz
                refine ⟨k, ?_⟩
                unfold scanStepCand; simp [h1, h2, hcond, hstep]
              · cases hstep
          | thirdFirst =>
            cases hfirst : ((List.range (xs.length - (z.stop - 1))).map ((z.stop - 1) + ·)).findSome?
                (scanStepCand .afterK false true xs z) with
            | some hit0 =>
              rw [hfirst] at h
              change some hit0 = some hit at h; cases h
              exfalso
              have := cand_requireThird_no_expand .afterK true (by unfold scanHitCand?; simp [hw, hnx, decide_eq_false hext, hfirst])
              rw [hbr] at this; cases this
            | none =>
              rw [hfirst] at h
              simp only [Option.none_orElse] at h
              by_cases hr : (!req) = true
              · simp only [hr, ↓reduceIte] at h
                obtain ⟨_, k, _, _, hstep⟩ := List.findSome?_eq_some_iff.mp h
                have hzz : z = hit.z := by
                  unfold scanStepCand at hstep
                  cases h1 : xs[k]? <;> simp [h1] at hstep
                  cases h2 : xs[k + 1]? <;> simp [h2] at hstep
                  split at hstep <;> simp at hstep
                  · rw [← hstep]
                  · rw [← hstep.2]
                subst hzz
                exact ⟨k, hstep⟩
              · simp [hr] at h
  obtain ⟨k, hstep⟩ := extractStep
  unfold scanStepCand at hstep
  cases h1 : xs[k]? <;> simp [h1] at hstep
  cases h2 : xs[k + 1]? <;> simp [h2] at hstep
  split at hstep
  · simp at hstep; rw [← hstep] at hbr; cases hbr
  · simp at hstep
    obtain ⟨⟨⟨_, _⟩, hexp⟩, hhit⟩ := hstep
    rw [← hhit]
    exact hexp

/-- **C 项结构性质 4（所有候选均保持在线单调性 `Prop4_OnlineMonotone`）**： -/
theorem cand_online_monotone (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    Prop4_OnlineMonotone (fun xs seed req => firstOnlineBreakOrExpandCand? sp cp sameSide xs seed req) := by
  intro P _ xs tail seed req res hres
  unfold firstOnlineBreakOrExpandCand? onlineScanHitCand? at hres ⊢
  -- Prefix xs <+: xs ++ tail preserves (xs ++ tail).take t = xs.take t for all t ≤ xs.length!
  have htake : ∀ t ≤ xs.length, (xs ++ tail).take t = xs.take t := by
    intro t ht; rw [List.take_append_of_le_length ht]
  have hrange : List.range ((xs ++ tail).length + 1) =
      List.range (xs.length + 1) ++ (List.range tail.length).map ((xs.length + 1) + ·) := by
    rw [List.length_append, show xs.length + tail.length + 1 = (xs.length + 1) + tail.length by omega,
        List.range_add]
  rw [hrange, List.findSome?_append]
  have hpref : (List.range (xs.length + 1)).findSome?
      (fun t => (scanHitCand? sp cp sameSide ((xs ++ tail).take t) seed req).map (fun h => (t, h))) =
      (List.range (xs.length + 1)).findSome?
      (fun t => (scanHitCand? sp cp sameSide (xs.take t) seed req).map (fun h => (t, h))) := by
    have hcongr : ∀ l : List Nat, (∀ t ∈ l, t ≤ xs.length) →
        l.findSome? (fun t => (scanHitCand? sp cp sameSide ((xs ++ tail).take t) seed req).map (fun h => (t, h))) =
        l.findSome? (fun t => (scanHitCand? sp cp sameSide (xs.take t) seed req).map (fun h => (t, h))) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a rest ih =>
        simp only [List.findSome?_cons, htake a (hl a (by simp))]
        cases (scanHitCand? sp cp sameSide (xs.take a) seed req).map (fun h => (a, h)) with
        | some v => rfl
        | none => exact ih (fun t ht => hl t (by simp [ht]))
    exact hcongr _ (fun t ht => by have := List.mem_range.mp ht; omega)
  rw [hpref]
  cases hf : (List.range (xs.length + 1)).findSome?
      (fun t => (scanHitCand? sp cp sameSide (xs.take t) seed req).map (fun h => (t, h))) with
  | none => rw [hf] at hres; cases hres
  | some p => rw [hf] at hres; exact hres

end Candidates

end ChanExplore.NoCapUpper
