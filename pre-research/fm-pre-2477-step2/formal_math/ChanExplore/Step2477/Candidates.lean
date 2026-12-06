import Chan.Proofs.Fm10bExpandBranch
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.CanonicalTowerExistence

/-!
# 票 #2477 第二步：无上限规则候选清单、等价归并与完整块规则定义

本模块在固定主干提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 上：
1. 给出包含原三轴框架及旧教义 Z-5（`z.stop + 1`，即末成员下标加二跳过突破段）与
   旧教义 S-3（`requireThird`）的完整参数化扫描器与块规则 `candRule`。
2. 证明全部精准归并定理：
   - `fromStop` 与 `fromCutEnd` 离线与在线逐点相等；
   - `thirdFirst` 与 `current` 在线与块规则逐点相等；
   - `requireThird` 在线与块规则下与起扫策略、同侧开关无关，且与主干
     `firstOnlineBreakOrExpand? · · true` 逐点相等，离线命中当且仅当最大前枢满足 `Center.destroyed`；
   - 任意候选在任意段列上命中时，`cutEnd` 恒等于最大前枢终点 `seed + extRun xs seed`；
   - 任意两候选在同一 `(xs, i)` 上不同，当且仅当一方闭合而另一方不闭合；
   - 在严格交替共端折线上，全部 24 组配置（含 Z-5 与 S-3）的在线扫描器与完整块规则逐点相等；
   - 闭合包含链：`C2/S3 ⊆ C3 ⊆ Z5+3 ⊆ Z5`，`C3 ⊆ C0`，`C2/S3 ⊆ C13 ⊆ C1`；
   - 途径二 `earlyTimingPullback` 命中时，全部候选必闭合且块尾严格早于途径二块尾（`zStop + 3 ≤ j`）。
-/

namespace ChanExplore.Step2477

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.Fm10bExpandBranch Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower

universe u

section CandidateDefs

variable {P : Type u} [LinearOrder P]

/-- 扩展后枢搜索起点策略。 -/
inductive ExpStartPolicy where
  | afterK      -- 现行：`k + 1`
  | fromStop    -- 候选 C1：`z.stop`
  | fromCutEnd  -- 候选 C1CutEnd：`cutEnd`（下证与 `fromStop` 恒同）
  | z5SkipBreak -- 旧教义 Z-5：`last + 2 = (z.stop - 1) + 2 = z.stop + 1`，恒跳过突破段 `xs[z.stop]`
  deriving DecidableEq, Repr

/-- 闭合分支策略。 -/
inductive ClosurePolicy where
  | current      -- 现行：同 `k` 先第三类后扩展（`gateB`）
  | requireThird -- 旧教义 S-3 / 候选 C2：取消扩展单独闭合，仅认第三类事件
  | thirdFirst   -- 候选 C2ThirdFirst：先全列找第三类，为空再找扩展（下证在线与 `current` 恒同）
  deriving DecidableEq, Repr

/-- 从起点 `start` 搜索首个成核位置，按 `sameSide` 决定是否限同侧扩展。 -/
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
  | .z5SkipBreak => z.stop + 1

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

/-- 参数化离线结构化扫描器。 -/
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

/-- 参数化在线结构化扫描器（带首次命中前缀长度）。 -/
def onlineScanHitCand? (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) : Option (Nat × ScanHit P) :=
  (List.range (xs.length + 1)).findSome? fun t =>
    (scanHitCand? sp cp sameSide (xs.take t) seed req).map (fun h => (t, h))

/-- 参数化在线生产形状返回值 `(cutEnd, hasExp)`。 -/
def firstOnlineBreakOrExpandCand? (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) : Option (Nat × Bool) :=
  (onlineScanHitCand? sp cp sameSide xs seed req).map (fun p => (p.2.cutEnd, p.2.hasExp))

/-- 替换主干 `noCapRule` 中 `firstOnlineBreakOrExpand?` 一处后的成块谓词。 -/
def completesCand (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg P)) (i j : Nat) : Bool :=
  match firstSeedFrom xs i with
  | none => false
  | some seed => (firstOnlineBreakOrExpandCand? sp cp sameSide xs seed false).map Prod.fst == some j

/-- 候选完整块规则（仅替换 `noCapRule` 读在线首命中那一处，其余完全不变）。 -/
def candRule (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) : BlockRule.{u} where
  rank _ xs _ i j := if completesCand sp cp sameSide xs i j then some 0 else none
  confirmed _ xs _ i j := completesCand sp cp sameSide xs i j

/-- 途径二内层最大前枢的第三类离开下标读数（对照用）。 -/
def pullbackDep? (xs : List (Seg P)) (seed : Nat) : Option Nat :=
  (Center.window? xs seed (seed + extRun xs seed)).bind fun z =>
    z.departureIndex? .up xs <|> z.departureIndex? .down xs

-- 7 个互不重复的候选完整块规则命名缩写
abbrev ruleC0 : BlockRule.{u} := candRule .afterK .current false
abbrev ruleC1 : BlockRule.{u} := candRule .fromStop .current false
abbrev ruleZ5 : BlockRule.{u} := candRule .z5SkipBreak .current false
abbrev ruleC2S3 : BlockRule.{u} := candRule .afterK .requireThird false
abbrev ruleC3 : BlockRule.{u} := candRule .afterK .current true
abbrev ruleC13 : BlockRule.{u} := candRule .fromStop .current true
abbrev ruleZ5S : BlockRule.{u} := candRule .z5SkipBreak .current true

-- 第一步框架中折叠掉的对照别名
abbrev ruleC1CutEnd : BlockRule.{u} := candRule .fromCutEnd .current false
abbrev ruleC2ThirdFirst : BlockRule.{u} := candRule .afterK .thirdFirst false
abbrev ruleC123All : BlockRule.{u} := candRule .fromStop .requireThird true
abbrev ruleZ5ReqThird : BlockRule.{u} := candRule .z5SkipBreak .requireThird false

end CandidateDefs

section CoreHelpers

variable {P : Type u} [LinearOrder P]

theorem window_props {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (hw : Center.window? xs i j = some z) :
    z.start = i ∧ z.stop = j ∧ i + 3 ≤ j ∧ j ≤ xs.length ∧ xs.extract i j = z.cover := by
  have ⟨hcov, hge, hle⟩ := win_fields hw
  unfold Center.window? at hw
  split at hw
  · contradiction
  · split at hw
    · rename_i a b c tail he
      split at hw
      · split at hw
        · simp at hw
          subst z
          have hlen : (a :: b :: c :: tail).length = j - i := by
            have := congrArg List.length he
            have hle_sub : j - i ≤ xs.length - i := by omega
            simp only [List.extract, List.length_take, List.length_drop, Nat.min_eq_left hle_sub] at this
            exact this.symm
          have hstop : i + (a :: b :: c :: tail).length = j := by omega
          exact ⟨rfl, by simpa [Center.stop, Center.cover] using hstop, hge, hle, hcov⟩
        · contradiction
      · contradiction
    · contradiction

theorem cover_overlaps {z : Center P} {s : Seg P} (hm : s ∈ z.cover) :
    overlaps z.core s.range := by
  simp only [Center.cover, List.mem_cons] at hm
  rcases hm with rfl | rfl | rfl | hm
  · unfold overlaps Center.core Center.seedBounds
    rw [max_eq_left (le_trans (le_max_left _ _) (le_max_left _ _)),
        min_eq_left (le_trans (min_le_left _ _) (min_le_left _ _))]
    exact z.seed
  · unfold overlaps Center.core Center.seedBounds
    rw [max_eq_left (le_trans (le_max_right _ _) (le_max_left _ _)),
        min_eq_left (le_trans (min_le_left _ _) (min_le_right _ _))]
    exact z.seed
  · unfold overlaps Center.core Center.seedBounds
    rw [max_eq_left (le_max_right _ _), min_eq_left (min_le_right _ _)]
    exact z.seed
  · exact z.extension s hm

theorem cover_getElem_mem {xs : List (Seg P)} {z : Center P} {k : Nat} {s : Seg P}
    (hcov : xs.extract z.start z.stop = z.cover)
    (hk1 : z.start ≤ k) (hk2 : k < z.stop) (hs : xs[k]? = some s) :
    s ∈ z.cover := by
  rw [← hcov]
  have hex : (xs.extract z.start z.stop)[k - z.start]? = some s := by
    rw [List.extract_eq_take_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    have : z.start + (k - z.start) = k := by omega
    rwa [this]
  exact List.mem_of_getElem? hex

theorem not_leaves_of_overlaps {z : Center P} {s : Seg P} (hov : overlaps z.core s.range) :
    ¬ z.leavesUp s ∧ ¬ z.leavesDown s := by
  constructor
  · intro hl
    have h1 : s.range.lo ≤ z.core.hi := le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
    exact not_lt_of_ge h1 hl
  · intro hl
    have h1 : z.core.lo ≤ s.range.hi := le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _))
    exact not_lt_of_ge h1 hl

theorem disj_of_not_extends {z : Center P} {s : Seg P} (hne : ¬ z.extendsWith s) :
    z.leavesUp s ∨ z.leavesDown s := by
  by_contra bad
  have bad := not_or.mp bad
  apply hne
  exact max_le (le_min z.core.ordered (le_of_not_gt bad.2))
    (le_min (le_of_not_gt bad.1) s.range.ordered)

theorem thirdAt_info {xs : List (Seg P)} {z : Center P} {d : Dir} {k : Nat}
    (ht : z.thirdAt d xs k = true) :
    z.start + 3 ≤ k ∧ (k = z.stop - 1 ∨ k = z.stop) ∧ z.thirdShapeAt d xs k = true := by
  unfold Center.thirdAt at ht
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
  obtain ⟨hge, hf⟩ := ht
  have hmem := List.mem_of_find?_eq_some hf
  have hsh := List.find?_some hf
  change k ∈ [z.stop - 1, z.stop] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  exact ⟨hge, hmem, hsh⟩

theorem thirdShapeAt_cross_gap {xs : List (Seg P)} {z : Center P} {d : Dir} {k : Nat}
    {leave back : Seg P}
    (hl : xs[k]? = some leave) (hb : xs[k + 1]? = some back)
    (hsh : z.thirdShapeAt d xs k = true) :
    match d with
    | .up => z.core.hi < leave.range.hi ∧ back.dir = .down ∧ z.leavesUp back ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesUp leave))
    | .down => leave.range.lo < z.core.lo ∧ back.dir = .up ∧ z.leavesDown back ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesDown leave)) := by
  unfold Center.thirdShapeAt at hsh
  cases d <;>
    simp only [hl, hb, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      Center.thirdBuyEvent, Center.thirdSellEvent] at hsh
  · exact ⟨hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2, hsh.2.1⟩
  · exact ⟨hsh.2.2.1, hsh.2.2.2.1, hsh.2.2.2.2, hsh.2.1⟩

theorem scanStepCand_cases {sp : ExpStartPolicy} {allow sameSide : Bool}
    {xs : List (Seg P)} {z : Center P} {k : Nat} {hit : ScanHit P}
    (hs : scanStepCand sp allow sameSide xs z k = some hit) :
    ∃ leave back, xs[k]? = some leave ∧ xs[k + 1]? = some back ∧
      hit.z = z ∧ hit.k = k ∧ hit.side = back.dir.flip ∧
      hit.cutEnd = (if (match back.dir.flip with
          | .up => decide (z.leavesUp leave)
          | .down => decide (z.leavesDown leave)) then k else k + 1) ∧
      ((hit.branch = .viaThird ∧ z.thirdAt hit.side xs k = true ∧
          hit.hasExp = hasExpFrom sameSide xs z hit.side (expSearchStart sp z k hit.cutEnd)) ∨
       (hit.branch = .viaExpand ∧ z.thirdAt hit.side xs k = false ∧
          allow = true ∧ gateB z k = true ∧ hit.hasExp = true ∧
          (match hit.side with
            | .up => z.core.hi < leave.range.hi
            | .down => leave.range.lo < z.core.lo) ∧
          hasExpFrom sameSide xs z hit.side (expSearchStart sp z k hit.cutEnd) = true)) := by
  unfold scanStepCand at hs
  cases hk : xs[k]? with
  | none => simp [hk] at hs
  | some leave =>
    cases hk1 : xs[k + 1]? with
    | none => simp [hk, hk1] at hs
    | some back =>
      simp only [hk, hk1, bind, Option.bind] at hs
      cases ht : z.thirdAt back.dir.flip xs k with
      | true =>
        simp only [ht, ↓reduceIte, Option.some.injEq] at hs
        subst hs
        refine ⟨leave, back, rfl, rfl, rfl, rfl, rfl, ?_, Or.inl ⟨rfl, ht, rfl⟩⟩
        cases back.dir.flip <;> rfl
      | false =>
        simp only [ht, Bool.false_eq_true, ↓reduceIte] at hs
        cases hd : back.dir.flip with
        | up =>
          rw [hd] at hs ht
          cases hgap : decide (z.leavesUp leave) with
          | true =>
            simp only [hgap, ↓reduceIte] at hs
            split at hs
            · rename_i hcond
              cases hs
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              exact ⟨leave, back, rfl, rfl, rfl, rfl, hd.symm, by simp [hd, hgap],
                Or.inr ⟨rfl, ht, hcond.1.1.1, hcond.1.1.2, rfl, by simpa [hd] using hcond.1.2, by simpa [hd, hgap] using hcond.2⟩⟩
            · cases hs
          | false =>
            simp only [hgap, Bool.false_eq_true, ↓reduceIte] at hs
            split at hs
            · rename_i hcond
              cases hs
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              exact ⟨leave, back, rfl, rfl, rfl, rfl, hd.symm, by simp [hd, hgap],
                Or.inr ⟨rfl, ht, hcond.1.1.1, hcond.1.1.2, rfl, by simpa [hd] using hcond.1.2, by simpa [hd, hgap] using hcond.2⟩⟩
            · cases hs
        | down =>
          rw [hd] at hs ht
          cases hgap : decide (z.leavesDown leave) with
          | true =>
            simp only [hgap, ↓reduceIte] at hs
            split at hs
            · rename_i hcond
              cases hs
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              exact ⟨leave, back, rfl, rfl, rfl, rfl, hd.symm, by simp [hd, hgap],
                Or.inr ⟨rfl, ht, hcond.1.1.1, hcond.1.1.2, rfl, by simpa [hd] using hcond.1.2, by simpa [hd, hgap] using hcond.2⟩⟩
            · cases hs
          | false =>
            simp only [hgap, Bool.false_eq_true, ↓reduceIte] at hs
            split at hs
            · rename_i hcond
              cases hs
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              exact ⟨leave, back, rfl, rfl, rfl, rfl, hd.symm, by simp [hd, hgap],
                Or.inr ⟨rfl, ht, hcond.1.1.1, hcond.1.1.2, rfl, by simpa [hd] using hcond.1.2, by simpa [hd, hgap] using hcond.2⟩⟩
            · cases hs

theorem scanHitCand?_some_props {sp : ExpStartPolicy} {cp : ClosurePolicy} {sameSide : Bool}
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (h : scanHitCand? sp cp sameSide xs seed req = some hit) :
    Center.window? xs seed (seed + extRun xs seed) = some hit.z ∧
    (∃ next, xs[hit.z.stop]? = some next ∧ ¬ hit.z.extendsWith next) ∧
    hit.z.stop - 1 ≤ hit.k ∧
    ∃ allow, scanStepCand sp allow sameSide xs hit.z hit.k = some hit := by
  unfold scanHitCand? at h
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => simp [hw] at h
  | some z =>
    simp only [hw, bind, Option.bind] at h
    cases hn : xs[z.stop]? with
    | none => simp [hn] at h
    | some next =>
      simp only [hn] at h
      by_cases hext : z.extendsWith next
      · simp [hext] at h
      · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte] at h
        have extract_from_find : ∀ {allow : Bool},
            ((List.range (xs.length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
              (scanStepCand sp allow sameSide xs z) = some hit →
            some z = some hit.z ∧
            (∃ next, xs[hit.z.stop]? = some next ∧ ¬ hit.z.extendsWith next) ∧
            hit.z.stop - 1 ≤ hit.k ∧
            ∃ a, scanStepCand sp a sameSide xs hit.z hit.k = some hit := by
          intro allow hfind
          obtain ⟨k, hk_mem, hstep⟩ := List.exists_of_findSome?_eq_some hfind
          obtain ⟨d, _, rfl⟩ := List.mem_map.mp hk_mem
          obtain ⟨_, _, _, _, hz, hk, _, _, _⟩ := scanStepCand_cases hstep
          rw [hz, hk]
          exact ⟨rfl, ⟨next, hn, hext⟩, by omega, allow, hstep⟩
        cases cp with
        | current => exact extract_from_find h
        | requireThird => exact extract_from_find h
        | thirdFirst =>
          cases h1 : ((List.range (xs.length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
              (scanStepCand sp false sameSide xs z) with
          | some h0 =>
            rw [h1] at h
            change some h0 = some hit at h
            cases h
            exact extract_from_find h1
          | none =>
            rw [h1] at h
            change (if !req then ((List.range (xs.length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
              (scanStepCand sp true sameSide xs z) else none) = some hit at h
            split at h
            · exact extract_from_find h
            · cases h

/-- 关键几何定理：任意候选、任意段列上，只要 `scanStepCand` 在 `k ≥ z.stop - 1` 命中，
    必有 `hit.cutEnd = z.stop`、`z.start + 3 ≤ hit.k`、`hit.k ≤ z.stop`、`hit.cutEnd < xs.length` 且 `z.stop ≤ expSearchStart`。 -/
theorem scanStepCand_hit_geometry {sp : ExpStartPolicy} {allow sameSide : Bool}
    {xs : List (Seg P)} {seed k : Nat} {z : Center P} {next : Seg P} {hit : ScanHit P}
    (hw : Center.window? xs seed (seed + extRun xs seed) = some z)
    (hn : xs[z.stop]? = some next) (hne : ¬ z.extendsWith next)
    (hk_ge : z.stop - 1 ≤ k)
    (hs : scanStepCand sp allow sameSide xs z k = some hit) :
    hit.z = z ∧ hit.k = k ∧ z.start + 3 ≤ k ∧ k ≤ z.stop ∧
    hit.cutEnd = z.stop ∧ k + 1 < xs.length ∧ z.stop ≤ expSearchStart sp z k hit.cutEnd := by
  obtain ⟨hstart, hstop, hge3, hlelen, hcov⟩ := window_props hw
  rw [← hstop, ← hstart] at hcov
  obtain ⟨leave, back, hl, hb, hz, hk, hside, hcut, hbr⟩ := scanStepCand_cases hs
  have hklen : k + 1 < xs.length := (List.getElem?_eq_some_iff.mp hb).1
  have ⟨hk_lo, hk_hi⟩ : z.start + 3 ≤ k ∧ k ≤ z.stop := by
    rcases hbr with ⟨_, ht, _⟩ | ⟨_, _, _, hgate, _, _, _⟩
    · obtain ⟨h3, hmem, _⟩ := thirdAt_info ht
      exact ⟨h3, by omega⟩
    · exact ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp hgate).2,
             of_decide_eq_true (Bool.and_eq_true_iff.mp hgate).1⟩
  have hcut_eq : hit.cutEnd = z.stop := by
    have hcases : k = z.stop - 1 ∨ k = z.stop := by omega
    rcases hcases with rfl | rfl
    · have hm : leave ∈ z.cover := cover_getElem_mem hcov (by omega) (by omega) hl
      have ⟨hnu, hnd⟩ := not_leaves_of_overlaps (cover_overlaps hm)
      rw [hcut]
      cases back.dir.flip <;> simp [hnu, hnd] <;> omega
    · rw [hn] at hl; cases hl
      have hdisj := disj_of_not_extends hne
      rw [hcut]
      have hgap_true : (match back.dir.flip with
          | .up => decide (z.leavesUp next)
          | .down => decide (z.leavesDown next)) = true := by
        rcases hbr with ⟨_, ht, _⟩ | ⟨_, _, _, _, _, hcr, _⟩
        · rw [hside] at ht
          have hsh := (thirdAt_info ht).2.2
          have hinfo := thirdShapeAt_cross_gap hn hb hsh
          cases hd : back.dir.flip with
          | up =>
            rw [hd] at hsh
            have hi := thirdShapeAt_cross_gap hn hb hsh
            rcases hi.2.2.2 with hcontra | ⟨_, hlu⟩
            · omega
            · exact decide_eq_true hlu
          | down =>
            rw [hd] at hsh
            have hi := thirdShapeAt_cross_gap hn hb hsh
            rcases hi.2.2.2 with hcontra | ⟨_, hld⟩
            · omega
            · exact decide_eq_true hld
        · rw [hside] at hcr
          cases hd : back.dir.flip with
          | up =>
            rw [hd] at hcr
            rcases hdisj with hlu | hld
            · exact decide_eq_true hlu
            · exact False.elim (not_lt_of_ge ((le_of_lt hld).trans z.core.ordered) hcr)
          | down =>
            rw [hd] at hcr
            rcases hdisj with hlu | hld
            · exact False.elim (not_lt_of_ge (z.core.ordered.trans (le_of_lt hlu)) hcr)
            · exact decide_eq_true hld
      rw [hgap_true]; rfl
  have hstart_ge : z.stop ≤ expSearchStart sp z k hit.cutEnd := by
    rw [hcut_eq]
    cases sp <;> (simp only [expSearchStart]; omega)
  exact ⟨hz, hk, hk_lo, hk_hi, hcut_eq, hklen, hstart_ge⟩

private theorem takeWhile_append_stop {α : Type _} (p : α → Bool) (l rest : List α) (x : α)
    (hall : ∀ a ∈ l, p a = true) (hx : p x = false) :
    (l ++ x :: rest).takeWhile p = l := by
  induction l with
  | nil => simp [hx]
  | cons a t ih =>
    simp only [List.cons_append, List.takeWhile_cons, hall a (by simp), ↓reduceIte]
    rw [ih (fun b hb => hall b (by simp [hb]))]

theorem extRun_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys) {seed : Nat} {z : Center P}
    {next : Seg P}
    (hw : Center.window? xs seed (seed + extRun xs seed) = some z)
    (hn : xs[z.stop]? = some next) (hne : ¬ z.extendsWith next) :
    extRun ys seed = extRun xs seed ∧
    Center.window? ys seed (seed + extRun ys seed) = some z ∧
    ys[z.stop]? = some next := by
  obtain ⟨hstart, hstop, hge3, hlelen, hcov⟩ := window_props hw
  have hnext_lt : z.stop < xs.length := (List.getElem?_eq_some_iff.mp hn).1
  obtain ⟨tail, rfl⟩ := hpre
  have hnext_y : (xs ++ tail)[z.stop]? = some next := by
    rw [List.getElem?_append_left hnext_lt, hn]
  have hdrop_x : xs.drop seed = z.a :: z.b :: z.c :: (z.more ++ next :: xs.drop (z.stop + 1)) := by
    have h1 : xs.drop seed = (xs.drop seed).take (z.stop - seed) ++ (xs.drop seed).drop (z.stop - seed) :=
      (List.take_append_drop (z.stop - seed) (xs.drop seed)).symm
    have h2 : (xs.drop seed).take (z.stop - seed) = z.cover := by
      have : z.stop - seed = extRun xs seed := by omega
      rw [this]; simpa [List.extract] using hcov
    have h3 : (xs.drop seed).drop (z.stop - seed) = next :: xs.drop (z.stop + 1) := by
      rw [List.drop_drop, show seed + (z.stop - seed) = z.stop by omega,
          List.drop_eq_getElem_cons hnext_lt]
      have hget : xs[z.stop] = next := Option.some.inj ((List.getElem?_eq_getElem hnext_lt).symm.trans hn)
      rw [hget]
    rw [h1, h2, h3]
    rfl
  have hdrop_y : (xs ++ tail).drop seed =
      z.a :: z.b :: z.c :: (z.more ++ next :: (xs.drop (z.stop + 1) ++ tail)) := by
    rw [List.drop_append_of_le_length (by omega), hdrop_x]
    simp [List.append_assoc]
  have hext_eq : extRun (xs ++ tail) seed = extRun xs seed := by
    unfold extRun
    rw [hdrop_x, hdrop_y]
    simp only [z.seed, ↓reduceDIte]
    congr 1
    have hall : ∀ s ∈ z.more, decide (overlaps (⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ : Bar P) s.range) = true :=
      fun s hs => decide_eq_true (z.extension s hs)
    have hfx : decide (overlaps (⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ : Bar P) next.range) = false :=
      decide_eq_false hne
    rw [takeWhile_append_stop _ z.more _ next hall hfx,
        takeWhile_append_stop _ z.more _ next hall hfx]
  have hwy : Center.window? (xs ++ tail) seed (seed + extRun (xs ++ tail) seed) = some z := by
    rw [hext_eq, window?_prefix ⟨tail, rfl⟩ (by omega), hw]
  exact ⟨hext_eq, hwy, hnext_y⟩

/-- 定理（离线切点恒等最大前枢终点）：任意候选在任意段列上离线命中，块尾恒为 `seed + extRun xs seed`。 -/
theorem cand_cutEnd_eq_extStop_offline (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (h : scanHitCand? sp cp sameSide xs seed req = some hit) :
    hit.cutEnd = seed + extRun xs seed ∧
    seed + 3 ≤ hit.cutEnd ∧ hit.cutEnd < xs.length := by
  obtain ⟨hw, ⟨next, hn, hne⟩, hk_ge, allow, hstep⟩ := scanHitCand?_some_props h
  obtain ⟨_, _, _, _, hcut, hklen, _⟩ := scanStepCand_hit_geometry hw hn hne hk_ge hstep
  obtain ⟨hstart, hstop, hge3, _, _⟩ := window_props hw
  refine ⟨hcut.trans hstop, by omega, ?_⟩
  have hnext_lt : hit.z.stop < xs.length := (List.getElem?_eq_some_iff.mp hn).1
  omega

/-- 定理（在线切点恒等最大前枢终点）：任意候选在任意段列上在线命中，块尾恒为全列最大前枢终点 `seed + extRun xs seed`。 -/
theorem cand_cutEnd_eq_extStop_online (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {t : Nat} {hit : ScanHit P}
    (h : onlineScanHitCand? sp cp sameSide xs seed req = some (t, hit)) :
    hit.cutEnd = seed + extRun xs seed ∧
    seed + 3 ≤ hit.cutEnd ∧ hit.cutEnd < xs.length ∧ t ≤ xs.length := by
  unfold onlineScanHitCand? at h
  obtain ⟨t', ht_mem, ht_hit⟩ := List.exists_of_findSome?_eq_some h
  have ht_le : t' ≤ xs.length := by
    have := List.mem_range.mp ht_mem; omega
  obtain ⟨h', hh', heq⟩ := Option.map_eq_some_iff.mp ht_hit
  cases heq
  obtain ⟨hw, ⟨next, hn, hne⟩, hk_ge, allow, hstep⟩ := scanHitCand?_some_props hh'
  obtain ⟨_, _, _, _, hcut, _, _⟩ := scanStepCand_hit_geometry hw hn hne hk_ge hstep
  obtain ⟨hext_eq, _, _⟩ := extRun_prefix_eq (List.take_prefix t xs) hw hn hne
  obtain ⟨hstart, hstop, hge3, _, _⟩ := window_props hw
  have hnext_lt : hit.z.stop < (xs.take t).length := (List.getElem?_eq_some_iff.mp hn).1
  have hlen_le : (xs.take t).length ≤ xs.length := by simp
  exact ⟨by rw [hcut, hstop, hext_eq], by rw [hcut, hstop]; omega, by omega, ht_le⟩

/-- 推论：任意两个候选若在同一 `(xs, i)` 上均成块，则块尾必然相等。 -/
theorem cand_agree_when_both_some
    (sp1 : ExpStartPolicy) (cp1 : ClosurePolicy) (ss1 : Bool)
    (sp2 : ExpStartPolicy) (cp2 : ClosurePolicy) (ss2 : Bool)
    {xs : List (Seg P)} {i j1 j2 : Nat}
    (h1 : completesCand sp1 cp1 ss1 xs i j1 = true)
    (h2 : completesCand sp2 cp2 ss2 xs i j2 = true) :
    j1 = j2 := by
  unfold completesCand at h1 h2
  cases hs : firstSeedFrom xs i with
  | none => simp [hs] at h1
  | some seed =>
    simp only [hs, beq_iff_eq] at h1 h2
    unfold firstOnlineBreakOrExpandCand? at h1 h2
    cases ho1 : onlineScanHitCand? sp1 cp1 ss1 xs seed false with
    | none => simp [ho1] at h1
    | some p1 =>
      cases ho2 : onlineScanHitCand? sp2 cp2 ss2 xs seed false with
      | none => simp [ho2] at h2
      | some p2 =>
        simp only [ho1, Option.map_some, Option.some.injEq] at h1
        simp only [ho2, Option.map_some, Option.some.injEq] at h2
        have e1 := (cand_cutEnd_eq_extStop_online sp1 cp1 ss1 ho1).1
        have e2 := (cand_cutEnd_eq_extStop_online sp2 cp2 ss2 ho2).1
        omega

end CoreHelpers

section BaselineAndReductions

variable {P : Type u} [LinearOrder P]

/-- 基线参数化实例与主干 `firstBreakOrExpand?` 逐点相等（`Type 0`）。 -/
theorem cand_baseline_eq_firstBreak {A : Type} [LinearOrder A] (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstBreakOrExpandCand? .afterK .current false xs seed req =
      firstBreakOrExpand? xs seed req := by
  rw [firstBreakOrExpandB_eq_scanHitB]
  unfold firstBreakOrExpandCand?
  congr 1
/-- 基线参数化在线实例与主干 `firstOnlineBreakOrExpand?` 逐点相等（`Type 0`）。 -/
theorem cand_baseline_eq_firstOnline {A : Type} [LinearOrder A] (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpandCand? .afterK .current false xs seed req =
      firstOnlineBreakOrExpand? xs seed req := by
  unfold firstOnlineBreakOrExpandCand? onlineScanHitCand? firstOnlineBreakOrExpand?
  have hmap : ∀ (l : List Nat),
      (l.findSome? fun t => (scanHitCand? .afterK .current false (xs.take t) seed req).map (fun h => (t, h))).map
        (fun p => (p.2.cutEnd, p.2.hasExp)) =
      l.findSome? (fun t => firstBreakOrExpand? (xs.take t) seed req) := by
    intro l
    induction l with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.findSome?_cons]
      have h1 := cand_baseline_eq_firstBreak (xs.take t) seed req
      unfold firstBreakOrExpandCand? at h1
      rw [← h1]
      cases scanHitCand? .afterK .current false (xs.take t) seed req with
      | none => simpa using ih
      | some h => rfl
  exact hmap (List.range (xs.length + 1))

/-- 基线 `completesCand` 与主干 `completesUncapped` 逐点相等（`Type 0`）。 -/
theorem completesCand_baseline_eq {A : Type} [LinearOrder A] (xs : List (Seg A)) (i j : Nat) :
    completesCand .afterK .current false xs i j = completesUncapped xs i j := by
  unfold completesCand completesUncapped
  cases firstSeedFrom xs i with
  | none => rfl
  | some seed => dsimp only; rw [cand_baseline_eq_firstOnline]

/-- 基线 `ruleC0`（在 `Type 0`）与主干 `noCapRule` 的 `rank` 和 `confirmed` 逐点相等。 -/
theorem ruleC0_eq_noCapRule {A : Type} [LinearOrder A] (k : Nat) (xs : List (Seg A))
    (past : List Nat) (i j : Nat) :
    (ruleC0.{0}).rank k xs past i j = noCapRule.rank k xs past i j ∧
    (ruleC0.{0}).confirmed k xs past i j = noCapRule.confirmed k xs past i j := by
  have h := completesCand_baseline_eq xs i j
  simp [ruleC0, candRule, noCapRule, h]

/-! ### 归并定理一：`fromStop` ≡ `fromCutEnd`（离线、在线、块规则全同） -/

private theorem step_fromStop_eq_fromCutEnd {xs : List (Seg P)} {z : Center P} {i j k : Nat} {nxt : Seg P}
    (hw : Center.window? xs i j = some z) (hn : xs[z.stop]? = some nxt)
    (hne : ¬ z.extendsWith nxt) (hk : z.stop - 1 ≤ k) (allow side : Bool) :
    scanStepCand .fromStop allow side xs z k = scanStepCand .fromCutEnd allow side xs z k := by
  cases hl : xs[k]? with
  | none => simp [scanStepCand, hl]
  | some l =>
    cases hb : xs[k + 1]? with
    | none => simp [scanStepCand, hl, hb]
    | some b =>
      simp only [scanStepCand, hl, hb, bind, Option.bind]
      obtain ⟨hstart, hstop, hge3, _, hcov⟩ := window_props hw
      rw [← hstart, ← hstop] at hcov
      by_cases h1 : k + 1 = z.stop
      · have hm : l ∈ z.cover := cover_getElem_mem hcov (by omega) (by omega) hl
        have ⟨hu', hd'⟩ := not_leaves_of_overlaps (cover_overlaps hm)
        cases b.dir.flip <;> simp [expSearchStart, hu', hd', h1]
      · by_cases h2 : k = z.stop
        · rw [h2, hn] at hl
          cases hl
          have disj := disj_of_not_extends hne
          cases d : b.dir.flip with
          | up =>
            by_cases hg : z.leavesUp nxt
            · simp [expSearchStart, hg, h2]
            · have hd := disj.resolve_left hg
              have nc : ¬ z.core.hi < nxt.range.hi := not_lt_of_ge ((le_of_lt hd).trans z.core.ordered)
              have ht : z.thirdAt .up xs k = false := by
                cases hh : z.thirdAt .up xs k with
                | false => rfl
                | true =>
                  have hinfo := thirdShapeAt_cross_gap (by rwa [h2]) hb (thirdAt_info hh).2.2
                  exact (nc hinfo.1).elim
              simp [ht, nc]
          | down =>
            by_cases hg : z.leavesDown nxt
            · simp [expSearchStart, hg, h2]
            · have hu := disj.resolve_right hg
              have nc : ¬ nxt.range.lo < z.core.lo := not_lt_of_ge (z.core.ordered.trans (le_of_lt hu))
              have ht : z.thirdAt .down xs k = false := by
                cases hh : z.thirdAt .down xs k with
                | false => rfl
                | true =>
                  have hinfo := thirdShapeAt_cross_gap (by rwa [h2]) hb (thirdAt_info hh).2.2
                  exact (nc hinfo.1).elim
              simp [ht, nc]
        · have high : ¬ k ≤ z.stop := by omega
          have ht : z.thirdAt b.dir.flip xs k = false := by
            cases hh : z.thirdAt b.dir.flip xs k with
            | false => rfl
            | true =>
              have hmem := (thirdAt_info hh).2.1
              omega
          simp [ht, gateB, high]

/-- 归并定理 1（离线）：`fromStop` 与 `fromCutEnd` 对任意段列、闭合策略、同侧开关逐点相等。 -/
theorem start_fromStop_eq_fromCutEnd (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    scanHitCand? .fromStop cp sameSide xs seed req =
      scanHitCand? .fromCutEnd cp sameSide xs seed req := by
  unfold scanHitCand?
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    cases hn : xs[z.stop]? with
    | none => simp [hn]
    | some nxt =>
      by_cases hne : z.extendsWith nxt
      · simp only [bind, Option.bind, hn, decide_eq_true hne, ↓reduceIte]
      · simp only [bind, Option.bind, hn, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
        have go (a : Bool) := findSome?_congr ((List.range (xs.length - (z.stop - 1))).map (z.stop - 1 + ·))
          (scanStepCand .fromStop a sameSide xs z) (scanStepCand .fromCutEnd a sameSide xs z) (by
            intro k hk
            obtain ⟨v, _, rfl⟩ := List.mem_map.mp hk
            exact step_fromStop_eq_fromCutEnd hw hn hne (by omega) a sameSide)
        cases cp <;> simp only [go]

/-- 归并定理 1（在线）：`fromStop` 与 `fromCutEnd` 在线逐点相等。 -/
theorem start_fromStop_eq_fromCutEnd_online (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    onlineScanHitCand? .fromStop cp sameSide xs seed req =
      onlineScanHitCand? .fromCutEnd cp sameSide xs seed req := by
  simp only [onlineScanHitCand?, start_fromStop_eq_fromCutEnd]

/-- 归并定理 1（块规则）：`completesCand .fromStop` 与 `completesCand .fromCutEnd` 逐点相等。 -/
theorem completesCand_fromStop_eq_fromCutEnd (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg P)) (i j : Nat) :
    completesCand .fromStop cp sameSide xs i j =
      completesCand .fromCutEnd cp sameSide xs i j := by
  simp only [completesCand, firstOnlineBreakOrExpandCand?, start_fromStop_eq_fromCutEnd_online]

/-! ### 归并定理二：`thirdFirst` ≡ `current`（在线与块规则全同） -/

private theorem findSome?_range_eq_of_first {α : Type _} {f g : Nat → Option α} (N : Nat)
    (h : ∀ t < N, (∀ s < t, f s = none ∧ g s = none) → f t = g t) :
    (List.range N).findSome? f = (List.range N).findSome? g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.findSome?_append, List.findSome?_append]
    have hprev := ih (fun t ht hpre => h t (Nat.lt_succ_of_lt ht) hpre)
    rw [hprev]
    cases hg : (List.range n).findSome? g with
    | some v => rfl
    | none =>
      have hf : (List.range n).findSome? f = none := hprev.trans hg
      have hall : ∀ s < n, f s = none ∧ g s = none := by
        intro s hs
        have hmem : s ∈ List.range n := List.mem_range.mpr hs
        exact ⟨List.findSome?_eq_none_iff.mp hf s hmem, List.findSome?_eq_none_iff.mp hg s hmem⟩
      have hfg := h n (Nat.lt_succ_self n) hall
      simp only [List.findSome?_cons, List.findSome?_nil, Option.none_or, hfg]

private theorem thirdShapeAt_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {d : Dir} {k : Nat}
    (hz : z.stop ≤ xs.length) (hk : k + 1 < xs.length) :
    z.thirdShapeAt d ys k = z.thirdShapeAt d xs k := by
  unfold Center.thirdShapeAt
  rw [extract_prefix hpre hz]
  obtain ⟨t, rfl⟩ := hpre
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left hk]

theorem thirdAt_prefix_eq {xs ys : List (Seg P)} (hpre : xs <+: ys)
    {z : Center P} {d : Dir} {k : Nat}
    (hz : z.stop ≤ xs.length) (hk : k + 1 < xs.length) :
    z.thirdAt d ys k = z.thirdAt d xs k := by
  unfold Center.thirdAt Center.firstShapeIndex?
  by_cases h1 : k = z.stop - 1
  · subst h1
    have hsh := thirdShapeAt_prefix_eq hpre (z := z) (d := d) (k := z.stop - 1) hz hk
    simp only [List.find?_cons, hsh]
    cases z.thirdShapeAt d xs (z.stop - 1) with
    | true => rfl
    | false =>
      have hne : z.stop - 1 ≠ z.stop := by
        have : 3 ≤ z.stop := by unfold Center.stop Center.cover; simp; omega
        omega
      have hne' : z.stop ≠ z.stop - 1 := Ne.symm hne
      cases z.thirdShapeAt d ys z.stop <;> cases z.thirdShapeAt d xs z.stop <;> simp [hne']
  · by_cases h2 : k = z.stop
    · subst h2
      have hz3 : 3 ≤ z.stop := by unfold Center.stop Center.cover; simp; omega
      have hsh1 := thirdShapeAt_prefix_eq hpre (z := z) (d := d) (k := z.stop - 1) hz (by omega)
      have hsh2 := thirdShapeAt_prefix_eq hpre (z := z) (d := d) (k := z.stop) hz hk
      simp only [List.find?_cons, List.find?_nil, hsh1, hsh2]
    · have hf1 : ([z.stop - 1, z.stop].find? (z.thirdShapeAt d ys) == some k) = false := by
        cases hq : [z.stop - 1, z.stop].find? (z.thirdShapeAt d ys) with
        | none => rfl
        | some v =>
          have hm := List.mem_of_find?_eq_some hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          have : v ≠ k := by omega
          simp [this]
      have hf2 : ([z.stop - 1, z.stop].find? (z.thirdShapeAt d xs) == some k) = false := by
        cases hq : [z.stop - 1, z.stop].find? (z.thirdShapeAt d xs) with
        | none => rfl
        | some v =>
          have hm := List.mem_of_find?_eq_some hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          have : v ≠ k := by omega
          simp [this]
      rw [hf1, hf2]

theorem hasExpFrom_false_of_short (sameSide : Bool) {xs : List (Seg P)} {z : Center P}
    {side : Dir} {start : Nat} (hshort : xs.length < start + 3) :
    hasExpFrom sameSide xs z side start = false := by
  unfold hasExpFrom
  cases hf : firstSeedFrom xs start with
  | none => rfl
  | some n =>
    exfalso
    have hi := firstSeedFrom_info hf
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hi.2.1
    have hle := (window?_le_len hw).2
    omega

theorem scanStepCand_short_eq_false {sp : ExpStartPolicy} {sameSide : Bool}
    {xs : List (Seg P)} {seed k : Nat} {z : Center P} {next : Seg P}
    (hw : Center.window? xs seed (seed + extRun xs seed) = some z)
    (hn : xs[z.stop]? = some next) (hne : ¬ z.extendsWith next)
    (hk_ge : z.stop - 1 ≤ k) (hshort : xs.length < z.stop + 3) :
    scanStepCand sp true sameSide xs z k = scanStepCand sp false sameSide xs z k := by
  cases hs : scanStepCand sp true sameSide xs z k with
  | none =>
    cases hs2 : scanStepCand sp false sameSide xs z k with
    | none => rfl
    | some h2 =>
      obtain ⟨l, b, hl, hb, _, _, hside, _, hbr⟩ := scanStepCand_cases hs2
      rcases hbr with ⟨_, ht, _⟩ | ⟨_, _, hf, _, _, _, _⟩
      · rw [hside] at ht
        unfold scanStepCand at hs
        simp [hl, hb, ht] at hs
      · cases hf
  | some h1 =>
    obtain ⟨l, b, hl, hb, _, _, hside, _, hbr⟩ := scanStepCand_cases hs
    rcases hbr with ⟨_, ht, _⟩ | ⟨_, _, _, _, _, _, hexp⟩
    · rw [hside] at ht
      unfold scanStepCand at hs ⊢
      simp only [hl, hb, bind, Option.bind, ht, ↓reduceIte] at hs ⊢
      exact hs.symm
    · exfalso
      have hgeom := scanStepCand_hit_geometry hw hn hne hk_ge hs
      have hf := hasExpFrom_false_of_short sameSide (xs := xs) (z := z) (side := h1.side)
        (start := expSearchStart sp z k h1.cutEnd) (by omega)
      rw [hf] at hexp
      cases hexp

theorem viaThird_triggers_at_k_add_two {sp : ExpStartPolicy} {sameSide : Bool}
    {xs : List (Seg P)} {seed k : Nat} {z : Center P} {next : Seg P} {hit : ScanHit P}
    (hw : Center.window? xs seed (seed + extRun xs seed) = some z)
    (hn : xs[z.stop]? = some next) (hne : ¬ z.extendsWith next)
    (hstep : scanStepCand sp false sameSide xs z k = some hit) :
    ∃ h', scanStepCand sp false sameSide (xs.take (k + 2)) z k = some h' ∧
      Center.window? (xs.take (k + 2)) seed (seed + extRun (xs.take (k + 2)) seed) = some z ∧
      (xs.take (k + 2))[z.stop]? = some next ∧
      k + 2 ≤ xs.length ∧ z.stop - 1 ≤ k ∧ k ≤ z.stop := by
  obtain ⟨l, b, hl, hb, hz, hk, hside, hcut, hbr⟩ := scanStepCand_cases hstep
  rcases hbr with ⟨_, ht, _⟩ | ⟨_, _, hf, _, _, _, _⟩
  · have hinfo := thirdAt_info ht
    have hk_le_stop : k ≤ z.stop := by omega
    have hk_ge_stop : z.stop - 1 ≤ k := by omega
    have hk2_le : k + 2 ≤ xs.length := by
      have := (List.getElem?_eq_some_iff.mp hb).1; omega
    have hstop_lt : z.stop < k + 2 := by omega
    have hpre : xs.take (k + 2) <+: xs := List.take_prefix (k + 2) xs
    have hlen_tk : (xs.take (k + 2)).length = k + 2 := by simp [hk2_le]
    have hstop_le_tk : z.stop ≤ (xs.take (k + 2)).length := by omega
    have hnext_tk : (xs.take (k + 2))[z.stop]? = some next := by
      rw [List.getElem?_take_of_lt hstop_lt, hn]
    have hl_tk : (xs.take (k + 2))[k]? = some l := by
      rw [List.getElem?_take_of_lt (by omega), hl]
    have hb_tk : (xs.take (k + 2))[k + 1]? = some b := by
      rw [List.getElem?_take_of_lt (by omega), hb]
    have ht_tk : z.thirdAt b.dir.flip (xs.take (k + 2)) k = true := by
      rw [← thirdAt_prefix_eq hpre hstop_le_tk (by omega), ← hside]
      exact ht
    have hdrop_tk : (xs.take (k + 2)).drop seed =
        z.a :: z.b :: z.c :: (z.more ++ next :: (xs.take (k + 2)).drop (z.stop + 1)) := by
      obtain ⟨hstart, hstop, _, _, hcov⟩ := window_props hw
      have h1 : (xs.take (k + 2)).drop seed =
          ((xs.take (k + 2)).drop seed).take (z.stop - seed) ++
          ((xs.take (k + 2)).drop seed).drop (z.stop - seed) :=
        (List.take_append_drop (z.stop - seed) ((xs.take (k + 2)).drop seed)).symm
      have h2 : ((xs.take (k + 2)).drop seed).take (z.stop - seed) = z.cover := by
        have heq : (xs.take (k + 2)).extract seed z.stop = xs.extract seed z.stop :=
          (extract_prefix hpre hstop_le_tk).symm
        have hcov' : xs.extract seed z.stop = z.cover := by rw [hstop]; exact hcov
        simpa [List.extract] using heq.trans hcov'
      have h3 : ((xs.take (k + 2)).drop seed).drop (z.stop - seed) =
          next :: (xs.take (k + 2)).drop (z.stop + 1) := by
        rw [List.drop_drop, show seed + (z.stop - seed) = z.stop by omega,
            List.drop_eq_getElem_cons (by omega)]
        have hget : (xs.take (k + 2))[z.stop]'(by omega) = next :=
          Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hnext_tk)
        rw [hget]
      rw [h1, h2, h3]; rfl
    have hext_tk : extRun (xs.take (k + 2)) seed = extRun xs seed := by
      obtain ⟨hstart, hstop, _, _, hcov⟩ := window_props hw
      have hdrop_x : xs.drop seed = z.a :: z.b :: z.c :: (z.more ++ next :: xs.drop (z.stop + 1)) := by
        have h1 : xs.drop seed = (xs.drop seed).take (z.stop - seed) ++ (xs.drop seed).drop (z.stop - seed) :=
          (List.take_append_drop (z.stop - seed) (xs.drop seed)).symm
        have h2 : (xs.drop seed).take (z.stop - seed) = z.cover := by
          have : z.stop - seed = extRun xs seed := by omega
          rw [this]; simpa [List.extract] using hcov
        have hnext_lt : z.stop < xs.length := (List.getElem?_eq_some_iff.mp hn).1
        have h3 : (xs.drop seed).drop (z.stop - seed) = next :: xs.drop (z.stop + 1) := by
          rw [List.drop_drop, show seed + (z.stop - seed) = z.stop by omega,
              List.drop_eq_getElem_cons hnext_lt]
          have hget : xs[z.stop] = next := Option.some.inj ((List.getElem?_eq_getElem hnext_lt).symm.trans hn)
          rw [hget]
        rw [h1, h2, h3]; rfl
      unfold extRun
      rw [hdrop_tk, hdrop_x]
      simp only [z.seed, ↓reduceDIte]
      congr 1
      have hall : ∀ s ∈ z.more, decide (overlaps (⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ : Bar P) s.range) = true :=
        fun s hs => decide_eq_true (z.extension s hs)
      have hfx : decide (overlaps (⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ : Bar P) next.range) = false :=
        decide_eq_false hne
      rw [takeWhile_append_stop _ z.more _ next hall hfx,
          takeWhile_append_stop _ z.more _ next hall hfx]
    have hw_tk : Center.window? (xs.take (k + 2)) seed (seed + extRun (xs.take (k + 2)) seed) = some z := by
      obtain ⟨_, hstop, _, _, _⟩ := window_props hw
      rw [hext_tk, ← window?_prefix hpre (by omega), hw]
    have hstep_tk : ∃ h', scanStepCand sp false sameSide (xs.take (k + 2)) z k = some h' := by
      unfold scanStepCand
      simp only [hl_tk, hb_tk, bind, Option.bind, ht_tk, ↓reduceIte]
      exact ⟨_, rfl⟩
    obtain ⟨h', hh'⟩ := hstep_tk
    exact ⟨h', hh', hw_tk, hnext_tk, hk2_le, hk_ge_stop, hk_le_stop⟩
  · cases hf

/-- 归并定理 2（在线）：`thirdFirst` 与 `current` 对任意起点策略、同侧开关、任意段列在线逐点相等。 -/
theorem online_thirdFirst_eq_current (sp : ExpStartPolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    onlineScanHitCand? sp .thirdFirst sameSide xs seed req =
      onlineScanHitCand? sp .current sameSide xs seed req := by
  unfold onlineScanHitCand?
  apply findSome?_range_eq_of_first
  intro t ht hall
  have htake_le : t ≤ xs.length := by omega
  congr 1
  unfold scanHitCand?
  cases hw : Center.window? (xs.take t) seed (seed + extRun (xs.take t) seed) with
  | none => rfl
  | some z =>
    simp only [bind, Option.bind]
    cases hn : (xs.take t)[z.stop]? with
    | none => rfl
    | some next =>
      by_cases hext : z.extendsWith next
      · simp [hext]
      · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte]
        set ks := (List.range ((xs.take t).length - (z.stop - 1))).map (z.stop - 1 + ·)
        cases h3 : ks.findSome? (scanStepCand sp false sameSide (xs.take t) z) with
        | none =>
          change (none <|> if !req then ks.findSome? (scanStepCand sp true sameSide (xs.take t) z) else none) =
            ks.findSome? (scanStepCand sp (!req) sameSide (xs.take t) z)
          cases req
          · rfl
          · simpa using h3.symm
        | some hhit =>
          change (some hhit <|> _) = ks.findSome? (scanStepCand sp (!req) sameSide (xs.take t) z)
          change some hhit = ks.findSome? (scanStepCand sp (!req) sameSide (xs.take t) z)
          obtain ⟨k, hk_mem, hstep⟩ := List.exists_of_findSome?_eq_some h3
          obtain ⟨h', hstep', hw', hn', hk2_le, hk_ge_s, hk_le_s⟩ :=
            viaThird_triggers_at_k_add_two hw hn hext hstep
          have ht_le_k2 : t ≤ k + 2 := by
            by_contra hgt
            have hlt : k + 2 < t := by omega
            have hnone := (hall (k + 2) hlt).1
            have htake_eq : (xs.take t).take (k + 2) = xs.take (k + 2) := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [htake_eq] at hstep' hw' hn'
            have hmem_k : k ∈ (List.range ((xs.take (k + 2)).length - (z.stop - 1))).map (z.stop - 1 + ·) := by
              have hlen2 : (xs.take (k + 2)).length = k + 2 := by simp; omega
              exact List.mem_map.mpr ⟨k - (z.stop - 1), List.mem_range.mpr (by omega), by omega⟩
            have hfind_ne : ((List.range ((xs.take (k + 2)).length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
                (scanStepCand sp false sameSide (xs.take (k + 2)) z) ≠ none := by
              intro hnil
              have := List.findSome?_eq_none_iff.mp hnil k hmem_k
              rw [hstep'] at this; cases this
            cases hff : ((List.range ((xs.take (k + 2)).length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
                (scanStepCand sp false sameSide (xs.take (k + 2)) z) with
            | none => exact hfind_ne hff
            | some h0 =>
              have hhit_t : scanHitCand? sp .thirdFirst sameSide (xs.take (k + 2)) seed req = some h0 := by
                unfold scanHitCand?
                simp only [hw', bind, Option.bind, hn', decide_eq_false hext, Bool.false_eq_true, ↓reduceIte, hff]
                rfl
              rw [hhit_t] at hnone
              cases hnone
          have hshort : (xs.take t).length < z.stop + 3 := by
            have : (xs.take t).length ≤ t := by simp
            omega
          cases req with
          | true => exact h3.symm
          | false =>
            have hcongr : ks.findSome? (scanStepCand sp true sameSide (xs.take t) z) =
                ks.findSome? (scanStepCand sp false sameSide (xs.take t) z) := by
              apply findSome?_congr
              intro m hm
              obtain ⟨d, _, rfl⟩ := List.mem_map.mp hm
              exact scanStepCand_short_eq_false hw hn hext (by omega) hshort
            simpa [hcongr] using h3.symm

/-- 归并定理 2（块规则）：`completesCand sp .thirdFirst` 与 `completesCand sp .current` 逐点相等。 -/
theorem completesCand_thirdFirst_eq_current (sp : ExpStartPolicy) (sameSide : Bool)
    (xs : List (Seg P)) (i j : Nat) :
    completesCand sp .thirdFirst sameSide xs i j =
      completesCand sp .current sameSide xs i j := by
  simp only [completesCand, firstOnlineBreakOrExpandCand?, online_thirdFirst_eq_current]

/-! ### 归并定理三：`requireThird` / 旧教义 S-3 在线唯一且与 `Center.destroyed` 等价 -/

private theorem findSome?_range_minimal {α : Type _} {f : Nat → Option α} {N : Nat} {v : α}
    (h : (List.range N).findSome? f = some v) :
    ∃ t < N, f t = some v ∧ ∀ s < t, f s = none := by
  induction N with
  | zero => simp at h
  | succ n ih =>
    rw [List.range_succ, List.findSome?_append] at h
    cases h1 : (List.range n).findSome? f with
    | some w =>
      rw [h1] at h
      cases h
      obtain ⟨t, ht, hft, hpre⟩ := ih h1
      exact ⟨t, Nat.lt_succ_of_lt ht, hft, hpre⟩
    | none =>
      rw [h1] at h
      simp only [List.findSome?_cons, List.findSome?_nil, Option.none_or] at h
      cases hfn : f n with
      | none => rw [hfn] at h; simp at h
      | some w =>
        rw [hfn] at h; simp at h; subst h
        refine ⟨n, Nat.lt_succ_self n, hfn, fun s hs => ?_⟩
        exact List.findSome?_eq_none_iff.mp h1 s (List.mem_range.mpr hs)

/-- `requireThird` 离线单步只走 `.viaThird`，其 `z, k, side, cutEnd, branch` 不依赖 `sp, sameSide`。 -/
private theorem scanStepCand_false_same_core (sp1 sp2 : ExpStartPolicy) (ss1 ss2 : Bool)
    (xs : List (Seg P)) (z : Center P) (k : Nat) :
    ((scanStepCand sp1 false ss1 xs z k).map (fun h => (h.z, h.k, h.side, h.cutEnd, h.branch))) =
    ((scanStepCand sp2 false ss2 xs z k).map (fun h => (h.z, h.k, h.side, h.cutEnd, h.branch))) := by
  unfold scanStepCand
  cases xs[k]? with
  | none => rfl
  | some l =>
    cases xs[k + 1]? with
    | none => rfl
    | some b =>
      simp only [bind, Option.bind]
      cases z.thirdAt b.dir.flip xs k with
      | true => rfl
      | false => rfl

theorem online_requireThird_short {sp : ExpStartPolicy} {sameSide : Bool}
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {t : Nat} {hit : ScanHit P}
    (h : onlineScanHitCand? sp .requireThird sameSide xs seed req = some (t, hit)) :
    t = hit.k + 2 ∧ hit.branch = .viaThird ∧ hit.hasExp = false := by
  unfold onlineScanHitCand? at h
  obtain ⟨t', ht', hm, hmin⟩ := findSome?_range_minimal h
  obtain ⟨h', hh', heq⟩ := Option.map_eq_some_iff.mp hm
  cases heq
  unfold scanHitCand? at hh'
  cases hw : Center.window? (xs.take t) seed (seed + extRun (xs.take t) seed) with
  | none => simp [hw] at hh'
  | some z =>
    simp only [hw, bind, Option.bind] at hh'
    cases hn : (xs.take t)[z.stop]? with
    | none => simp [hn] at hh'
    | some next =>
      simp only [hn] at hh'
      by_cases hext : z.extendsWith next
      · simp [hext] at hh'
      · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte] at hh'
        obtain ⟨k, hk_mem, hstep⟩ := List.exists_of_findSome?_eq_some hh'
        obtain ⟨l, b, hl, hb, hz, hk, hside, hcut, hbr⟩ := scanStepCand_cases hstep
        rcases hbr with ⟨hbr3, ht3, hhexp⟩ | ⟨_, _, hf, _, _, _, _⟩
        · obtain ⟨h0, hstep0, hw0, hn0, hk2_le, hk_ge_s, hk_le_s⟩ :=
            viaThird_triggers_at_k_add_two hw hn hext hstep
          have hk2_le_t : k + 2 ≤ t := by
            have := (List.getElem?_eq_some_iff.mp hb).1
            have : (xs.take t).length ≤ t := by simp
            omega
          have ht_le_k2 : t ≤ k + 2 := by
            by_contra hgt
            have hlt : k + 2 < t := by omega
            have hnone := hmin (k + 2) hlt
            have htk : (xs.take t).take (k + 2) = xs.take (k + 2) := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [htk] at hstep0 hw0 hn0
            have hlen2 : (xs.take (k + 2)).length = k + 2 := by
              have : k + 2 ≤ xs.length := by omega
              simp [this]
            have hmem_k : k ∈ (List.range ((xs.take (k + 2)).length - (z.stop - 1))).map (z.stop - 1 + ·) :=
              List.mem_map.mpr ⟨k - (z.stop - 1), List.mem_range.mpr (by omega), by omega⟩
            cases hff : ((List.range ((xs.take (k + 2)).length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
                (scanStepCand sp false sameSide (xs.take (k + 2)) z) with
            | none =>
              have := List.findSome?_eq_none_iff.mp hff k hmem_k
              rw [hstep0] at this; cases this
            | some hv =>
              have hhit_t : scanHitCand? sp .requireThird sameSide (xs.take (k + 2)) seed req = some hv := by
                unfold scanHitCand?
                simp only [hw0, bind, Option.bind, hn0, decide_eq_false hext, Bool.false_eq_true, ↓reduceIte, hff]
              rw [hhit_t] at hnone
              cases hnone
          have ht_eq : t = k + 2 := by omega
          have hgeom := scanStepCand_hit_geometry hw hn hext hk_ge_s hstep
          have hshort : (xs.take t).length < expSearchStart sp z k hit.cutEnd + 3 := by
            have : (xs.take t).length ≤ t := by simp
            omega
          have hhf : hasExpFrom sameSide (xs.take t) z hit.side (expSearchStart sp z k hit.cutEnd) = false :=
            hasExpFrom_false_of_short sameSide hshort
          rw [← hk] at ht_eq
          exact ⟨ht_eq, hbr3, by rw [hhexp, hhf]⟩
        · cases hf

/-- 归并定理 3（在线）：`requireThird`（旧教义 S-3）在线命中与起扫策略 `sp`、同侧开关 `sameSide` 及 `req` 全部无关。 -/
theorem online_requireThird_indep (sp : ExpStartPolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    onlineScanHitCand? sp .requireThird sameSide xs seed req =
      onlineScanHitCand? .afterK .requireThird false xs seed false := by
  unfold onlineScanHitCand?
  apply findSome?_range_eq_of_first
  intro t ht hall
  have h1 : ∀ h, scanHitCand? sp .requireThird sameSide (xs.take t) seed req = some h →
      t ≤ h.z.stop + 2 := by
    intro h hh
    unfold scanHitCand? at hh
    cases hw : Center.window? (xs.take t) seed (seed + extRun (xs.take t) seed) with
    | none => simp [hw] at hh
    | some z =>
      simp only [hw, bind, Option.bind] at hh
      cases hn : (xs.take t)[z.stop]? with
      | none => simp [hn] at hh
      | some next =>
        simp only [hn] at hh
        by_cases hext : z.extendsWith next
        · simp [hext] at hh
        · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte] at hh
          obtain ⟨k, _, hstep⟩ := List.exists_of_findSome?_eq_some hh
          obtain ⟨_, _, _, _, hz, _, _, _, _⟩ := scanStepCand_cases hstep
          obtain ⟨h0, hstep0, hw0, hn0, hk2_le, hk_ge_s, hk_le_s⟩ :=
            viaThird_triggers_at_k_add_two hw hn hext hstep
          have ht_le : t ≤ k + 2 := by
            by_contra hgt
            have hnone := (hall (k + 2) (by omega)).1
            have htk : (xs.take t).take (k + 2) = xs.take (k + 2) := by
              rw [List.take_take, Nat.min_eq_left (by omega)]
            rw [htk] at hstep0 hw0 hn0
            have hlen2 : (xs.take (k + 2)).length = k + 2 := by simp; omega
            have hmem_k : k ∈ (List.range ((xs.take (k + 2)).length - (z.stop - 1))).map (z.stop - 1 + ·) :=
              List.mem_map.mpr ⟨k - (z.stop - 1), List.mem_range.mpr (by omega), by omega⟩
            cases hff : ((List.range ((xs.take (k + 2)).length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
                (scanStepCand sp false sameSide (xs.take (k + 2)) z) with
            | none =>
              have := List.findSome?_eq_none_iff.mp hff k hmem_k
              rw [hstep0] at this; cases this
            | some hv =>
              have hhit_t : scanHitCand? sp .requireThird sameSide (xs.take (k + 2)) seed req = some hv := by
                unfold scanHitCand?
                simp only [hw0, bind, Option.bind, hn0, decide_eq_false hext, Bool.false_eq_true, ↓reduceIte, hff]
              rw [hhit_t] at hnone
              cases hnone
          rw [hz]; omega
  congr 1
  unfold scanHitCand?
  cases hw : Center.window? (xs.take t) seed (seed + extRun (xs.take t) seed) with
  | none => rfl
  | some z =>
    simp only [bind, Option.bind]
    cases hn : (xs.take t)[z.stop]? with
    | none => rfl
    | some next =>
      by_cases hext : z.extendsWith next
      · simp [hext]
      · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte]
        set ks := (List.range ((xs.take t).length - (z.stop - 1))).map (z.stop - 1 + ·)
        cases hf1 : ks.findSome? (scanStepCand sp false sameSide (xs.take t) z) with
        | none =>
          symm
          apply List.findSome?_eq_none_iff.mpr
          intro k hk
          have hnone1 := List.findSome?_eq_none_iff.mp hf1 k hk
          have hcore := scanStepCand_false_same_core sp .afterK sameSide false (xs.take t) z k
          rw [hnone1] at hcore
          cases hs2 : scanStepCand .afterK false false (xs.take t) z k with
          | none => rfl
          | some v => rw [hs2] at hcore; simp at hcore
        | some hv1 =>
          have ht_le : t ≤ z.stop + 2 := by
            have hhh : scanHitCand? sp .requireThird sameSide (xs.take t) seed req = some hv1 := by
              unfold scanHitCand?
              simp only [hw, bind, Option.bind, hn, decide_eq_false hext, Bool.false_eq_true, ↓reduceIte]
              exact hf1
            have hz1 : hv1.z = z := by
              obtain ⟨k, _, hstep⟩ := List.exists_of_findSome?_eq_some hf1
              obtain ⟨_, _, _, _, hz1, _, _, _, _⟩ := scanStepCand_cases hstep
              exact hz1
            rw [← hz1]; exact h1 hv1 hhh
          have hcongr : ks.findSome? (scanStepCand sp false sameSide (xs.take t) z) =
              ks.findSome? (scanStepCand .afterK false false (xs.take t) z) := by
            apply findSome?_congr
            intro k hk
            obtain ⟨d, _, rfl⟩ := List.mem_map.mp hk
            unfold scanStepCand
            cases hl : (xs.take t)[z.stop - 1 + d]? with
            | none => rfl
            | some l =>
              cases hb : (xs.take t)[z.stop - 1 + d + 1]? with
              | none => rfl
              | some b =>
                simp only [bind, Option.bind]
                cases ht3 : z.thirdAt b.dir.flip (xs.take t) (z.stop - 1 + d) with
                | false => rfl
                | true =>
                  simp only [↓reduceIte, Option.some.injEq]
                  set ce := if (match b.dir.flip with
                      | .up => (decide (z.core.hi < l.range.hi), decide (z.leavesUp l))
                      | .down => (decide (l.range.lo < z.core.lo), decide (z.leavesDown l))).2
                    then z.stop - 1 + d else z.stop - 1 + d + 1
                  have hstep_tmp : scanStepCand sp false sameSide (xs.take t) z (z.stop - 1 + d) =
                      some ⟨z, z.stop - 1 + d, b.dir.flip, ce,
                        hasExpFrom sameSide (xs.take t) z b.dir.flip (expSearchStart sp z (z.stop - 1 + d) ce),
                        .viaThird⟩ := by
                    unfold scanStepCand; simp [hl, hb, ht3, ce]
                  have hgeom := scanStepCand_hit_geometry hw hn hext (by omega) hstep_tmp
                  have hlen_le : (xs.take t).length ≤ t := by simp
                  have hst_ge : z.stop ≤ expSearchStart sp z (z.stop - 1 + d) ce := hgeom.2.2.2.2.2.2
                  have hstop3 : 3 ≤ z.stop := by have := (window_props hw).2.2.1; omega
                  have hs1 := hasExpFrom_false_of_short sameSide (xs := xs.take t) (z := z)
                    (side := b.dir.flip) (start := expSearchStart sp z (z.stop - 1 + d) ce) (by omega)
                  have hs2 := hasExpFrom_false_of_short false (xs := xs.take t) (z := z)
                    (side := b.dir.flip) (start := expSearchStart .afterK z (z.stop - 1 + d) ce) (by
                      simp only [expSearchStart]; omega)
                  change ScanHit.mk z (z.stop - 1 + d) b.dir.flip ce
                    (hasExpFrom sameSide (xs.take t) z b.dir.flip (expSearchStart sp z (z.stop - 1 + d) ce))
                    CloseBranch.viaThird =
                    ScanHit.mk z (z.stop - 1 + d) b.dir.flip ce
                    (hasExpFrom false (xs.take t) z b.dir.flip (expSearchStart .afterK z (z.stop - 1 + d) ce))
                    CloseBranch.viaThird
                  rw [hs1, hs2]
          rw [← hcongr, hf1]

/-- 归并定理 3（对接主干 `requireThird = true`，`Type 0`）：任意 `sp, sameSide, req` 下的 `requireThird`
    在线生产返回值逐点等于主干 `firstOnlineBreakOrExpand? xs seed true`。 -/
theorem firstOnline_requireThird_eq_trunk_true {A : Type} [LinearOrder A]
    (sp : ExpStartPolicy) (sameSide : Bool)
    (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpandCand? sp .requireThird sameSide xs seed req =
      firstOnlineBreakOrExpand? xs seed true := by
  rw [← cand_baseline_eq_firstOnline]
  unfold firstOnlineBreakOrExpandCand?
  rw [online_requireThird_indep sp sameSide xs seed req]
  congr 1

/-- 归并定理 3（块规则）：全部 `requireThird` 变体（含 C2ReqThird、C123All、Z5+ReqThird）给出同一块规则 `ruleC2S3`。 -/
theorem completesCand_requireThird_indep (sp : ExpStartPolicy) (sameSide : Bool)
    (xs : List (Seg P)) (i j : Nat) :
    completesCand sp .requireThird sameSide xs i j =
      completesCand .afterK .requireThird false xs i j := by
  simp only [completesCand, firstOnlineBreakOrExpandCand?, online_requireThird_indep]

/-! ### 旧教义 S-3 等价定理：`requireThird` 命中当且仅当最大前枢满足 `Center.destroyed` -/

theorem thirdAt_of_departureIndex?_eq_some {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.departureIndex? d xs = some k) : z.thirdAt d xs k = true :=
  List.find?_some h

theorem departureIndex?_eq_some_of_thirdAt {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdAt d xs k = true) : z.departureIndex? d xs = some k := by
  obtain ⟨_, hmem, _⟩ := thirdAt_info h
  unfold Center.departureIndex?
  rcases hmem with rfl | rfl
  · simp [h]
  · by_cases heq : z.stop - 1 = z.stop
    · simp [heq, h]
    · have hnot : z.thirdAt d xs (z.stop - 1) = false := by
        unfold Center.thirdAt at h ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        rw [h.2]
        have hne' : z.stop ≠ z.stop - 1 := Ne.symm heq
        simp [hne']
      simp [hnot, h]

theorem thirdAt_dir_exclusive {z : Center P} {xs : List (Seg P)} {k1 k2 : Nat}
    (h1 : z.thirdAt .up xs k1 = true) (h2 : z.thirdAt .down xs k2 = true) : False := by
  have hd1 := departureIndex?_eq_some_of_thirdAt h1
  have hd2 := departureIndex?_eq_some_of_thirdAt h2
  obtain ⟨s1, hs1, hup⟩ := departureIndex?_up_at_stop hd1
  obtain ⟨s2, hs2, hdn⟩ := departureIndex?_down_at_stop hd2
  rw [hs1] at hs2; cases hs2
  have := lt_of_lt_of_le (lt_of_le_of_lt z.core.ordered hup) s1.range.ordered
  exact lt_asymm this hdn

private theorem scanHitCand?_requireThird_props {sp : ExpStartPolicy} {sameSide : Bool}
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {hit : ScanHit P}
    (h : scanHitCand? sp .requireThird sameSide xs seed req = some hit) :
    Center.window? xs seed (seed + extRun xs seed) = some hit.z ∧
    (∃ next, xs[hit.z.stop]? = some next ∧ ¬ hit.z.extendsWith next) ∧
    scanStepCand sp false sameSide xs hit.z hit.k = some hit := by
  unfold scanHitCand? at h
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => simp [hw] at h
  | some z =>
    simp only [hw, bind, Option.bind] at h
    cases hn : xs[z.stop]? with
    | none => simp [hn] at h
    | some next =>
      simp only [hn] at h
      by_cases hext : z.extendsWith next
      · simp [hext] at h
      · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨k, _, hstep⟩ := List.exists_of_findSome?_eq_some h
        obtain ⟨_, _, _, _, hz, hk, _, _, _⟩ := scanStepCand_cases hstep
        rw [hz, hk]
        exact ⟨rfl, ⟨next, hn, hext⟩, hstep⟩

/-- 旧教义 S-3 等价定理：离线 `requireThird` 命中当且仅当最大前枢 `z` 存在且 `z.destroyed xs = true`，
    且命中离开下标恰等于 `pullbackDep? xs seed`。 -/
theorem requireThird_iff_destroyed (sp : ExpStartPolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    (∃ hit, scanHitCand? sp .requireThird sameSide xs seed req = some hit) ↔
    (∃ z, Center.window? xs seed (seed + extRun xs seed) = some z ∧ z.destroyed xs = true) := by
  constructor
  · rintro ⟨hit, hh⟩
    obtain ⟨hw, _, hstep⟩ := scanHitCand?_requireThird_props hh
    obtain ⟨_, _, _, _, hz, _, hside, _, hbr⟩ := scanStepCand_cases hstep
    rcases hbr with ⟨_, ht, _⟩ | ⟨_, _, hf, _, _, _, _⟩
    · refine ⟨hit.z, hw, ?_⟩
      unfold Center.destroyed
      cases hd : hit.side with
      | up => rw [hd] at ht; simp [departureIndex?_eq_some_of_thirdAt ht]
      | down => rw [hd] at ht; simp [departureIndex?_eq_some_of_thirdAt ht]
    · cases hf
  · rintro ⟨z, hw, hdest⟩
    unfold Center.destroyed at hdest
    have hex : ∃ d k, z.departureIndex? d xs = some k := by
      rcases Bool.or_eq_true_iff.mp hdest with hu | hd
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hu; exact ⟨.up, k, hk⟩
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hd; exact ⟨.down, k, hk⟩
    obtain ⟨d, k, hdep⟩ := hex
    have ht := thirdAt_of_departureIndex?_eq_some hdep
    obtain ⟨hge3, hmem, hsh⟩ := thirdAt_info ht
    have ⟨next, hnx, hne⟩ : ∃ next, xs[z.stop]? = some next ∧ ¬ z.extendsWith next := by
      cases d with
      | up =>
        obtain ⟨s, hs, hup⟩ := departureIndex?_up_at_stop hdep
        refine ⟨s, hs, ?_⟩
        intro hov
        have h1 : s.range.lo ≤ z.core.hi := le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))
        exact not_lt_of_ge h1 hup
      | down =>
        obtain ⟨s, hs, hdn⟩ := departureIndex?_down_at_stop hdep
        refine ⟨s, hs, ?_⟩
        intro hov
        have h1 : z.core.lo ≤ s.range.hi := le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _))
        exact not_lt_of_ge h1 hdn
    -- 从 hsh 取出 xs[k] 和 xs[k+1] 且 back.dir.flip = d
    unfold Center.thirdShapeAt at hsh
    cases hl : xs[k]? with
    | none => simp [hl] at hsh
    | some l =>
      cases hb : xs[k + 1]? with
      | none => simp [hl, hb] at hsh
      | some b =>
        have hflip : b.dir.flip = d := by
          cases d <;> simp [hl, hb, Center.thirdBuyEvent, Center.thirdSellEvent] at hsh
          · rw [hsh.2.2.2.1]; rfl
          · rw [hsh.2.2.2.1]; rfl
        have hklen : k + 1 < xs.length := (List.getElem?_eq_some_iff.mp hb).1
        have hstep : (scanStepCand sp false sameSide xs z k).isSome = true := by
          unfold scanStepCand
          simp [hl, hb, hflip, ht]
        have hk_mem : k ∈ (List.range (xs.length - (z.stop - 1))).map (z.stop - 1 + ·) :=
          List.mem_map.mpr ⟨k - (z.stop - 1), List.mem_range.mpr (by omega), by omega⟩
        unfold scanHitCand?
        simp only [hw, bind, Option.bind, hnx, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
        cases hff : ((List.range (xs.length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
            (scanStepCand sp false sameSide xs z) with
        | some hv => exact ⟨hv, rfl⟩
        | none =>
          exfalso
          have h0 := List.findSome?_eq_none_iff.mp hff k hk_mem
          rw [h0] at hstep; cases hstep

/-- 在线 `requireThird` 命中当且仅当全列离线 `requireThird` 命中（亦即最大前枢 `Center.destroyed`）。 -/
theorem online_requireThird_isSome_iff_destroyed (sp : ExpStartPolicy) (sameSide : Bool)
    (xs : List (Seg P)) (seed : Nat) (req : Bool) :
    (onlineScanHitCand? sp .requireThird sameSide xs seed req).isSome = true ↔
    (∃ z, Center.window? xs seed (seed + extRun xs seed) = some z ∧ z.destroyed xs = true) := by
  constructor
  · intro h
    obtain ⟨⟨t, hit⟩, ho⟩ := Option.isSome_iff_exists.mp h
    unfold onlineScanHitCand? at ho
    obtain ⟨t', ht', hm, _⟩ := findSome?_range_minimal ho
    obtain ⟨h', hh', heq⟩ := Option.map_eq_some_iff.mp hm
    cases heq
    obtain ⟨hw, ⟨next, hn, hne⟩, hstep⟩ := scanHitCand?_requireThird_props hh'
    obtain ⟨l, b, hl, hb, hz, hk, hside, _, hbr⟩ := scanStepCand_cases hstep
    rcases hbr with ⟨_, ht3, _⟩ | ⟨_, _, hf, _, _, _, _⟩
    · have hpre : xs.take t <+: xs := List.take_prefix t xs
      obtain ⟨hext_eq, hwx, _⟩ := extRun_prefix_eq hpre hw hn hne
      have hwp := window_props hw
      have hz_le : hit.z.stop ≤ (xs.take t).length := by rw [hwp.2.1]; exact hwp.2.2.2.1
      have hk_lt : hit.k + 1 < (xs.take t).length := (List.getElem?_eq_some_iff.mp hb).1
      have ht_x : hit.z.thirdAt hit.side xs hit.k = true := by
        rw [thirdAt_prefix_eq hpre hz_le hk_lt]; exact ht3
      refine ⟨hit.z, hwx, ?_⟩
      unfold Center.destroyed
      cases hd : hit.side with
      | up => rw [hd] at ht_x; simp [departureIndex?_eq_some_of_thirdAt ht_x]
      | down => rw [hd] at ht_x; simp [departureIndex?_eq_some_of_thirdAt ht_x]
    · cases hf
  · intro hdest
    obtain ⟨hit, hh⟩ := (requireThird_iff_destroyed sp sameSide xs seed req).mpr hdest
    unfold onlineScanHitCand?
    cases hf : (List.range (xs.length + 1)).findSome? (fun t =>
        (scanHitCand? sp .requireThird sameSide (xs.take t) seed req).map (fun h => (t, h))) with
    | some _ => rfl
    | none =>
      exfalso
      have hxs := List.findSome?_eq_none_iff.mp hf xs.length (List.mem_range.mpr (Nat.lt_succ_self _))
      simp [List.take_length, hh] at hxs

/-! ### 交替共端折线上全部 24 组配置（含 Z-5 与 S-3）在线全同 -/

private theorem no_cand_expand_on_zigzag {xs : List (Seg P)} {seed k : Nat} {z : Center P}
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
  obtain ⟨hstart, hstop, hge_z, hlelen, hcov⟩ := window_props hw
  rw [← hstop, ← hstart] at hcov
  have hstop_ge : 3 ≤ z.stop := by omega
  have hprev_lt : z.stop - 1 < xs.length := by omega
  have hprev : xs[z.stop - 1]? = some xs[z.stop - 1] := List.getElem?_eq_getElem hprev_lt
  set prev := xs[z.stop - 1]
  have hprev_mem : prev ∈ z.cover := cover_getElem_mem hcov (by omega) (by omega) hprev
  have hprev_ov : overlaps z.core prev.range := cover_overlaps hprev_mem
  have hidx_eq : z.stop - 1 + 1 = z.stop := by omega
  have hseam : prev.zigEnd = next.zigStart := hjoin hprev (by rwa [hidx_eq])
  have halt_seam : prev.dir ≠ next.dir := halt hprev (by rwa [hidx_eq])
  have hdisj := disj_of_not_extends hnoext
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
      rw [hlp, hbn] at hcross; rw [hbn] at hnot3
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
      rw [hlp, hbn] at hcross; rw [hbn] at hnot3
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

theorem scanHitCand?_eq_requireThird_on_zigzag (sp : ExpStartPolicy) (cp : ClosurePolicy)
    (sameSide : Bool) {xs : List (Seg P)} {seed : Nat} {req : Bool}
    (halt : Alternating xs) (hjoin : Joined xs) :
    scanHitCand? sp cp sameSide xs seed req =
      scanHitCand? sp .requireThird sameSide xs seed req := by
  unfold scanHitCand?
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    simp only [bind, Option.bind]
    cases hn : xs[z.stop]? with
    | none => rfl
    | some next =>
      by_cases hext : z.extendsWith next
      · simp [hext]
      · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte]
        have hstep_eq : ∀ allow k, z.stop - 1 ≤ k →
            scanStepCand sp allow sameSide xs z k = scanStepCand sp false sameSide xs z k := by
          intro allow k hk_ge
          cases hs : scanStepCand sp allow sameSide xs z k with
          | none =>
            cases hs2 : scanStepCand sp false sameSide xs z k with
            | none => rfl
            | some h2 =>
              obtain ⟨l, b, hl, hb, _, _, hside, _, hbr⟩ := scanStepCand_cases hs2
              rcases hbr with ⟨_, ht, _⟩ | ⟨_, _, hf, _, _, _, _⟩
              · rw [hside] at ht; unfold scanStepCand at hs; simp [hl, hb, ht] at hs
              · cases hf
          | some h1 =>
            obtain ⟨l, b, hl, hb, _, _, hside, _, hbr⟩ := scanStepCand_cases hs
            rcases hbr with ⟨_, ht, _⟩ | ⟨_, ht, _, hgate, _, hcr, _⟩
            · rw [hside] at ht; unfold scanStepCand at hs ⊢
              simp only [hl, hb, bind, Option.bind, ht, ↓reduceIte] at hs ⊢
              exact hs.symm
            · rw [hside] at ht hcr
              exact False.elim (no_cand_expand_on_zigzag halt hjoin hw hn hext hk_ge hgate hl hb ht hcr)
        have hfind : ∀ allow,
            ((List.range (xs.length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
              (scanStepCand sp allow sameSide xs z) =
            ((List.range (xs.length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
              (scanStepCand sp false sameSide xs z) := fun allow =>
          findSome?_congr _ _ _ (fun k hk => by
            obtain ⟨d, _, rfl⟩ := List.mem_map.mp hk; exact hstep_eq allow _ (by omega))
        cases cp with
        | current => exact hfind (!req)
        | requireThird => rfl
        | thirdFirst =>
          cases h1 : ((List.range (xs.length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
              (scanStepCand sp false sameSide xs z) with
          | some v => rfl
          | none =>
            change (none <|> if !req then _ else none) = none
            cases req
            · simp [hfind true, h1]
            · rfl

private theorem alternating_take {xs : List (Seg P)} (halt : Alternating xs) (t : Nat) :
    Alternating (xs.take t) := by
  intro n a b ha hb
  have hlt : n + 1 < t := by
    have := (List.getElem?_eq_some_iff.mp hb).1; rw [List.length_take] at this; omega
  rw [List.getElem?_take_of_lt (by omega)] at ha
  rw [List.getElem?_take_of_lt hlt] at hb
  exact halt ha hb

private theorem joined_take {xs : List (Seg P)} (hjoin : Joined xs) (t : Nat) :
    Joined (xs.take t) := by
  intro n a b ha hb
  have hlt : n + 1 < t := by
    have := (List.getElem?_eq_some_iff.mp hb).1; rw [List.length_take] at this; omega
  rw [List.getElem?_take_of_lt (by omega)] at ha
  rw [List.getElem?_take_of_lt hlt] at hb
  exact hjoin ha hb

/-- 全配置底层恒同定理（含 Z-5 与 S-3）：在 `Alternating xs ∧ Joined xs` 上，
    全部 24 组配置的在线扫描器逐点相等。 -/
theorem cand_online_all_eq_on_zigzag (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed : Nat} {req : Bool}
    (halt : Alternating xs) (hjoin : Joined xs) :
    onlineScanHitCand? sp cp sameSide xs seed req =
      onlineScanHitCand? .afterK .current false xs seed false := by
  have h1 : onlineScanHitCand? sp cp sameSide xs seed req =
      onlineScanHitCand? sp .requireThird sameSide xs seed req := by
    unfold onlineScanHitCand?
    congr 1; funext t; congr 1
    exact scanHitCand?_eq_requireThird_on_zigzag sp cp sameSide (alternating_take halt t) (joined_take hjoin t)
  have h2 : onlineScanHitCand? .afterK .current false xs seed false =
      onlineScanHitCand? .afterK .requireThird false xs seed false := by
    unfold onlineScanHitCand?
    congr 1; funext t; congr 1
    exact scanHitCand?_eq_requireThird_on_zigzag .afterK .current false (alternating_take halt t) (joined_take hjoin t)
  rw [h1, online_requireThird_indep sp sameSide xs seed req, ← h2]

/-- 推论（宇宙多态）：在 `Alternating xs ∧ Joined xs` 上，全部 24 组配置的成块谓词等于基线 `C0`。 -/
theorem completesCand_all_eq_baseline_on_zigzag (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} (halt : Alternating xs) (hjoin : Joined xs) (i j : Nat) :
    completesCand sp cp sameSide xs i j = completesCand .afterK .current false xs i j := by
  unfold completesCand firstOnlineBreakOrExpandCand?
  cases firstSeedFrom xs i with
  | none => rfl
  | some seed => dsimp only; rw [cand_online_all_eq_on_zigzag sp cp sameSide halt hjoin]

/-- 推论（`Type 0`）：在 `Alternating xs ∧ Joined xs` 上，全部 24 组配置的成块谓词等于主干 `completesUncapped`。 -/
theorem completesCand_all_eq_on_zigzag {A : Type} [LinearOrder A]
    (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg A)} (halt : Alternating xs) (hjoin : Joined xs) (i j : Nat) :
    completesCand sp cp sameSide xs i j = completesUncapped xs i j := by
  rw [← completesCand_baseline_eq]
  exact completesCand_all_eq_baseline_on_zigzag sp cp sameSide halt hjoin i j

/-! ### 闭合单调性与包含链（含 `C3 ⊆ Z5+3` 与途径二对比） -/

private theorem expandsWith_of_sameSide {side : Dir} {z nxt : Center P}
    (h : sameSideExpands side z nxt = true) : expandsWith z nxt = true := by
  unfold sameSideExpands at h
  unfold expandsWith
  cases side <;> cases hrp : relPos z.zZone nxt.zZone <;> simp_all

private theorem hasExpFrom_unsided_of_sameSide {xs : List (Seg P)} {z : Center P}
    {side : Dir} {start : Nat} (h : hasExpFrom true xs z side start = true) :
    hasExpFrom false xs z side start = true := by
  unfold hasExpFrom at h ⊢
  cases hf : firstSeedFrom xs start with
  | none => rw [hf] at h; cases h
  | some n =>
    rw [hf] at h
    obtain ⟨extra, hex, hw⟩ := List.any_eq_true.mp h
    apply List.any_eq_true.mpr
    refine ⟨extra, hex, ?_⟩
    cases hwn : Center.window? xs n (n + 3 + extra) with
    | none => rw [hwn] at hw; cases hw
    | some nxt =>
      rw [hwn] at hw
      simp only [Option.any_some] at hw ⊢
      exact expandsWith_of_sameSide hw

/-- 包含定理 1：`C2/S3`（`requireThird`）闭合则任意候选必在同一点闭合。 -/
theorem completesCand_of_requireThird (sp0 sp : ExpStartPolicy) (cp : ClosurePolicy)
    (ss0 ss : Bool) {xs : List (Seg P)} {i j : Nat}
    (h : completesCand sp0 .requireThird ss0 xs i j = true) :
    completesCand sp cp ss xs i j = true := by
  unfold completesCand firstOnlineBreakOrExpandCand? at h ⊢
  cases hs : firstSeedFrom xs i with
  | none => simp [hs] at h
  | some seed =>
    simp only [hs, beq_iff_eq] at h ⊢
    cases ho : onlineScanHitCand? sp0 .requireThird ss0 xs seed false with
    | none => simp [ho] at h
    | some p =>
      simp only [ho, Option.map_some, Option.some.injEq] at h
      have hj_eq : j = seed + extRun xs seed := by
        rw [← h]; exact (cand_cutEnd_eq_extStop_online sp0 .requireThird ss0 ho).1
      -- 由 online_requireThird 命中导出全列 destroyed，进而导出 sp cp ss 在 xs 上命中
      have hdest := (online_requireThird_isSome_iff_destroyed sp0 ss0 xs seed false).mp (by simp [ho])
      obtain ⟨hit', hh'⟩ := (requireThird_iff_destroyed sp ss xs seed false).mpr hdest
      have hcur_some : (scanHitCand? sp cp ss xs seed false).isSome = true := by
        unfold scanHitCand? at hh' ⊢
        cases hw : Center.window? xs seed (seed + extRun xs seed) with
        | none => simp [hw] at hh'
        | some z =>
          simp only [hw, bind, Option.bind] at hh' ⊢
          cases hn : xs[z.stop]? with
          | none => simp [hn] at hh'
          | some next =>
            simp only [hn] at hh' ⊢
            by_cases hext : z.extendsWith next
            · simp [hext] at hh'
            · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte] at hh' ⊢
              obtain ⟨k, hk_mem, hstep⟩ := List.exists_of_findSome?_eq_some hh'
              obtain ⟨l, b, hl, hb, _, _, hside, _, hbr⟩ := scanStepCand_cases hstep
              rcases hbr with ⟨_, ht3, _⟩ | ⟨_, _, hf, _, _, _, _⟩
              · rw [hside] at ht3
                cases cp with
                | requireThird => rw [hh']; rfl
                | thirdFirst =>
                  rw [hh']
                  change (some hit' <|> _).isSome = true
                  rfl
                | current =>
                  have hst1 : (scanStepCand sp true ss xs z k).isSome = true := by
                    unfold scanStepCand; simp [hl, hb, ht3]
                  dsimp only
                  rw [Bool.not_false]
                  cases hff : ((List.range (xs.length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
                      (scanStepCand sp true ss xs z) with
                  | some _ => rfl
                  | none =>
                    have := List.findSome?_eq_none_iff.mp hff k hk_mem
                    rw [this] at hst1; cases hst1
              · cases hf
      cases ho2 : onlineScanHitCand? sp cp ss xs seed false with
      | none =>
        exfalso
        unfold onlineScanHitCand? at ho2
        have hxs := List.findSome?_eq_none_iff.mp ho2 xs.length (List.mem_range.mpr (Nat.lt_succ_self _))
        rw [List.take_length] at hxs
        obtain ⟨hv, hvv⟩ := Option.isSome_iff_exists.mp hcur_some
        simp [hvv] at hxs
      | some p2 =>
        have e2 := (cand_cutEnd_eq_extStop_online sp cp ss ho2).1
        simp only [Option.map_some, Option.some.injEq]
        omega

/-- 包含定理 2：限同侧闭合则不限同侧必在同一点闭合（`C3 ⊆ C0`、`C13 ⊆ C1`、`Z5+3 ⊆ Z5`）。 -/
theorem completesCand_unsided_of_sameSide (sp : ExpStartPolicy) (cp : ClosurePolicy)
    {xs : List (Seg P)} {i j : Nat}
    (h : completesCand sp cp true xs i j = true) :
    completesCand sp cp false xs i j = true := by
  unfold completesCand firstOnlineBreakOrExpandCand? at h ⊢
  cases hs : firstSeedFrom xs i with
  | none => simp [hs] at h
  | some seed =>
    simp only [hs, beq_iff_eq] at h ⊢
    cases ho : onlineScanHitCand? sp cp true xs seed false with
    | none => simp [ho] at h
    | some p =>
      simp only [ho, Option.map_some, Option.some.injEq] at h
      have hj_eq : j = seed + extRun xs seed := by
        rw [← h]; exact (cand_cutEnd_eq_extStop_online sp cp true ho).1
      unfold onlineScanHitCand? at ho
      obtain ⟨t, ht_mem, hm⟩ := List.exists_of_findSome?_eq_some ho
      obtain ⟨h', hh', _⟩ := Option.map_eq_some_iff.mp hm
      -- 在同一前缀 xs.take t 上，不限同侧也必然命中
      have hsome_t : (scanHitCand? sp cp false (xs.take t) seed false).isSome = true := by
        have hstep_imp : ∀ allow z k,
            (scanStepCand sp allow true (xs.take t) z k).isSome = true →
            (scanStepCand sp allow false (xs.take t) z k).isSome = true := by
          intro allow z k hs1
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs1
          obtain ⟨l, b, hl, hb, _, _, hside, hcut, hbr⟩ := scanStepCand_cases hv
          unfold scanStepCand
          simp only [hl, hb, bind, Option.bind]
          rcases hbr with ⟨_, ht3, _⟩ | ⟨_, ht3, ha, hgate, _, hcr, hexp⟩
          · rw [hside] at ht3; simp [ht3]
          · rw [hside] at ht3 hcr
            have hu := hasExpFrom_unsided_of_sameSide hexp
            rw [hside, hcut] at hu
            cases hfl : b.dir.flip with
            | up =>
              rw [hfl] at ht3 hcr hu
              simp only [ht3, Bool.false_eq_true, ↓reduceIte, ha, hgate, hcr, decide_true, Bool.true_and]
              simpa [hfl] using hu
            | down =>
              rw [hfl] at ht3 hcr hu
              simp only [ht3, Bool.false_eq_true, ↓reduceIte, ha, hgate, hcr, decide_true, Bool.true_and]
              simpa [hfl] using hu
        have hfind_imp : ∀ allow z,
            (((List.range ((xs.take t).length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
              (scanStepCand sp allow true (xs.take t) z)).isSome = true →
            (((List.range ((xs.take t).length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
              (scanStepCand sp allow false (xs.take t) z)).isSome = true := by
          intro allow z hf
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hf
          obtain ⟨k, hk_mem, hst⟩ := List.exists_of_findSome?_eq_some hv
          have hst2 := hstep_imp allow z k (by simp [hst])
          cases hff : ((List.range ((xs.take t).length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
              (scanStepCand sp allow false (xs.take t) z) with
          | some _ => rfl
          | none =>
            have := List.findSome?_eq_none_iff.mp hff k hk_mem
            rw [this] at hst2; cases hst2
        unfold scanHitCand? at hh' ⊢
        cases hw : Center.window? (xs.take t) seed (seed + extRun (xs.take t) seed) with
        | none => simp [hw] at hh'
        | some z =>
          simp only [hw, bind, Option.bind] at hh' ⊢
          cases hn : (xs.take t)[z.stop]? with
          | none => simp [hn] at hh'
          | some next =>
            simp only [hn] at hh' ⊢
            by_cases hext : z.extendsWith next
            · simp [hext] at hh'
            · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte] at hh' ⊢
              cases cp with
              | current =>
                exact hfind_imp true z (by simpa using congrArg Option.isSome hh')
              | requireThird =>
                exact hfind_imp false z (by simpa using congrArg Option.isSome hh')
              | thirdFirst =>
                cases h1 : ((List.range ((xs.take t).length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
                    (scanStepCand sp false true (xs.take t) z) with
                | some v =>
                  have h1' := hfind_imp false z (by rw [h1]; rfl)
                  obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.mp h1'
                  rw [hw']
                  change (some w <|> _).isSome = true
                  rfl
                | none =>
                  rw [h1] at hh'
                  have h2' := hfind_imp true z (by simpa using congrArg Option.isSome hh')
                  cases h1b : ((List.range ((xs.take t).length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
                      (scanStepCand sp false false (xs.take t) z) with
                  | some _ => rfl
                  | none => simpa [h1b] using h2'
      cases ho2 : onlineScanHitCand? sp cp false xs seed false with
      | none =>
        exfalso
        unfold onlineScanHitCand? at ho2
        have hnone_t := List.findSome?_eq_none_iff.mp ho2 t ht_mem
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome_t
        change (scanHitCand? sp cp false (xs.take t) seed false).map (fun h => (t, h)) = none at hnone_t
        rw [hv] at hnone_t
        cases hnone_t
      | some p2 =>
        have e2 := (cand_cutEnd_eq_extStop_online sp cp false ho2).1
        simp only [Option.map_some, Option.some.injEq]
        omega

/-- 包含定理 3（非平凡单调性）：`C3`（`afterK, sameSide=true`）闭合则 `Z5+3`（`z5SkipBreak, sameSide=true`）必在同一点闭合。 -/
theorem completesCand_C3_subset_Z5S {xs : List (Seg P)} {i j : Nat}
    (h : completesCand .afterK .current true xs i j = true) :
    completesCand .z5SkipBreak .current true xs i j = true := by
  unfold completesCand firstOnlineBreakOrExpandCand? at h ⊢
  cases hs : firstSeedFrom xs i with
  | none => simp [hs] at h
  | some seed =>
    simp only [hs, beq_iff_eq] at h ⊢
    cases ho : onlineScanHitCand? .afterK .current true xs seed false with
    | none => simp [ho] at h
    | some p =>
      simp only [ho, Option.map_some, Option.some.injEq] at h
      have hj_eq : j = seed + extRun xs seed := by
        rw [← h]; exact (cand_cutEnd_eq_extStop_online .afterK .current true ho).1
      unfold onlineScanHitCand? at ho
      obtain ⟨t, ht_mem, hm⟩ := List.exists_of_findSome?_eq_some ho
      obtain ⟨h', hh', _⟩ := Option.map_eq_some_iff.mp hm
      -- 在同一前缀 ys := xs.take t 上，证明 .z5SkipBreak 亦命中
      set ys := xs.take t
      have hsome_t : (scanHitCand? .z5SkipBreak .current true ys seed false).isSome = true := by
        obtain ⟨hw, ⟨next, hn, hne⟩, hk_ge, allow, hstep⟩ := scanHitCand?_some_props hh'
        obtain ⟨l, b, hl, hb, hz, hk, hside, hcut, hbr⟩ := scanStepCand_cases hstep
        obtain ⟨_, _, hge3, hk_le, _, _, _⟩ := scanStepCand_hit_geometry hw hn hne hk_ge hstep
        have hk_mem : h'.k ∈ (List.range (ys.length - (h'.z.stop - 1))).map (h'.z.stop - 1 + ·) := by
          have hklen : h'.k + 1 < ys.length := (List.getElem?_eq_some_iff.mp hb).1
          exact List.mem_map.mpr ⟨h'.k - (h'.z.stop - 1), List.mem_range.mpr (by omega), by omega⟩
        have hstep_z5 : (scanStepCand .z5SkipBreak true true ys h'.z h'.k).isSome = true := by
          rcases hbr with ⟨_, ht3, _⟩ | ⟨_, ht3, _, hgate, _, hcr, hexp⟩
          · unfold scanStepCand; rw [hside] at ht3; simp [hl, hb, ht3]
          · have hcases : h'.k = h'.z.stop - 1 ∨ h'.k = h'.z.stop := by omega
            rcases hcases with hk1 | hk2
            · -- k = z.stop - 1: 若 firstSeedFrom ys z.stop = some z.stop 则必异侧，与 sameSide=true 矛盾
              have hstart_eq : expSearchStart .afterK h'.z h'.k h'.cutEnd = h'.z.stop := by
                have hstop3 : 3 ≤ h'.z.stop := by
                  have := (window_props hw).2.2.1; omega
                simp [expSearchStart, hk1]; omega
              rw [hstart_eq] at hexp
              unfold hasExpFrom at hexp
              cases hfs : firstSeedFrom ys h'.z.stop with
              | none => rw [hfs] at hexp; cases hexp
              | some n =>
                rw [hfs] at hexp
                have hinfo := firstSeedFrom_info hfs
                have hn_ne : n ≠ h'.z.stop := by
                  intro hneq
                  subst hneq
                  -- b = ys[k + 1] = ys[z.stop] = next
                  have hk1_add : h'.k + 1 = h'.z.stop := by
                    have := (window_props hw).2.2.1; omega
                  rw [hk1_add, hn] at hb; cases hb
                  obtain ⟨extra, _, hwa⟩ := List.any_eq_true.mp hexp
                  cases hwn : Center.window? ys h'.z.stop (h'.z.stop + 3 + extra) with
                  | none => rw [hwn] at hwa; cases hwa
                  | some nxt =>
                    rw [hwn] at hwa; simp only [Option.any_some] at hwa
                    -- nxt.a = next，所以 nxt.core ⊆ next.range
                    have hna : nxt.a = next := by
                      have hcov_n := (window_props hwn).2.2.2.2
                      have hget0 : (ys.extract h'.z.stop (h'.z.stop + 3 + extra))[0]? = some next := by
                        rw [List.extract_eq_take_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
                        simpa using hn
                      rw [hcov_n] at hget0
                      exact Option.some.inj hget0
                    have hcore_sub : next.range.lo ≤ nxt.core.lo ∧ nxt.core.hi ≤ next.range.hi := by
                      rw [← hna]
                      exact ⟨le_trans (le_max_left _ _) (le_max_left _ _),
                             le_trans (min_le_left _ _) (min_le_left _ _)⟩
                    have hdisj := disj_of_not_extends hne
                    have hcov_z : ys.extract h'.z.start h'.z.stop = h'.z.cover := by
                      have hp := window_props hw
                      rw [hp.1, hp.2.1]; exact hp.2.2.2.2
                    rcases hdisj with hup | hdn
                    · cases hnd : next.dir with
                      | down =>
                        -- side = .up，且 crosses 成立，故 thirdBuyEvent 成立，与 ht3 = false 矛盾
                        have hside_up : h'.side = .up := by rw [hside, hnd]; rfl
                        rw [hside_up] at hcr ht3
                        have hsub1 : h'.z.stop - 1 + 1 = h'.z.stop := by omega
                        have hsh : h'.z.thirdShapeAt .up ys (h'.z.stop - 1) = true := by
                          unfold Center.thirdShapeAt Center.thirdBuyEvent
                          have hlk : ys[h'.z.stop - 1]? = some l := by rwa [← hk1]
                          rw [hcov_z, hlk, hsub1, hn]
                          simp only [decide_true, Bool.true_and, beq_self_eq_true, Bool.true_or, hcr, hnd, hup, and_self]
                        have hfi : h'.z.firstShapeIndex? .up ys = some (h'.z.stop - 1) := by
                          unfold Center.firstShapeIndex?; simp [hsh]
                        have ht_true : h'.z.thirdAt .up ys h'.k = true := by
                          unfold Center.thirdAt
                          rw [hfi, hk1]
                          simp only [hk1] at hge3
                          simp only [hge3, decide_true, beq_self_eq_true, Bool.and_self]
                        rw [ht_true] at ht3; cases ht3
                      | up =>
                        -- side = .down，而 nxt.core 严格在 z.core 之上，故 sameSideExpands .down 为假
                        have hside_dn : h'.side = .down := by rw [hside, hnd]; rfl
                        rw [hside_dn] at hwa
                        unfold sameSideExpands relPos at hwa
                        have hgap_up_core : gapUp h'.z.zZone.core nxt.zZone.core := by
                          have hc1 : h'.z.zZone.core = h'.z.core := by
                            have hfold : ∀ (acc : CoreHull P) (l : List (Seg P)),
                                (l.foldl (fun x s => ⟨x.core,
                                  ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
                                    le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
                                  le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc).core = acc.core := by
                              intro acc ls; induction ls generalizing acc with
                              | nil => rfl | cons _ _ ih => exact ih _
                            exact hfold _ _
                          have hc2 : nxt.zZone.core = nxt.core := by
                            have hfold : ∀ (acc : CoreHull P) (l : List (Seg P)),
                                (l.foldl (fun x s => ⟨x.core,
                                  ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
                                    le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
                                  le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc).core = acc.core := by
                              intro acc ls; induction ls generalizing acc with
                              | nil => rfl | cons _ _ ih => exact ih _
                            exact hfold _ _
                          rw [hc1, hc2]; exact lt_of_lt_of_le hup hcore_sub.1
                        by_cases hgh1 : gapUp h'.z.zZone.hull nxt.zZone.hull <;>
                        by_cases hgh2 : gapDown h'.z.zZone.hull nxt.zZone.hull <;>
                        simp [hgh1, hgh2, hgap_up_core] at hwa
                    · cases hnd : next.dir with
                      | up =>
                        have hside_dn : h'.side = .down := by rw [hside, hnd]; rfl
                        rw [hside_dn] at hcr ht3
                        have hsub1 : h'.z.stop - 1 + 1 = h'.z.stop := by omega
                        have hsh : h'.z.thirdShapeAt .down ys (h'.z.stop - 1) = true := by
                          unfold Center.thirdShapeAt Center.thirdSellEvent
                          have hlk : ys[h'.z.stop - 1]? = some l := by rwa [← hk1]
                          rw [hcov_z, hlk, hsub1, hn]
                          simp only [decide_true, Bool.true_and, beq_self_eq_true, Bool.true_or, hcr, hnd, hdn, and_self]
                        have hfi : h'.z.firstShapeIndex? .down ys = some (h'.z.stop - 1) := by
                          unfold Center.firstShapeIndex?; simp [hsh]
                        have ht_true : h'.z.thirdAt .down ys h'.k = true := by
                          unfold Center.thirdAt
                          rw [hfi, hk1]
                          simp only [hk1] at hge3
                          simp only [hge3, decide_true, beq_self_eq_true, Bool.and_self]
                        rw [ht_true] at ht3; cases ht3
                      | down =>
                        have hside_up : h'.side = .up := by rw [hside, hnd]; rfl
                        rw [hside_up] at hwa
                        unfold sameSideExpands relPos at hwa
                        have hgap_dn_core : gapDown h'.z.zZone.core nxt.zZone.core := by
                          have hc1 : h'.z.zZone.core = h'.z.core := by
                            have hfold : ∀ (acc : CoreHull P) (l : List (Seg P)),
                                (l.foldl (fun x s => ⟨x.core,
                                  ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
                                    le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
                                  le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc).core = acc.core := by
                              intro acc ls; induction ls generalizing acc with
                              | nil => rfl | cons _ _ ih => exact ih _
                            exact hfold _ _
                          have hc2 : nxt.zZone.core = nxt.core := by
                            have hfold : ∀ (acc : CoreHull P) (l : List (Seg P)),
                                (l.foldl (fun x s => ⟨x.core,
                                  ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
                                    le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
                                  le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩) acc).core = acc.core := by
                              intro acc ls; induction ls generalizing acc with
                              | nil => rfl | cons _ _ ih => exact ih _
                            exact hfold _ _
                          rw [hc1, hc2]; exact lt_of_le_of_lt hcore_sub.2 hdn
                        have hnot_gu_core : ¬ gapUp h'.z.zZone.core nxt.zZone.core := by
                          intro hgu
                          exact lt_asymm (lt_of_lt_of_le (lt_of_le_of_lt h'.z.zZone.core.ordered hgu) nxt.zZone.core.ordered) hgap_dn_core
                        by_cases hgh1 : gapUp h'.z.zZone.hull nxt.zZone.hull <;>
                        by_cases hgh2 : gapDown h'.z.zZone.hull nxt.zZone.hull <;>
                        simp [hgh1, hgh2, hgap_dn_core, hnot_gu_core] at hwa
                -- 因此 n ≥ z.stop + 1，故 firstSeedFrom ys (z.stop + 1) = some n
                have hfs_succ : firstSeedFrom ys (h'.z.stop + 1) = some n := by
                  unfold firstSeedFrom at hfs ⊢
                  have hlt_len : h'.z.stop < ys.length := (List.getElem?_eq_some_iff.mp hn).1
                  have hsplit : (List.range (ys.length - h'.z.stop)).map (h'.z.stop + ·) =
                      h'.z.stop :: (List.range (ys.length - (h'.z.stop + 1))).map ((h'.z.stop + 1) + ·) := by
                    have hsub : ys.length - h'.z.stop = (ys.length - (h'.z.stop + 1)) + 1 := by omega
                    rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
                    simp only [Nat.add_zero]
                    congr 1; apply List.map_congr_left; intro x _; simp only [Function.comp_apply]; omega
                  rw [hsplit, List.find?_cons] at hfs
                  cases h0 : (Center.window? ys h'.z.stop (h'.z.stop + 3)).isSome with
                  | true => rw [h0] at hfs; simp at hfs; exact False.elim (hn_ne hfs.symm)
                  | false => rw [h0] at hfs; exact hfs
                have hexp_z5 : hasExpFrom true ys h'.z h'.side (h'.z.stop + 1) = true := by
                  unfold hasExpFrom; rw [hfs_succ]; exact hexp
                unfold scanStepCand
                simp only [hl, hb, bind, Option.bind]
                rw [hside] at ht3 hcr hexp_z5
                cases hfl : b.dir.flip with
                | up =>
                  rw [hfl] at ht3 hcr hexp_z5
                  simp [ht3, hgate, hcr, expSearchStart, hexp_z5]
                | down =>
                  rw [hfl] at ht3 hcr hexp_z5
                  simp [ht3, hgate, hcr, expSearchStart, hexp_z5]
            · -- k = z.stop: 两策略起点均为 z.stop + 1
              have hstart_eq : expSearchStart .afterK h'.z h'.k h'.cutEnd = h'.z.stop + 1 := by
                simp [expSearchStart, hk2]
              rw [hstart_eq] at hexp
              unfold scanStepCand
              simp only [hl, hb, bind, Option.bind]
              rw [hside] at ht3 hcr hexp
              cases hfl : b.dir.flip with
              | up =>
                rw [hfl] at ht3 hcr hexp
                simp only [ht3, Bool.false_eq_true, ↓reduceIte, Bool.true_and, hgate, hcr, decide_true,
                  expSearchStart, hexp, Option.isSome_some]
              | down =>
                rw [hfl] at ht3 hcr hexp
                simp only [ht3, Bool.false_eq_true, ↓reduceIte, Bool.true_and, hgate, hcr, decide_true,
                  expSearchStart, hexp, Option.isSome_some]
        unfold scanHitCand?
        simp only [hw, bind, Option.bind, hn, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
        cases hff : ((List.range (ys.length - (h'.z.stop - 1))).map (h'.z.stop - 1 + ·)).findSome?
            (scanStepCand .z5SkipBreak true true ys h'.z) with
        | some _ => rfl
        | none =>
          have := List.findSome?_eq_none_iff.mp hff h'.k hk_mem
          rw [this] at hstep_z5; cases hstep_z5
      cases ho2 : onlineScanHitCand? .z5SkipBreak .current true xs seed false with
      | none =>
        exfalso
        unfold onlineScanHitCand? at ho2
        have hnone_t := List.findSome?_eq_none_iff.mp ho2 t ht_mem
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hsome_t
        change (scanHitCand? .z5SkipBreak .current true ys seed false).map (fun h => (t, h)) = none at hnone_t
        rw [hv] at hnone_t
        cases hnone_t
      | some p2 =>
        have e2 := (cand_cutEnd_eq_extStop_online .z5SkipBreak .current true ho2).1
        simp only [Option.map_some, Option.some.injEq]
        omega

/-! ### 途径二（`earlyTimingPullback`）与全部候选的精确关系 -/

/-- 只要 `earlyTimingPullback xs seed j = true`，则全部候选必然闭合于最大前枢终点 `zStop = seed + extRun xs seed`，
    且 `zStop + 3 ≤ j`（因此当途径二与无上限候选同时闭合时，二者块尾永不相等）。 -/
theorem earlyTimingPullback_implies_all_close_and_lt
    (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs : List (Seg P)} {seed j : Nat}
    (hetp : earlyTimingPullback xs seed j = true) :
    firstOnlineBreakOrExpandCand? sp cp sameSide xs seed false = some (seed + extRun xs seed, false) ∧
    seed + extRun xs seed + 3 ≤ j := by
  unfold earlyTimingPullback at hetp
  dsimp only at hetp
  set ys := xs.take j
  obtain ⟨extra, _, hmatch⟩ := List.any_eq_true.mp hetp
  cases hw : Center.window? ys seed (seed + 3 + extra) with
  | none => rw [hw] at hmatch; cases hmatch
  | some z =>
    rw [hw] at hmatch
    dsimp only at hmatch
    cases hdep : (z.departureIndex? .up ys <|> z.departureIndex? .down ys) with
    | none => rw [hdep] at hmatch; simp at hmatch
    | some k =>
      rw [hdep] at hmatch
      simp only [Option.bind_some] at hmatch
      cases hfs : firstSeedFrom ys (k + 1) with
      | none => rw [hfs] at hmatch; simp at hmatch
      | some n =>
        rw [hfs] at hmatch
        simp only [Option.any_some] at hmatch
        cases hwn : Center.window? ys n j with
        | none => rw [hwn] at hmatch; cases hmatch
        | some nxt =>
          -- z 有 departureIndex?，故 ys[z.stop] 存在且不延伸 z
          have ⟨d, hdd⟩ : ∃ d, z.departureIndex? d ys = some k := by
            cases hu : z.departureIndex? .up ys with
            | some k1 => rw [hu] at hdep; cases hdep; exact ⟨.up, hu⟩
            | none => rw [hu] at hdep; exact ⟨.down, hdep⟩
          have ⟨next, hnx, hne⟩ : ∃ next, ys[z.stop]? = some next ∧ ¬ z.extendsWith next := by
            cases d with
            | up =>
              obtain ⟨s, hs, hup⟩ := departureIndex?_up_at_stop hdd
              refine ⟨s, hs, fun hov => not_lt_of_ge
                (le_trans (le_max_right _ _) (le_trans hov (min_le_left _ _))) hup⟩
            | down =>
              obtain ⟨s, hs, hdn⟩ := departureIndex?_down_at_stop hdd
              refine ⟨s, hs, fun hov => not_lt_of_ge
                (le_trans (le_max_left _ _) (le_trans hov (min_le_right _ _))) hdn⟩
          -- 证明 z 是 ys（进而也是 xs）的最大延伸前枢
          obtain ⟨hstart, hstop, hge3, hzle, hcov⟩ := window_props hw
          have hnext_lt : z.stop < ys.length := (List.getElem?_eq_some_iff.mp hnx).1
          have hext_ys : extRun ys seed = z.stop - seed := by
            have hdrop : ys.drop seed = z.a :: z.b :: z.c :: (z.more ++ next :: ys.drop (z.stop + 1)) := by
              have h1 : ys.drop seed = (ys.drop seed).take (z.stop - seed) ++ (ys.drop seed).drop (z.stop - seed) :=
                (List.take_append_drop (z.stop - seed) (ys.drop seed)).symm
              have h2 : (ys.drop seed).take (z.stop - seed) = z.cover := by simpa [List.extract, hstop] using hcov
              have h3 : (ys.drop seed).drop (z.stop - seed) = next :: ys.drop (z.stop + 1) := by
                rw [List.drop_drop, show seed + (z.stop - seed) = z.stop by omega,
                    List.drop_eq_getElem_cons hnext_lt]
                have hget : ys[z.stop] = next := Option.some.inj ((List.getElem?_eq_getElem hnext_lt).symm.trans hnx)
                rw [hget]
              rw [h1, h2, h3]; rfl
            unfold extRun
            rw [hdrop]
            simp only [z.seed, ↓reduceDIte]
            have hall : ∀ s ∈ z.more, decide (overlaps (⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ : Bar P) s.range) = true :=
              fun s hs => decide_eq_true (z.extension s hs)
            have hfx : decide (overlaps (⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ : Bar P) next.range) = false :=
              decide_eq_false hne
            rw [takeWhile_append_stop _ z.more _ next hall hfx]
            have : z.stop = seed + (3 + z.more.length) := by
              rw [← hstart]; unfold Center.stop Center.cover; simp; omega
            omega
          have hw_max_ys : Center.window? ys seed (seed + extRun ys seed) = some z := by
            rw [hext_ys, show seed + (z.stop - seed) = seed + 3 + extra by omega]; exact hw
          have hpre : ys <+: xs := List.take_prefix j xs
          obtain ⟨hext_xs, hw_max_xs, _⟩ := extRun_prefix_eq hpre hw_max_ys hnx hne
          -- z.stop + 3 ≤ j
          have ht3 := thirdAt_of_departureIndex?_eq_some hdd
          have hk_ge_stop : z.stop - 1 ≤ k := by have := (thirdAt_info ht3).2.1; omega
          have hn_ge : k + 1 ≤ n := (firstSeedFrom_info hfs).1
          have hnj : n + 3 ≤ j := (window_props hwn).2.2.1
          have hlt_j : seed + extRun xs seed + 3 ≤ j := by rw [hext_xs, hext_ys]; omega
          -- z 在 ys 上有第三类破坏，所以在 xs 上亦有第三类破坏，在线必在 k+2 走 .viaThird 命中
          have hdest_ys : z.destroyed ys = true := by
            unfold Center.destroyed
            cases d <;> simp [hdd]
          -- 推出 z.destroyed xs = true
          have hdest_xs : z.destroyed xs = true := by
            have hk_lt_ys : k + 1 < ys.length := by
              have hsh := (thirdAt_info ht3).2.2
              unfold Center.thirdShapeAt at hsh
              cases hlk : ys[k]? with
              | none => simp [hlk] at hsh
              | some _ =>
                cases hbk : ys[k + 1]? with
                | none => simp [hlk, hbk] at hsh
                | some _ => exact (List.getElem?_eq_some_iff.mp hbk).1
            have hzle' : z.stop ≤ ys.length := by rw [hstop]; exact hzle
            have ht3_xs : z.thirdAt d xs k = true := by
              rw [thirdAt_prefix_eq hpre hzle' hk_lt_ys]; exact ht3
            unfold Center.destroyed
            cases d <;> simp [departureIndex?_eq_some_of_thirdAt ht3_xs]
          -- 先看 requireThird 在线必命中于 (k + 2, hit)，且 hit.hasExp = false
          have hon3_some := (online_requireThird_isSome_iff_destroyed sp sameSide xs seed false).mpr ⟨z, hw_max_xs, hdest_xs⟩
          obtain ⟨⟨t3, hit3⟩, hon3⟩ := Option.isSome_iff_exists.mp hon3_some
          have ⟨ht3_eq, _, hexp3_false⟩ := online_requireThird_short hon3
          have hcut3 := (cand_cutEnd_eq_extStop_online sp .requireThird sameSide hon3).1
          -- 证明任意 cp 的在线命中与 requireThird 在线命中相同（因为 t3 = hit3.k + 2 ≤ z.stop + 2，此前无扩展命中）
          have hon_cur : onlineScanHitCand? sp .current sameSide xs seed false =
              onlineScanHitCand? sp .requireThird sameSide xs seed false := by
            unfold onlineScanHitCand?
            apply findSome?_range_eq_of_first
            intro t ht hall
            congr 1
            unfold scanHitCand?
            cases hwt : Center.window? (xs.take t) seed (seed + extRun (xs.take t) seed) with
            | none => rfl
            | some zt =>
              simp only [bind, Option.bind]
              cases hnt : (xs.take t)[zt.stop]? with
              | none => rfl
              | some nxt_t =>
                by_cases hext_t : zt.extendsWith nxt_t
                · simp [hext_t]
                · simp only [decide_eq_false hext_t, Bool.false_eq_true, ↓reduceIte]
                  have hpre_t : xs.take t <+: xs := List.take_prefix t xs
                  obtain ⟨_, hwt_xs, _⟩ := extRun_prefix_eq hpre_t hwt hnt hext_t
                  rw [hw_max_xs] at hwt_xs; cases hwt_xs
                  have ht_le_t3 : t ≤ t3 := by
                    by_contra hgt
                    have hnone := (hall t3 (by omega)).2
                    unfold onlineScanHitCand? at hon3
                    obtain ⟨t3', _, hm3, _⟩ := findSome?_range_minimal hon3
                    obtain ⟨h3', hh3', heq3⟩ := Option.map_eq_some_iff.mp hm3
                    cases heq3
                    rw [hh3'] at hnone; cases hnone
                  have hhit3_le : hit3.k ≤ z.stop := by
                    unfold onlineScanHitCand? at hon3
                    obtain ⟨t3', _, hm3, _⟩ := findSome?_range_minimal hon3
                    obtain ⟨h3', hh3', heq3⟩ := Option.map_eq_some_iff.mp hm3
                    cases heq3
                    obtain ⟨hw3, ⟨nx3, hn3, hne3⟩, hkge3, _, hst3⟩ := scanHitCand?_some_props hh3'
                    have hg := scanStepCand_hit_geometry hw3 hn3 hne3 hkge3 hst3
                    obtain ⟨_, hwx3, _⟩ := extRun_prefix_eq (List.take_prefix t3 xs) hw3 hn3 hne3
                    rw [hw_max_xs] at hwx3; cases hwx3
                    exact hg.2.2.2.1
                  have hshort : (xs.take t).length < z.stop + 3 := by
                    have : (xs.take t).length ≤ t := by simp
                    omega
                  exact findSome?_congr _ _ _ (fun m hm => by
                    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hm
                    exact scanStepCand_short_eq_false hwt hnt hext_t (by omega) hshort)
          have hon_eq : onlineScanHitCand? sp cp sameSide xs seed false =
              onlineScanHitCand? sp .requireThird sameSide xs seed false := by
            cases cp with
            | requireThird => rfl
            | current => exact hon_cur
            | thirdFirst => rw [online_thirdFirst_eq_current]; exact hon_cur
          refine ⟨?_, hlt_j⟩
          unfold firstOnlineBreakOrExpandCand?
          rw [hon_eq, hon3, Option.map_some, hcut3, hexp3_false]

end BaselineAndReductions

end ChanExplore.Step2477

