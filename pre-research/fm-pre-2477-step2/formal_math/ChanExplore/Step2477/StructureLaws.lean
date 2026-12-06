import ChanExplore.Step2477.Candidates

/-!
# 票 #2477 第二步（B 项）：候选完整块规则的结构性质检验

对参数化家族 `candRule.{u} sp cp sameSide`（覆盖全部 7 个不重复完整块规则及全部折叠别名），
逐项建立：
1. 规则级唯一占优 `DeterministicRule`；
2. 合法块至少三段 `MinThree`；
3. 主干五项接口律：`LawContracts`、`LawSeeded`、`LawOrderInvariant`、`LawMirrorInvariant`、`LawStable` 及组合 `InterfaceLaws`；
4. 主干规范塔（顶层只查起点 0）的存在与唯一（`LocalCanonicalUnique`、`CanonicalUniqueSpec`、子类型对象相等、消去前件的闭环定理）；
5. 在线确认的块尾不被后续追加改写（`Prop4_OnlineMonotone` 与确认块尾永久唯一占优定理）；
6. 非空真活跃见证（`bPos` 上对全部配置 `positiveCandidate = true`）；
7. 补充的扫描器级性质（`Prop1`、`Prop1b`、`Prop2`、`Prop3`、`Prop5`、`Prop6`、`Prop7` 及自起点同侧）。
-/

namespace ChanExplore.Step2477

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Limits Chan.Defs.Path
open Chan.Proofs.Fm10bExpandBranch Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower

universe u

section OrderEmbCand

variable {A B : Type u} [LinearOrder A] [LinearOrder B] (f : OrderEmb A B)

theorem sameSideExpands_mapEmb (side : Dir) (z1 z2 : Center A) :
    sameSideExpands side (centerMapEmb f z1) (centerMapEmb f z2) =
      sameSideExpands side z1 z2 := by
  unfold sameSideExpands
  rw [relPos_mapEmb]

theorem hasExpFrom_mapEmb (sameSide : Bool) (xs : List (Seg A)) (z : Center A)
    (side : Dir) (start : Nat) :
    hasExpFrom sameSide (xs.map (Seg.mapEmb f)) (centerMapEmb f z) side start =
      hasExpFrom sameSide xs z side start := by
  unfold hasExpFrom
  rw [firstSeedFrom_mapEmb]
  cases firstSeedFrom xs start with
  | none => rfl
  | some n =>
    simp only [extRun_mapEmb, window?_mapEmb]
    congr 1; funext extra
    cases Center.window? xs n (n + 3 + extra) with
    | none => rfl
    | some nxt =>
      cases sameSide <;> simp [sameSideExpands_mapEmb, expandsWith_mapEmb]

def scanHitMapEmb (h : ScanHit A) : ScanHit B :=
  ⟨centerMapEmb f h.z, h.k, h.side, h.cutEnd, h.hasExp, h.branch⟩

theorem scanStepCand_mapEmb (sp : ExpStartPolicy) (allow sameSide : Bool)
    (xs : List (Seg A)) (z : Center A) (k : Nat) :
    scanStepCand sp allow sameSide (xs.map (Seg.mapEmb f)) (centerMapEmb f z) k =
      (scanStepCand sp allow sameSide xs z k).map (scanHitMapEmb f) := by
  unfold scanStepCand
  simp only [List.getElem?_map, Option.bind_eq_bind]
  cases xs[k]? with
  | none => rfl
  | some leave =>
    cases xs[k + 1]? with
    | none => rfl
    | some back =>
      simp only [Option.map_some, Option.bind_some, Seg.mapEmb, thirdAt_mapEmb]
      have hgate : gateB (centerMapEmb f z) k = gateB z k := by
        unfold gateB; rw [centerMapEmb_start, centerMapEmb_stop]
      have hstart_eq : ∀ ce, expSearchStart sp (centerMapEmb f z) k ce = expSearchStart sp z k ce := by
        intro ce; cases sp <;> simp [expSearchStart, centerMapEmb_stop]
      cases back.dir.flip with
      | up =>
        have hcr : decide ((centerMapEmb f z).core.hi < (mapBarEmb f leave.range).hi) =
            decide (z.core.hi < leave.range.hi) := by
          simp [centerMapEmb_core, mapBarEmb, emb_lt_iff]
        have hgp : decide ((centerMapEmb f z).leavesUp ⟨leave.dir, mapBarEmb f leave.range, leave.source⟩) =
            decide (z.leavesUp leave) := by
          simp [Center.leavesUp, strictAbove, centerMapEmb_core, mapBarEmb, emb_lt_iff]
        simp only [hcr, hgp, hstart_eq, hasExpFrom_mapEmb, hgate]
        cases decide (z.leavesUp leave) <;> (simp only [↓reduceIte, Bool.false_eq_true]; split; exact rfl; split <;> rfl)
      | down =>
        have hcr : decide ((mapBarEmb f leave.range).lo < (centerMapEmb f z).core.lo) =
            decide (leave.range.lo < z.core.lo) := by
          simp [centerMapEmb_core, mapBarEmb, emb_lt_iff]
        have hgp : decide ((centerMapEmb f z).leavesDown ⟨leave.dir, mapBarEmb f leave.range, leave.source⟩) =
            decide (z.leavesDown leave) := by
          simp [Center.leavesDown, strictBelow, centerMapEmb_core, mapBarEmb, emb_lt_iff]
        simp only [hcr, hgp, hstart_eq, hasExpFrom_mapEmb, hgate]
        cases decide (z.leavesDown leave) <;> (simp only [↓reduceIte, Bool.false_eq_true]; split; exact rfl; split <;> rfl)

private theorem findSome?_map_comm {α β γ : Type _} (l : List α) (g : α → Option β) (m : β → γ) :
    l.findSome? (fun x => (g x).map m) = (l.findSome? g).map m := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.findSome?_cons]
    cases g a with
    | none => exact ih
    | some _ => rfl

theorem scanHitCand?_mapEmb (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    scanHitCand? sp cp sameSide (xs.map (Seg.mapEmb f)) seed req =
      (scanHitCand? sp cp sameSide xs seed req).map (scanHitMapEmb f) := by
  unfold scanHitCand?
  simp only [extRun_mapEmb, window?_mapEmb, Option.bind_eq_bind, List.length_map]
  cases Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    simp only [Option.map_some, Option.bind_some, centerMapEmb_stop, List.getElem?_map]
    cases xs[z.stop]? with
    | none => rfl
    | some next =>
      simp only [Option.map_some, Option.bind_some]
      have hext : decide ((centerMapEmb f z).extendsWith (next.mapEmb f)) = decide (z.extendsWith next) := by
        simp only [Center.extendsWith, centerMapEmb_core, Seg.mapEmb]
        exact decide_eq_decide.mpr (mapBarEmb_overlaps f z.core next.range)
      rw [hext]
      split
      · rfl
      · have hfind : ∀ allow,
            ((List.range (xs.length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
              (scanStepCand sp allow sameSide (xs.map (Seg.mapEmb f)) (centerMapEmb f z)) =
            (((List.range (xs.length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
              (scanStepCand sp allow sameSide xs z)).map (scanHitMapEmb f) := by
          intro allow
          rw [← findSome?_map_comm]
          exact findSome?_congr _ _ _ (fun k _ => scanStepCand_mapEmb f sp allow sameSide xs z k)
        cases cp with
        | current => exact hfind (!req)
        | requireThird => exact hfind false
        | thirdFirst =>
          rw [hfind false]
          cases ((List.range (xs.length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
              (scanStepCand sp false sameSide xs z) with
          | some h => rfl
          | none =>
            cases req with
            | true => rfl
            | false => simpa using hfind true

theorem firstOnlineBreakOrExpandCand?_mapEmb (sp : ExpStartPolicy) (cp : ClosurePolicy)
    (sameSide : Bool) (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpandCand? sp cp sameSide (xs.map (Seg.mapEmb f)) seed req =
      firstOnlineBreakOrExpandCand? sp cp sameSide xs seed req := by
  unfold firstOnlineBreakOrExpandCand? onlineScanHitCand?
  rw [List.length_map]
  have h1 : ∀ l : List Nat,
      (l.findSome? fun t =>
        (scanHitCand? sp cp sameSide ((xs.map (Seg.mapEmb f)).take t) seed req).map (fun h => (t, h))).map
        (fun p => (p.2.cutEnd, p.2.hasExp)) =
      (l.findSome? fun t =>
        (scanHitCand? sp cp sameSide (xs.take t) seed req).map (fun h => (t, h))).map
        (fun p => (p.2.cutEnd, p.2.hasExp)) := by
    intro l
    induction l with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.findSome?_cons]
      have hhead : scanHitCand? sp cp sameSide ((xs.map (Seg.mapEmb f)).take t) seed req =
          (scanHitCand? sp cp sameSide (xs.take t) seed req).map (scanHitMapEmb f) := by
        rw [take_map, scanHitCand?_mapEmb]
      rw [hhead]
      cases scanHitCand? sp cp sameSide (xs.take t) seed req with
      | none => exact ih
      | some h => rfl
  exact h1 _

theorem completesCand_mapEmb (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg A)) (i j : Nat) :
    completesCand sp cp sameSide (xs.map (Seg.mapEmb f)) i j =
      completesCand sp cp sameSide xs i j := by
  unfold completesCand
  simp only [firstSeedFrom_mapEmb, firstOnlineBreakOrExpandCand?_mapEmb]

end OrderEmbCand

section DualCand

variable {A : Type u} [LinearOrder A]

theorem sameSideExpands_dual (side : Dir) (z1 z2 : Center A) :
    sameSideExpands side.flip z1.dual z2.dual = sameSideExpands side z1 z2 := by
  unfold sameSideExpands relPos
  rw [zZone_dual, zZone_dual]
  have hgu : gapUp (dualCoreHull z1.zZone).hull (dualCoreHull z2.zZone).hull ↔
      gapDown z1.zZone.hull z2.zZone.hull := by
    simp [dualCoreHull, gapUp, gapDown, dualBar]
  have hgd : gapDown (dualCoreHull z1.zZone).hull (dualCoreHull z2.zZone).hull ↔
      gapUp z1.zZone.hull z2.zZone.hull := by
    simp [dualCoreHull, gapUp, gapDown, dualBar]
  have hcu : gapUp (dualCoreHull z1.zZone).core (dualCoreHull z2.zZone).core ↔
      gapDown z1.zZone.core z2.zZone.core := by
    simp [dualCoreHull, gapUp, gapDown, dualBar]
  have hcd : gapDown (dualCoreHull z1.zZone).core (dualCoreHull z2.zZone).core ↔
      gapUp z1.zZone.core z2.zZone.core := by
    simp [dualCoreHull, gapUp, gapDown, dualBar]
  have hnot_both : ¬ (gapUp z1.zZone.core z2.zZone.core ∧ gapDown z1.zZone.core z2.zZone.core) := by
    rintro ⟨h1, h2⟩
    exact lt_asymm (lt_of_lt_of_le (lt_of_le_of_lt z1.zZone.core.ordered h1) z2.zZone.core.ordered) h2
  simp only [hgu, hgd, hcu, hcd]
  cases side <;>
  by_cases a : gapUp z1.zZone.hull z2.zZone.hull <;>
  by_cases b : gapDown z1.zZone.hull z2.zZone.hull <;>
  by_cases c : gapUp z1.zZone.core z2.zZone.core <;>
  by_cases d : gapDown z1.zZone.core z2.zZone.core
  all_goals first
    | exact False.elim (hnot_both ⟨c, d⟩)
    | simp [Dir.flip, a, b, c, d]

theorem hasExpFrom_dual (sameSide : Bool) (xs : List (Seg A)) (z : Center A)
    (side : Dir) (start : Nat) :
    hasExpFrom sameSide (xs.map dualSeg) z.dual side.flip start =
      hasExpFrom sameSide xs z side start := by
  unfold hasExpFrom
  rw [firstSeedFrom_dual]
  cases firstSeedFrom xs start with
  | none => rfl
  | some n =>
    simp only [extRun_dual, window?_dual]
    congr 1; funext extra
    cases Center.window? xs n (n + 3 + extra) with
    | none => rfl
    | some nxt =>
      cases sameSide <;> simp [sameSideExpands_dual, expandsWith_dual]

def scanHitDual (h : ScanHit A) : ScanHit (OrderDual A) :=
  ⟨h.z.dual, h.k, h.side.flip, h.cutEnd, h.hasExp, h.branch⟩

theorem scanStepCand_dual (sp : ExpStartPolicy) (allow sameSide : Bool)
    (xs : List (Seg A)) (z : Center A) (k : Nat) :
    scanStepCand sp allow sameSide (xs.map dualSeg) z.dual k =
      (scanStepCand sp allow sameSide xs z k).map scanHitDual := by
  unfold scanStepCand
  simp only [List.getElem?_map, Option.bind_eq_bind]
  cases xs[k]? with
  | none => rfl
  | some leave =>
    cases xs[k + 1]? with
    | none => rfl
    | some back =>
      simp only [Option.map_some, Option.bind_some, dualSeg]
      have hgate : gateB z.dual k = gateB z k := by
        unfold gateB; rw [dual_start, dual_stop]
      have hstart_eq : ∀ ce, expSearchStart sp z.dual k ce = expSearchStart sp z k ce := by
        intro ce; cases sp <;> simp [expSearchStart, dual_stop]
      cases hbd : back.dir with
      | up =>
        have hth : z.dual.thirdAt .up (xs.map dualSeg) k = z.thirdAt .down xs k :=
          thirdAt_dual z .up xs k
        have hcr : decide (z.dual.core.hi < (dualBar leave.range).hi) =
            decide (leave.range.lo < z.core.lo) := by
          simp [dual_core, dualBar]
        have hgp : decide (z.dual.leavesUp ⟨leave.dir.flip, dualBar leave.range, leave.source⟩) =
            decide (z.leavesDown leave) := by
          simp [Center.leavesUp, Center.leavesDown, strictAbove, strictBelow, dual_core, dualBar]
        simp only [Dir.flip, hth, hcr, hgp, hstart_eq, hgate]
        have hexp_eq : ∀ ce, hasExpFrom sameSide (xs.map dualSeg) z.dual .up ce =
            hasExpFrom sameSide xs z .down ce := fun ce => by
          simpa [Dir.flip] using hasExpFrom_dual sameSide xs z .down ce
        simp only [hexp_eq]
        cases decide (z.leavesDown leave) <;>
          (simp only [↓reduceIte, Bool.false_eq_true]; split; exact rfl; split <;> rfl)
      | down =>
        have hth : z.dual.thirdAt .down (xs.map dualSeg) k = z.thirdAt .up xs k :=
          thirdAt_dual z .down xs k
        have hcr : decide ((dualBar leave.range).lo < z.dual.core.lo) =
            decide (z.core.hi < leave.range.hi) := by
          simp [dual_core, dualBar]
        have hgp : decide (z.dual.leavesDown ⟨leave.dir.flip, dualBar leave.range, leave.source⟩) =
            decide (z.leavesUp leave) := by
          simp [Center.leavesUp, Center.leavesDown, strictAbove, strictBelow, dual_core, dualBar]
        simp only [Dir.flip, hth, hcr, hgp, hstart_eq, hgate]
        have hexp_eq : ∀ ce, hasExpFrom sameSide (xs.map dualSeg) z.dual .down ce =
            hasExpFrom sameSide xs z .up ce := fun ce => by
          simpa [Dir.flip] using hasExpFrom_dual sameSide xs z .up ce
        simp only [hexp_eq]
        cases decide (z.leavesUp leave) <;>
          (simp only [↓reduceIte, Bool.false_eq_true]; split; exact rfl; split <;> rfl)

theorem scanHitCand?_dual (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    scanHitCand? sp cp sameSide (xs.map dualSeg) seed req =
      (scanHitCand? sp cp sameSide xs seed req).map scanHitDual := by
  unfold scanHitCand?
  simp only [extRun_dual, window?_dual, Option.bind_eq_bind, List.length_map]
  cases Center.window? xs seed (seed + extRun xs seed) with
  | none => rfl
  | some z =>
    simp only [Option.map_some, Option.bind_some, dual_stop, List.getElem?_map]
    cases xs[z.stop]? with
    | none => rfl
    | some next =>
      simp only [Option.map_some, Option.bind_some]
      have hext : decide (z.dual.extendsWith (dualSeg next)) = decide (z.extendsWith next) := by
        simp only [Center.extendsWith, dual_core, dualSeg]
        exact decide_eq_decide.mpr (dualBar_overlaps z.core next.range)
      rw [hext]
      split
      · rfl
      · have hfind : ∀ allow,
            ((List.range (xs.length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
              (scanStepCand sp allow sameSide (xs.map dualSeg) z.dual) =
            (((List.range (xs.length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
              (scanStepCand sp allow sameSide xs z)).map scanHitDual := by
          intro allow
          rw [← findSome?_map_comm]
          exact findSome?_congr _ _ _ (fun k _ => scanStepCand_dual sp allow sameSide xs z k)
        cases cp with
        | current => exact hfind (!req)
        | requireThird => exact hfind false
        | thirdFirst =>
          rw [hfind false]
          cases ((List.range (xs.length - (z.stop - 1))).map (z.stop - 1 + ·)).findSome?
              (scanStepCand sp false sameSide xs z) with
          | some h => rfl
          | none =>
            cases req with
            | true => rfl
            | false => simpa using hfind true

theorem firstOnlineBreakOrExpandCand?_dual (sp : ExpStartPolicy) (cp : ClosurePolicy)
    (sameSide : Bool) (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstOnlineBreakOrExpandCand? sp cp sameSide (xs.map dualSeg) seed req =
      firstOnlineBreakOrExpandCand? sp cp sameSide xs seed req := by
  unfold firstOnlineBreakOrExpandCand? onlineScanHitCand?
  rw [List.length_map]
  have h1 : ∀ l : List Nat,
      (l.findSome? fun t =>
        (scanHitCand? sp cp sameSide ((xs.map dualSeg).take t) seed req).map (fun h => (t, h))).map
        (fun p => (p.2.cutEnd, p.2.hasExp)) =
      (l.findSome? fun t =>
        (scanHitCand? sp cp sameSide (xs.take t) seed req).map (fun h => (t, h))).map
        (fun p => (p.2.cutEnd, p.2.hasExp)) := by
    intro l
    induction l with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.findSome?_cons]
      have hhead : scanHitCand? sp cp sameSide ((xs.map dualSeg).take t) seed req =
          (scanHitCand? sp cp sameSide (xs.take t) seed req).map scanHitDual := by
        rw [take_map, scanHitCand?_dual]
      rw [hhead]
      cases scanHitCand? sp cp sameSide (xs.take t) seed req with
      | none => exact ih
      | some h => rfl
  exact h1 _

theorem completesCand_dual (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (xs : List (Seg A)) (i j : Nat) :
    completesCand sp cp sameSide (xs.map dualSeg) i j =
      completesCand sp cp sameSide xs i j := by
  unfold completesCand
  simp only [firstSeedFrom_dual, firstOnlineBreakOrExpandCand?_dual]

end DualCand

section PrefixStabilityCand

variable {A : Type u} [LinearOrder A]

/-- 任意候选在线结构化扫描器的前缀单调性：前缀已命中则在任意延拓上仍返回同一 `(t, hit)`。 -/
theorem onlineScanHitCand?_prefix (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs ys : List (Seg A)} (hpre : xs <+: ys) {seed : Nat} {req : Bool} {v : Nat × ScanHit A}
    (hv : onlineScanHitCand? sp cp sameSide xs seed req = some v) :
    onlineScanHitCand? sp cp sameSide ys seed req = some v := by
  unfold onlineScanHitCand? at hv ⊢
  have hlen := hpre.length_le
  have hsplit : List.range (ys.length + 1) =
      List.range (xs.length + 1) ++ (List.range (ys.length - xs.length)).map (xs.length + 1 + ·) := by
    apply List.ext_getElem
    · simp; omega
    · intro n hn _
      simp only [List.length_range] at hn
      rw [List.getElem_range]
      by_cases h1 : n < xs.length + 1
      · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
      · rw [List.getElem_append_right (by simp; omega)]
        simp; omega
  rw [hsplit, List.findSome?_append]
  have heq : (List.range (xs.length + 1)).findSome?
      (fun t => (scanHitCand? sp cp sameSide (ys.take t) seed req).map (fun h => (t, h))) =
      (List.range (xs.length + 1)).findSome?
      (fun t => (scanHitCand? sp cp sameSide (xs.take t) seed req).map (fun h => (t, h))) := by
    apply findSome?_congr
    intro t ht
    have ht' := List.mem_range.mp ht
    rw [take_prefix hpre (by omega)]
  rw [heq, hv]
  rfl

theorem firstOnlineBreakOrExpandCand?_prefix (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs ys : List (Seg A)} (hpre : xs <+: ys) {seed : Nat} {req : Bool} {v : Nat × Bool}
    (hv : firstOnlineBreakOrExpandCand? sp cp sameSide xs seed req = some v) :
    firstOnlineBreakOrExpandCand? sp cp sameSide ys seed req = some v := by
  unfold firstOnlineBreakOrExpandCand? at hv ⊢
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hv
  rw [onlineScanHitCand?_prefix sp cp sameSide hpre hp]
  rfl

theorem completesCand_prefix (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {xs ys : List (Seg A)} (hpre : xs <+: ys) {i j : Nat}
    (h : completesCand sp cp sameSide xs i j = true) :
    completesCand sp cp sameSide ys i j = true := by
  unfold completesCand at h ⊢
  cases hs : firstSeedFrom xs i with
  | none => simp [hs] at h
  | some seed =>
    simp only [hs, beq_iff_eq] at h
    obtain ⟨v, hv, hvf⟩ := Option.map_eq_some_iff.mp h
    rw [firstSeedFrom_prefix hpre hs]
    simp only [firstOnlineBreakOrExpandCand?_prefix sp cp sameSide hpre hv,
      Option.map_some, hvf, beq_self_eq_true]

/-- 在线不反悔（主干 `Prop4_OnlineMonotone`）：对全部候选成立。 -/
theorem candRule_online_monotone (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    Prop4_OnlineMonotone (fun xs seed req => firstOnlineBreakOrExpandCand? sp cp sameSide xs seed req) := by
  intro P _ xs tail seed req res hres
  exact firstOnlineBreakOrExpandCand?_prefix sp cp sameSide ⟨tail, rfl⟩ hres

end PrefixStabilityCand

section BlockRuleStructureTheorems

/-- B 项检验 1：规则级唯一占优 `DeterministicRule` 对全部候选成立（宇宙多态）。 -/
theorem candRule_det (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    DeterministicRule (candRule.{u} sp cp sameSide) := by
  intro A _ k xs past i
  apply det_at
  intro j l hj hl
  obtain ⟨_, hr, _⟩ := pref_info _ hj
  obtain ⟨_, hs, _⟩ := pref_info _ hl
  change (if completesCand sp cp sameSide xs i j then some 0 else none) = some _ at hr
  change (if completesCand sp cp sameSide xs i l then some 0 else none) = some _ at hs
  split at hr <;> split at hs <;> try contradiction
  rename_i hcj hcl
  exact cand_agree_when_both_some sp cp sameSide sp cp sameSide hcj hcl

/-- B 项检验 2：合法块至少三段 `MinThree` 对全部候选成立（宇宙多态）。 -/
theorem candRule_minThree (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    MinThree (candRule.{u} sp cp sameSide) := by
  intro A _ k xs past i j sc h
  change (if completesCand sp cp sameSide xs i j then some 0 else none) = some sc at h
  split at h
  · rename_i hcomp
    unfold completesCand firstOnlineBreakOrExpandCand? at hcomp
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at hcomp
    | some seed =>
      simp only [hs, beq_iff_eq] at hcomp
      cases ho : onlineScanHitCand? sp cp sameSide xs seed false with
      | none => simp [ho] at hcomp
      | some p =>
        simp only [ho, Option.map_some, Option.some.injEq] at hcomp
        have hi := firstSeedFrom_info hs
        have hb := cand_cutEnd_eq_extStop_online sp cp sameSide ho
        omega
  · contradiction

/-- B 项检验 3.1：接口律一（边界合约 `LawContracts`）对全部候选成立。 -/
theorem candRule_contracts (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    LawContracts (candRule.{u} sp cp sameSide) := by
  intro A _ k xs past i j h
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
  change (if completesCand sp cp sameSide xs i j then some 0 else none) = some sc at hsc
  split at hsc
  · rename_i hcomp
    unfold completesCand firstOnlineBreakOrExpandCand? at hcomp
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at hcomp
    | some seed =>
      simp only [hs, beq_iff_eq] at hcomp
      cases ho : onlineScanHitCand? sp cp sameSide xs seed false with
      | none => simp [ho] at hcomp
      | some p =>
        simp only [ho, Option.map_some, Option.some.injEq] at hcomp
        have hi := firstSeedFrom_info hs
        have hb := cand_cutEnd_eq_extStop_online sp cp sameSide ho
        omega
  · contradiction

/-- B 项检验 3.2：接口律二（成核要求 `LawSeeded`）对全部候选成立。 -/
theorem candRule_seeded (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    LawSeeded (candRule.{u} sp cp sameSide) := by
  intro A _ k xs past i j h
  obtain ⟨sc, hsc⟩ := Option.isSome_iff_exists.mp h
  change (if completesCand sp cp sameSide xs i j then some 0 else none) = some sc at hsc
  split at hsc
  · rename_i hcomp
    unfold completesCand firstOnlineBreakOrExpandCand? at hcomp
    cases hs : firstSeedFrom xs i with
    | none => simp [hs] at hcomp
    | some seed =>
      simp only [hs, beq_iff_eq] at hcomp
      cases ho : onlineScanHitCand? sp cp sameSide xs seed false with
      | none => simp [ho] at hcomp
      | some p =>
        simp only [ho, Option.map_some, Option.some.injEq] at hcomp
        have hi := firstSeedFrom_info hs
        have hb := cand_cutEnd_eq_extStop_online sp cp sameSide ho
        refine ⟨by omega, ?_⟩
        apply List.any_eq_true.mpr
        refine ⟨seed - i, List.mem_range.mpr (by omega), ?_⟩
        rw [show i + (seed - i) = seed by omega]
        exact canSeedCenter_of_window3 hi.2.1
  · contradiction

/-- B 项检验 3.3：接口律三（序嵌入不变 `LawOrderInvariant`）对全部候选成立。 -/
theorem candRule_orderInvariant (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    LawOrderInvariant (candRule.{u} sp cp sameSide) := by
  intro A B _ _ k xs f past i j
  simp [candRule, completesCand_mapEmb]

/-- B 项检验 3.4：接口律四（镜像对偶不变 `LawMirrorInvariant`）对全部候选成立。 -/
theorem candRule_mirrorInvariant (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    LawMirrorInvariant (candRule.{u} sp cp sameSide) := by
  intro A _ k xs past i j
  simp [candRule, completesCand_dual]

private theorem candRule_score_zero {A : Type u} [LinearOrder A]
    (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    {k : Nat} {xs : List (Seg A)} {past : List Nat} {i j sc : Nat}
    (h : (candRule.{u} sp cp sameSide).rank k xs past i j = some sc) : sc = 0 := by
  change (if completesCand sp cp sameSide xs i j then some 0 else none) = some sc at h
  split at h <;> simp_all

/-- B 项检验 3.5：接口律五（已确认前缀稳定 `LawStable`）对全部候选成立。 -/
theorem candRule_stable (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    LawStable (candRule.{u} sp cp sameSide) := by
  intro A _ k xs ys past i j hcf hpre
  change completesCand sp cp sameSide xs i j = true at hcf
  have hlen := hpre.length_le
  have hbounds := candRule_contracts sp cp sameSide k xs past i j (by simp [candRule, hcf])
  have hcomp_y := completesCand_prefix sp cp sameSide hpre hcf
  have hpx : (candRule.{u} sp cp sameSide).preferred k xs past i j = true := by
    unfold BlockRule.preferred
    have hr : (candRule.{u} sp cp sameSide).rank k xs past i j = some 0 := by simp [candRule, hcf]
    rw [hr]
    simp only [hbounds.1, hbounds.2, and_self, decide_true, Bool.true_and]
    apply List.all_eq_true.mpr; intro e he
    have := candRule_score_zero sp cp sameSide (mem_ends _ k xs he).2.2
    simp [this]
  have hpy : (candRule.{u} sp cp sameSide).preferred k ys past i j = true := by
    unfold BlockRule.preferred
    have hr : (candRule.{u} sp cp sameSide).rank k ys past i j = some 0 := by simp [candRule, hcomp_y]
    rw [hr]
    simp only [hbounds.1, show j ≤ ys.length by omega, and_self, decide_true, Bool.true_and]
    apply List.all_eq_true.mpr; intro e he
    have := candRule_score_zero sp cp sameSide (mem_ends _ k ys he).2.2
    simp [this]
  exact ⟨by simp [candRule, hcf], hpx, by simp [candRule, hcf, hcomp_y], hpy, hcomp_y⟩

/-- B 项检验 3（总）：主干总接口律 `InterfaceLaws` 对全部候选成立（宇宙多态）。 -/
theorem candRule_interfaceLaws (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    InterfaceLaws (candRule.{u} sp cp sameSide) :=
  interfaceLaws_of_clauses
    (candRule_contracts sp cp sameSide)
    (candRule_seeded sp cp sameSide)
    (candRule_orderInvariant sp cp sameSide)
    (candRule_mirrorInvariant sp cp sameSide)
    (candRule_stable sp cp sameSide)

/-- B 项检验 4a：主干规范塔（顶层只查起点 0）的存在与切点唯一对全部候选成立。 -/
theorem candRule_localCanonical_unique {A : Type u} [LinearOrder A]
    (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (dir : CoarseDirPolicy) (base : AltSeq A) :
    LocalCanonicalUnique (candRule.{u} sp cp sameSide) dir base :=
  localCanonical_exists_unique (candRule_det sp cp sameSide) (candRule_minThree sp cp sameSide (A := A))

/-- B 项检验 4b：主干规范塔的存在与子类型对象相等对全部候选成立。 -/
theorem candRule_localCanonical_eq {A : Type u} [LinearOrder A]
    (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (dir : CoarseDirPolicy) (base : AltSeq A) :
    ∃ a : LocalCanonicalDecomp (candRule.{u} sp cp sameSide) dir base,
      ∀ b : LocalCanonicalDecomp (candRule.{u} sp cp sameSide) dir base, a = b :=
  localCanonical_exists_eq_of_unique (candRule_localCanonical_unique sp cp sameSide dir base)

/-- B 项检验 4c：主干 `CanonicalUniqueSpec` 对全部候选成立。 -/
theorem candRule_canonicalUniqueSpec {A : Type u} [LinearOrder A]
    (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (dir : CoarseDirPolicy) (extract : History A → AltSeq A) :
    CanonicalUniqueSpec (candRule.{u} sp cp sameSide) dir extract :=
  canonicalUniqueSpec_of_det_minThree extract (candRule_det sp cp sameSide) (candRule_minThree sp cp sameSide)

/-- B 项检验 4d：消去接口律前件的闭环规范塔存在唯一（对象相等）定理对全部候选成立。 -/
theorem candRule_closed_unique {A : Type u} [LinearOrder A]
    (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (dir : CoarseDirPolicy) (extract : History A → AltSeq A) (h : History A) :
    ∃ a : LocalCanonicalDecomp (candRule.{u} sp cp sameSide) dir (extract h),
      ∀ b : LocalCanonicalDecomp (candRule.{u} sp cp sameSide) dir (extract h), a = b :=
  closed_unique_from_spec (candRule_canonicalUniqueSpec sp cp sameSide dir extract)
    (candRule_interfaceLaws sp cp sameSide) h

/-- B 项检验 5：在线确认的块尾不被后续追加改写（延拓上保持唯一占优块尾 `winners = [j]` 且仍已确认）。 -/
theorem candRule_confirmed_end_permanent {A : Type u} [LinearOrder A]
    (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool)
    (k : Nat) (xs ys : List (Seg A)) (past : List Nat) (i j : Nat)
    (hcf : (candRule.{u} sp cp sameSide).confirmed k xs past i j = true)
    (hpre : xs <+: ys) :
    (candRule.{u} sp cp sameSide).confirmed k ys past i j = true ∧
    (candRule.{u} sp cp sameSide).rank k ys past i j = some 0 ∧
    winners (candRule.{u} sp cp sameSide) k ys past i = [j] := by
  have hst := candRule_stable sp cp sameSide k xs ys past i j hcf hpre
  have hbounds := candRule_contracts sp cp sameSide k ys past i j (by
    rw [hst.2.2.1]; exact hst.1)
  have hcf_y : completesCand sp cp sameSide ys i j = true := hst.2.2.2.2
  have hrank_y : (candRule.{u} sp cp sameSide).rank k ys past i j = some 0 := by
    simp [candRule, hcf_y]
  have hmem_ends : (j, 0) ∈ (candRule.{u} sp cp sameSide).ends k ys past i :=
    ranked_mem (candRule.{u} sp cp sameSide) hbounds.1 hbounds.2 hrank_y
  have hne : (candRule.{u} sp cp sameSide).ends k ys past i ≠ [] := by
    intro he; rw [he] at hmem_ends; cases hmem_ends
  have hlen1 : (winners (candRule.{u} sp cp sameSide) k ys past i).length = 1 := by
    simpa [winners] using candRule_det sp cp sameSide k ys past i hne
  have hj_mem : j ∈ winners (candRule.{u} sp cp sameSide) k ys past i := by
    unfold winners
    exact List.mem_map.mpr ⟨(j, 0), List.mem_filter.mpr ⟨hmem_ends, hst.2.2.2.1⟩, rfl⟩
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hlen1
  rw [hw] at hj_mem
  have hjw : j = w := by simpa using hj_mem
  subst hjw
  exact ⟨hst.2.2.2.2, hrank_y, hw⟩

/-- 非空真活跃见证：`bPos` 是严格交替共端输入，故全部候选在 `bPos` 起点 0 上均确认块尾 5。 -/
theorem candRule_live_bPos (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    positiveCandidate (candRule.{0} sp cp sameSide) 0 bPos.items 5 = true := by
  have halt : Alternating bPos.items := by
    intro n a b ha hb
    have hch : bPos.items.IsChain (fun x y => x.dir ≠ y.dir ∧ x.zigEnd = y.zigStart) := by decide +kernel
    have hlt : n + 1 < bPos.items.length := (List.getElem?_eq_some_iff.mp hb).1
    have hgeta : bPos.items[n]'(by omega) = a := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha)
    have hgetb : bPos.items[n + 1]'hlt = b := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hb)
    have hr := List.isChain_iff_getElem.mp hch n hlt
    rw [hgeta, hgetb] at hr; exact hr.1
  have hjoin : Joined bPos.items := by
    intro n a b ha hb
    have hch : bPos.items.IsChain (fun x y => x.dir ≠ y.dir ∧ x.zigEnd = y.zigStart) := by decide +kernel
    have hlt : n + 1 < bPos.items.length := (List.getElem?_eq_some_iff.mp hb).1
    have hgeta : bPos.items[n]'(by omega) = a := Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans ha)
    have hgetb : bPos.items[n + 1]'hlt = b := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hb)
    have hr := List.isChain_iff_getElem.mp hch n hlt
    rw [hgeta, hgetb] at hr; exact hr.2
  have heq := completesCand_all_eq_on_zigzag sp cp sameSide halt hjoin 0 5
  have hlive := nocap_live
  unfold positiveCandidate noCapRule at hlive
  unfold positiveCandidate candRule
  simpa [heq] using hlive

end BlockRuleStructureTheorems

section ScannerLevelSupplementary

/-- 扫描器补充性质 1（`fromStop` 与 `fromCutEnd` 满足严版 `Prop1_ConsecutiveCenters` 无跳枢）。 -/
theorem cand_fromStop_no_skip (cp : ClosurePolicy) (sameSide : Bool)
    {P : Type u} [LinearOrder P] {xs : List (Seg P)} {seed n m : Nat} {req : Bool} {hit : ScanHit P}
    (_h : scanHitCand? .fromStop cp sameSide xs seed req = some hit)
    (hfs : firstSeedFrom xs hit.z.stop = some n)
    (hm1 : hit.z.stop ≤ m) (hm2 : m < n) :
    (Center.window? xs m (m + 3)).isNone = true := by
  have hi := firstSeedFrom_info hfs
  have hfalse := hi.2.2 m hm1 hm2
  cases hw : Center.window? xs m (m + 3) <;> simp [hw] at hfalse ⊢

/-- 扫描器补充性质 2（全部候选均满足 `Prop2_FirstDeparture` 离开下标上界）。 -/
theorem cand_prop2_all (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    Prop2_FirstDeparture (fun xs seed req => scanHitCand? sp cp sameSide xs seed req) := by
  intro P _ xs seed hit hhit _hbr
  obtain ⟨hw, ⟨next, hn, hne⟩, hk_ge, _, hstep⟩ := scanHitCand?_some_props hhit
  have hgeom := scanStepCand_hit_geometry hw hn hne hk_ge hstep
  exact ⟨hgeom.2.2.2.1, fun j _ hj1 hj2 _ => by omega⟩

/-- 扫描器补充性质 3（`requireThird` 空真满足全序列 `Prop3_SameAnchor`）。 -/
theorem cand_prop3_requireThird (sp : ExpStartPolicy) (sameSide : Bool) :
    Prop3_SameAnchor (fun xs seed req => scanHitCand? sp .requireThird sameSide xs seed req) := by
  intro P _ xs seed hit hhit hbr
  unfold scanHitCand? at hhit
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => simp [hw] at hhit
  | some z =>
    simp only [hw, bind, Option.bind] at hhit
    cases hn : xs[z.stop]? with
    | none => simp [hn] at hhit
    | some next =>
      simp only [hn] at hhit
      by_cases hext : z.extendsWith next
      · simp [hext] at hhit
      · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte] at hhit
        obtain ⟨k, _, hstep⟩ := List.exists_of_findSome?_eq_some hhit
        obtain ⟨_, _, _, _, _, _, _, _, hcs⟩ := scanStepCand_cases hstep
        rcases hcs with ⟨h3, _, _⟩ | ⟨_, _, hf, _, _, _, _⟩
        · rw [hbr] at h3; cases h3
        · cases hf

/-- 扫描器补充性质 5（全部候选均满足在线两档序 `Prop5_TwoTierOrder`：因为两者命中必具同一切点 `seed + extRun`）。 -/
theorem cand_prop5_online_all (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    Prop5_TwoTierOrder (fun xs seed req => firstOnlineBreakOrExpandCand? sp cp sameSide xs seed req) := by
  intro P _ xs seed rT hrT
  unfold firstOnlineBreakOrExpandCand? at hrT ⊢
  obtain ⟨⟨t, hitT⟩, hoT, heqT⟩ := Option.map_eq_some_iff.mp hrT
  -- req = true 时，cp 为何都只跑 allow = false，与 requireThird 相同
  have hreq_true_eq : onlineScanHitCand? sp cp sameSide xs seed true =
      onlineScanHitCand? sp .requireThird sameSide xs seed false := by
    unfold onlineScanHitCand?
    congr 1; funext m; congr 1
    unfold scanHitCand?
    cases Center.window? (xs.take m) seed (seed + extRun (xs.take m) seed) with
    | none => rfl
    | some z =>
      simp only [bind, Option.bind]
      cases (xs.take m)[z.stop]? with
      | none => rfl
      | some next =>
        by_cases hext : z.extendsWith next
        · simp [hext]
        · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte]
          cases cp <;> simp
  rw [hreq_true_eq] at hoT
  have hdest := (online_requireThird_isSome_iff_destroyed sp sameSide xs seed false).mp (by simp [hoT])
  have hcutT := (cand_cutEnd_eq_extStop_online sp .requireThird sameSide hoT).1
  have hseed_self : firstSeedFrom xs seed = some seed := by
    obtain ⟨z, hw, _⟩ := hdest
    have hwp := window_props hw
    have hw3 : (Center.window? xs seed (seed + 3)).isSome = true := by
      unfold Center.window?
      simp only [show ¬ (seed + 3 > xs.length) by omega, ↓reduceIte]
      have hex3 : xs.extract seed (seed + 3) = [z.a, z.b, z.c] := by
        have hpref : xs.extract seed (seed + 3) = (xs.extract seed (seed + extRun xs seed)).take 3 := by
          simp only [List.extract, List.take_take]
          rw [Nat.min_eq_left (by omega)]
          simp
        rw [hpref, hwp.2.2.2.2]
        rfl
      rw [hex3]; simp [z.seed]
    unfold firstSeedFrom
    have hlen_sub : xs.length - seed = (xs.length - seed - 1) + 1 := by omega
    rw [hlen_sub, List.range_succ_eq_map, List.map_cons, List.find?_cons]
    simp [hw3]
  have hcomp_req : completesCand sp .requireThird sameSide xs seed (seed + extRun xs seed) = true := by
    unfold completesCand firstOnlineBreakOrExpandCand?
    rw [hseed_self]
    dsimp only
    rw [hoT]
    simp [hcutT]
  have hcomp_cp := completesCand_of_requireThird sp sp cp sameSide sameSide hcomp_req
  unfold completesCand firstOnlineBreakOrExpandCand? at hcomp_cp
  rw [hseed_self] at hcomp_cp
  dsimp only at hcomp_cp
  cases hoF : onlineScanHitCand? sp cp sameSide xs seed false with
  | none => simp [hoF] at hcomp_cp
  | some pF =>
    have hcutF := (cand_cutEnd_eq_extStop_online sp cp sameSide hoF).1
    refine ⟨(pF.2.cutEnd, pF.2.hasExp), ?_, ?_⟩
    · dsimp only; rw [hoF]; rfl
    · rw [← heqT]; dsimp only; omega

/-- 扫描器补充性质 6（全部候选均满足 `Prop6_FiveSegBound` 五段下界）。 -/
theorem cand_prop6_all (sp : ExpStartPolicy) (cp : ClosurePolicy) (sameSide : Bool) :
    Prop6_FiveSegBound (fun xs seed req => scanHitCand? sp cp sameSide xs seed req) := by
  intro P _ xs seed hit hhit _hbr
  obtain ⟨hw, ⟨next, hn, hne⟩, hk_ge, _, hstep⟩ := scanHitCand?_some_props hhit
  exact (scanStepCand_hit_geometry hw hn hne hk_ge hstep).2.2.1

/-- 扫描器补充性质 7a（`afterK` 且 `sameSide = true` 满足主干 `Prop7_SameSideExpansion`）。 -/
theorem cand_prop7_afterK_sameSide (cp : ClosurePolicy) :
    Prop7_SameSideExpansion (fun xs seed req => scanHitCand? .afterK cp true xs seed req) := by
  intro P _ xs seed hit hhit hbr
  obtain ⟨_, _, _, _, hstep⟩ := scanHitCand?_some_props hhit
  obtain ⟨_, _, _, _, _, _, _, _, hcs⟩ := scanStepCand_cases hstep
  rcases hcs with ⟨h3, _, _⟩ | ⟨_, _, _, _, _, _, hexp⟩
  · rw [hbr] at h3; cases h3
  · exact hexp

/-- 扫描器补充性质 7b（任意 `sp` 且 `sameSide = true` 满足各自起点下的同侧扩展不变式）。 -/
theorem cand_prop7_ownStart_sameSide (sp : ExpStartPolicy) (cp : ClosurePolicy)
    {P : Type u} [LinearOrder P] {xs : List (Seg P)} {seed : Nat} {hit : ScanHit P}
    (hhit : scanHitCand? sp cp true xs seed false = some hit) (hbr : hit.branch = .viaExpand) :
    hasExpFrom true xs hit.z hit.side (expSearchStart sp hit.z hit.k hit.cutEnd) = true := by
  obtain ⟨_, _, _, _, hstep⟩ := scanHitCand?_some_props hhit
  obtain ⟨_, _, _, _, _, _, _, _, hcs⟩ := scanStepCand_cases hstep
  rcases hcs with ⟨h3, _, _⟩ | ⟨_, _, _, _, _, _, hexp⟩
  · rw [hbr] at h3; cases h3
  · exact hexp

end ScannerLevelSupplementary

end ChanExplore.Step2477
