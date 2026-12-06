import ChanExplore.SegLandMain

namespace FM33.SegLand.Patched

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt

universe u
variable {P : Type u} [LinearOrder P]

/-!
# D.2 只改主配置替换补丁的宇宙多态等价定理（`P : Type u`）

本模块将补丁 `drafts/segland-main-only.patch.txt` 中 `Chan/Defs/Base/Segment.lean` 的
新增与修改定义原样置于命名空间 `FM33.SegLand.Patched`，在同一环境中同时对照：
1. 基准主干 `Chan.Defs.Base.{segmentBreak, nextSegment, segmentTrace, parseSegments}`；
2. 宇宙多态定稿候选 `FM33.SegLand.Main.{segLandTrace, segLandParseSegments}`。

证明全部在任意宇宙 `P : Type u`、任意 `[LinearOrder P]` 上成立：
- 对任意非主配置 `cfg ≠ .main`（涵盖其余全部三种 `SegRuleConfig`），
  替换后 `segmentBreak`、`nextSegment`、`segmentTrace`、`parseSegments` 与基准主干逐点相等；
- 对主配置 `cfg = .main`，替换后 `segmentTrace .main` 与 `segLandTrace` 无条件逐点相等，
  `parseSegments .main` 与 `segLandParseSegments` 无条件逐点相等，
  从而直接继承 `P : Type u` 上的全部一般定理（原始切片有效、极值保真、良构、延拓稳定、确定性）。
-/

def observeBreakMain (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool) :
    List (Pen P) → Option SegTermKind
  | [] => none
  | p :: ps =>
    let price := p.stop.pivot.extreme
    let e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    if kind = .noGap && advances d tip price then none
    else
      let u := if p.dir ≠ d then pushFeature d e sameSide else sameSide
      let v := if p.dir = d then pushFeature d.flip e second else second
      let turned := firstTurn || (match u.reverse with
        | m :: r :: _ => if d = .up then m.range.strictDown r.range else m.range.strictUp r.range
        | _ => false)
      let counter := secondTurn || recentFeatureTurn d.flip v
      match kind with
      | .noGap =>
        if p.dir ≠ d && (turned || (p.start.pivot.extreme = tip && advances d.flip base price))
        then some .noGap else observeBreakMain d kind tip base (i+1) u v turned counter ps
      | .secondFractal =>
        if turned && counter then some .secondFractal
        else if advances d tip price then none
        else observeBreakMain d kind tip base (i+1) u v turned counter ps

def segmentBreak (cfg : SegRuleConfig) (d : Dir) (before after : List (Pen P)) : Option SegTermKind :=
  match (stdFeatureSeq d (featureSeq d before)).getLast?, after with
  | some l, f :: s :: t :: rest =>
    if f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range, t.range])
      then none
    else
      let tip := f.start.pivot.extreme
      let base := f.stop.pivot.extreme
      let leftTip := if d = .up then l.range.hi else l.range.lo
      if !advances d leftTip tip then none
      else
        let i := before.length
        let m : FeatureElem P := ⟨f.range, ⟨i, i, Nat.le_refl _⟩⟩
        let mode := if hasFeatureGap l m then SegTermKind.secondFractal else SegTermKind.noGap
        if cfg = .main then
          observeBreakMain d mode tip base (i+1) [m] [] false false (s :: t :: rest)
        else if mode = .noGap && cfg.breakConfirm = .anyThreePens then
          if advances d tip s.stop.pivot.extreme || advances d tip t.stop.pivot.extreme
          then none else some .noGap
        else observeBreak d mode tip base (i+1) [m] [] false false (s :: t :: rest)
  | _, _ => none

def splicePen? (f p : Pen P) : Option (Pen P) :=
  if h : f.start.pivot.kind ≠ p.stop.pivot.kind ∧
      f.start.pivot.first + 3 ≤ p.stop.pivot.first then
    some ⟨f.start, ⟨p.stop.pivot, some f.start.pivot, by simpa using h⟩, rfl⟩
  else none

def markFirstAbsorb (d : Dir) (tip base L : P) (i last : Nat) : List (Pen P) → Nat
  | [] => last
  | p :: ps =>
    if p.dir ≠ d then
      if (p.start.pivot.extreme ≠ tip ∧ advances d.flip L p.stop.pivot.extreme) ∨
         (p.start.pivot.extreme = tip ∧ advances d.flip base p.stop.pivot.extreme) then last
      else if advances d L p.stop.pivot.extreme ∨ p.stop.pivot.extreme = L then
        markFirstAbsorb d tip base p.stop.pivot.extreme (i+1) i ps
      else markFirstAbsorb d tip base L (i+1) last ps
    else markFirstAbsorb d tip base L (i+1) last ps

def editConfirmOnce : Nat → List (Pen P) → List (Pen P) × Nat
  | _, [] => ([], 0)
  | 0, a :: as =>
    match as with
    | _ :: b :: rest =>
      if a.range.contains b.range then
        match splicePen? a b with
        | some g => (g :: rest, 2)
        | none => (a :: as, 0)
      else (a :: as, 0)
    | _ => (a :: as, 0)
  | j + 1, a :: as =>
    let (bs, e) := editConfirmOnce j as
    (a :: bs, e)

def atTimeMain (ps : List (Pen P)) : Option (Nat × SegTermKind × Nat × Pen P × Nat) :=
  match ps with
  | [] => none
  | a :: _ =>
    let sizes := (List.range ((ps.length - 1) / 2)).map (fun n => 3 + 2*n)
    sizes.findSome? fun n =>
      let chunk := ps.take n
      let after := ps.drop n
      match segmentBreak .main a.dir chunk after with
      | none => none
      | some r =>
        match segmentOfPens 0 (some r) chunk, after with
        | some _, f :: rest =>
          let k := rest.length
          let cut? : Option (Pen P × Nat) :=
            if r = .noGap then
              let j := markFirstAbsorb a.dir f.start.pivot.extreme f.stop.pivot.extreme
                f.stop.pivot.extreme 1 0 (rest.take k)
              if j = 0 then some (f, 0)
              else
                match (f :: rest)[j]? with
                | none => none
                | some p =>
                  match splicePen? f p with
                  | none => none
                  | some g => some (g, j)
            else some (f, 0)
          match cut? with
          | none => none
          | some (head, extra) => some (n, r, k, head, extra)
        | _, _ => none

def nextSegment (cfg : SegRuleConfig) (i : Nat) (pens : List (Pen P)) : Option (Segment P) :=
  match pens with
  | p :: _ =>
    let sizes := (List.range ((pens.length - 1) / 2)).map (fun n => 3 + 2*n)
    let confirmed :=
      if cfg = .main then
        match pens.inits.findSome? atTimeMain with
        | some (n, r, _, _, _) => segmentOfPens i (some r) (pens.take n)
        | none => none
      else
        sizes.findSome? fun n =>
          let chunk := pens.take n
          if cfg.pivot = .extremeVertex && !isExtremeVertex p.dir chunk then none
          else
            match segmentBreak cfg p.dir chunk (pens.drop n) with
            | none => none
            | reason@(some _) => segmentOfPens i reason chunk
    confirmed.orElse fun _ => sizes.reverse.findSome? (fun n => segmentOfPens i none (pens.take n))
  | [] => none

def segmentTrace (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) : List (Segment P) :=
  let remaining := pens.drop start
  if cfg = .main then
    walkMain pens (start + ·) remaining remaining.length
  else
    walk cfg start remaining remaining.length
where
  walk (rule : SegRuleConfig) (i : Nat) (rest : List (Pen P)) : Nat → List (Segment P)
    | 0 => []
    | fuel + 1 =>
      match nextSegment rule i rest with
      | none => []
      | some s =>
        let n := 3 + s.more.length
        if s.endedBy.isSome then s :: walk rule (i+n) (rest.drop n) fuel else [s]

  walkMain (orig : List (Pen P)) (pos : Nat → Nat) (rest : List (Pen P)) : Nat → List (Segment P)
    | 0 => []
    | fuel + 1 =>
      match rest.inits.findSome? atTimeMain with
      | none =>
        let sizes := (List.range ((rest.length - 1) / 2)).map (fun n => 3 + 2*n)
        match sizes.reverse.findSome? (fun n =>
          match segmentOfPens 0 none (rest.take n) with
          | some _ => some n
          | none => none) with
        | none => []
        | some n =>
          let s0 := pos 0
          let e0 := pos n
          match segmentOfPens s0 none ((orig.drop s0).take (e0 - s0)) with
          | some s => [s]
          | none => []
      | some (n, r, k, head, extra) =>
        let s0 := pos 0
        let e0 := pos n
        let tail := head :: (rest.drop (n + 1)).drop extra
        let (qs, h) := if r = .noGap then editConfirmOnce (k - extra) tail else (tail, 0)
        let pos' := fun v => pos (n + v + (if 0 < v then extra else 0) + (if k - extra < v then h else 0))
        let next := walkMain orig pos' qs fuel
        match segmentOfPens s0 (some r) ((orig.drop s0).take (e0 - s0)) with
        | some s => s :: next
        | none => next

def parseSegments (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) : AltSeq P :=
  match (segmentTrace cfg pens start).map Segment.toSeg with
  | [] => ⟨[], .nil⟩
  | s :: ss => (alternateRanges s.dir ((s :: ss).map (fun x => (x.range, x.source)))).1

/-! ## 一、三条非主配置替换前后逐点相等（任意宇宙 `P : Type u`） -/

theorem patched_segmentBreak_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (d : Dir) (before after : List (Pen P)) :
    segmentBreak cfg d before after = Chan.Defs.Base.segmentBreak cfg d before after := by
  unfold segmentBreak Chan.Defs.Base.segmentBreak
  cases (stdFeatureSeq d (featureSeq d before)).getLast? with
  | none => rfl
  | some l =>
    cases after with
    | nil => rfl
    | cons f r1 =>
      cases r1 with
      | nil => rfl
      | cons s r2 =>
        cases r2 with
        | nil => rfl
        | cons t r3 =>
          dsimp only
          by_cases h1 : (f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range, t.range])) = true
          · rw [ite_eq_left h1, ite_eq_left h1]
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : (!advances d (if d = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
            · rw [ite_eq_left h2, ite_eq_left h2]
            · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_right h]

theorem patched_nextSegment_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (i : Nat) (pens : List (Pen P)) :
    nextSegment cfg i pens = Chan.Defs.Base.nextSegment cfg i pens := by
  unfold nextSegment Chan.Defs.Base.nextSegment
  cases pens with
  | nil => rfl
  | cons p ps =>
    dsimp only
    rw [ite_eq_right h]
    congr 1
    congr 1
    funext n
    split
    · rfl
    · rw [patched_segmentBreak_eq_base_of_ne_main cfg h]; rfl

private theorem patched_walk_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main) :
    ∀ (fuel i : Nat) (rest : List (Pen P)),
      segmentTrace.walk cfg i rest fuel = Chan.Defs.Base.segmentTrace.walk cfg i rest fuel
  | 0, _, _ => rfl
  | fuel + 1, i, rest => by
    unfold segmentTrace.walk Chan.Defs.Base.segmentTrace.walk
    rw [patched_nextSegment_eq_base_of_ne_main cfg h]
    cases Chan.Defs.Base.nextSegment cfg i rest with
    | none => rfl
    | some s =>
      dsimp only
      split
      · rw [patched_walk_eq_base_of_ne_main cfg h]
      · rfl

theorem patched_segmentTrace_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat) :
    segmentTrace cfg pens start = Chan.Defs.Base.segmentTrace cfg pens start := by
  unfold segmentTrace Chan.Defs.Base.segmentTrace
  dsimp only
  rw [ite_eq_right h]
  exact patched_walk_eq_base_of_ne_main cfg h _ _ _

theorem patched_parseSegments_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat) :
    parseSegments cfg pens start = Chan.Defs.Base.parseSegments cfg pens start := by
  unfold parseSegments Chan.Defs.Base.parseSegments
  rw [patched_segmentTrace_eq_base_of_ne_main cfg h]; rfl

/-- 三条非主配置逐一展开的具名不变定理（任意宇宙 `P : Type u`）。 -/
theorem patched_three_nonmain_arms_unchanged (pens : List (Pen P)) (start : Nat) :
    (segmentTrace ⟨.thirdPenBreaksFirst, .extremeVertex⟩ pens start =
      Chan.Defs.Base.segmentTrace ⟨.thirdPenBreaksFirst, .extremeVertex⟩ pens start ∧
     parseSegments ⟨.thirdPenBreaksFirst, .extremeVertex⟩ pens start =
      Chan.Defs.Base.parseSegments ⟨.thirdPenBreaksFirst, .extremeVertex⟩ pens start) ∧
    (segmentTrace ⟨.anyThreePens, .eachTurningPoint⟩ pens start =
      Chan.Defs.Base.segmentTrace ⟨.anyThreePens, .eachTurningPoint⟩ pens start ∧
     parseSegments ⟨.anyThreePens, .eachTurningPoint⟩ pens start =
      Chan.Defs.Base.parseSegments ⟨.anyThreePens, .eachTurningPoint⟩ pens start) ∧
    (segmentTrace ⟨.anyThreePens, .extremeVertex⟩ pens start =
      Chan.Defs.Base.segmentTrace ⟨.anyThreePens, .extremeVertex⟩ pens start ∧
     parseSegments ⟨.anyThreePens, .extremeVertex⟩ pens start =
      Chan.Defs.Base.parseSegments ⟨.anyThreePens, .extremeVertex⟩ pens start) :=
  ⟨⟨patched_segmentTrace_eq_base_of_ne_main _ (by decide) pens start,
    patched_parseSegments_eq_base_of_ne_main _ (by decide) pens start⟩,
   ⟨patched_segmentTrace_eq_base_of_ne_main _ (by decide) pens start,
    patched_parseSegments_eq_base_of_ne_main _ (by decide) pens start⟩,
   ⟨patched_segmentTrace_eq_base_of_ne_main _ (by decide) pens start,
    patched_parseSegments_eq_base_of_ne_main _ (by decide) pens start⟩⟩

/-! ## 二、主配置 `.main` 与定稿候选 `SegLand` 无条件逐点相等（任意宇宙 `P : Type u`） -/

private theorem observeBreakMain_eq_observeTieBase (d : Dir) (kind : SegTermKind) (tip base : P)
    (i : Nat) (u v : List (FeatureElem P)) (ft st : Bool) (xs : List (Pen P)) :
    observeBreakMain d kind tip base i u v ft st xs =
      FM33.Step5.observeTieBase d kind tip base i u v ft st xs := by
  induction xs generalizing i u v ft st with
  | nil => rfl
  | cons p ps ih =>
    unfold observeBreakMain FM33.Step5.observeTieBase
    dsimp only
    by_cases h1 : (kind = .noGap && advances d tip p.stop.pivot.extreme) = true
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      set u' := if p.dir ≠ d then pushFeature d ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ u else u
      set v' := if p.dir = d then pushFeature d.flip ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩ v else v
      cases hu : u'.reverse with
      | nil =>
        cases kind with
        | noGap =>
          dsimp only; split_ifs <;> first | rfl | exact ih _ _ _ _ _
        | secondFractal =>
          dsimp only; split_ifs <;> first | rfl | exact ih _ _ _ _ _
      | cons m rest =>
        cases rest with
        | nil =>
          cases kind with
          | noGap =>
            dsimp only; split_ifs <;> first | rfl | exact ih _ _ _ _ _
          | secondFractal =>
            dsimp only; split_ifs <;> first | rfl | exact ih _ _ _ _ _
        | cons r tl =>
          cases kind with
          | noGap =>
            dsimp only; split_ifs <;> first | rfl | exact ih _ _ _ _ _
          | secondFractal =>
            dsimp only; split_ifs <;> first | rfl | exact ih _ _ _ _ _

theorem patched_segmentBreak_main_eq_breakTieBase (d : Dir) (before after : List (Pen P)) :
    segmentBreak .main d before after = FM33.Step5.breakTieBase d before after := by
  unfold segmentBreak FM33.Step5.breakTieBase
  cases (stdFeatureSeq d (featureSeq d before)).getLast? with
  | none => rfl
  | some l =>
    cases after with
    | nil => rfl
    | cons f r1 =>
      cases r1 with
      | nil => rfl
      | cons s r2 =>
        cases r2 with
        | nil => rfl
        | cons t r3 =>
          dsimp only
          by_cases h1 : (f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range, t.range])) = true
          · rw [ite_eq_left h1, ite_eq_left h1]
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : (!advances d (if d = .up then l.range.hi else l.range.lo) f.start.pivot.extreme) = true
            · rw [ite_eq_left h2, ite_eq_left h2]
            · rw [ite_eq_right h2, ite_eq_right h2]
              simp only [ite_true]
              exact observeBreakMain_eq_observeTieBase _ _ _ _ _ _ _ _ _ _

private theorem splicePen?_eq_splice? (f p : Pen P) :
    splicePen? f p = FM33.Absorb.splice? f p := rfl

private theorem markFirstAbsorb_eq_markTieBase (d : Dir) (tip base L : P) (i last : Nat)
    (xs : List (Pen P)) :
    markFirstAbsorb d tip base L i last xs = FM33.Step5.markTieBase d tip base L i last xs := by
  induction xs generalizing L i last with
  | nil => rfl
  | cons p ps ih =>
    unfold markFirstAbsorb FM33.Step5.markTieBase
    split
    · split
      · rfl
      · split
        · exact ih _ _ _
        · exact ih _ _ _
    · exact ih _ _ _

private theorem editConfirmOnce_eq_edit1 (j : Nat) (xs : List (Pen P)) :
    editConfirmOnce j xs = FM33.Combo.Variants.edit1 j xs := by
  induction j generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons a as =>
      cases as with
      | nil => rfl
      | cons x rest =>
        cases rest with
        | nil => rfl
        | cons b bs =>
          simp only [editConfirmOnce, FM33.Combo.Variants.edit1, FM33.Combo.Variants.sweep1,
            splicePen?_eq_splice?]
          split
          · cases FM33.Absorb.splice? a b <;> rfl
          · rfl
  | succ j ih =>
    cases xs with
    | nil => rfl
    | cons a as =>
      simp only [editConfirmOnce, FM33.Combo.Variants.edit1, ih as]

private def winKey (w : FM33.Absorb.Win P) : Nat × SegTermKind × Nat × Pen P × Nat :=
  (w.size, w.row.seg.endedBy.getD .noGap, w.row.confirmIdx.getD 0, w.cut.head, w.cut.extra)

private theorem findSome?_map_comm {α β γ : Type _} (f : α → Option β) (g : β → γ) (l : List α) :
    l.findSome? (fun x => (f x).map g) = (l.findSome? f).map g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.findSome?_cons]
    cases f a with
    | none => exact ih
    | some b => rfl

private theorem atTimeMain_eq_map_atTimeLand (ps : List (Pen P)) :
    atTimeMain ps = (FM33.SegLand.atTimeLand 0 0 ps).map winKey := by
  unfold atTimeMain FM33.SegLand.atTimeLand
  cases ps with
  | nil => rfl
  | cons a rest =>
    dsimp only
    rw [← findSome?_map_comm]
    congr 1
    funext n
    rw [patched_segmentBreak_main_eq_breakTieBase]
    cases FM33.Step5.breakTieBase a.dir ((a :: rest).take n) ((a :: rest).drop n) with
    | none => rfl
    | some r =>
      dsimp only
      cases hs : segmentOfPens 0 (some r) ((a :: rest).take n) with
      | none => rfl
      | some s =>
        have hend : s.endedBy = some r := FM33.Absorb.B.segmentOfPens_endedBy 0 (some r) _ s hs
        cases (a :: rest).drop n with
        | nil => rfl
        | cons f tl =>
          dsimp only
          by_cases hr : r = .noGap
          · rw [ite_eq_left hr, ite_eq_left hr]
            unfold FM33.SegLand.cutAtLand
            dsimp only
            rw [markFirstAbsorb_eq_markTieBase]
            by_cases hj : FM33.Step5.markTieBase a.dir f.start.pivot.extreme f.stop.pivot.extreme
                f.stop.pivot.extreme 1 0 (tl.take tl.length) = 0
            · rw [ite_eq_left hj, ite_eq_left hj]
              dsimp only [Option.map, winKey]; rw [hend]; rfl
            · rw [ite_eq_right hj, ite_eq_right hj]
              cases (f :: tl)[FM33.Step5.markTieBase a.dir f.start.pivot.extreme f.stop.pivot.extreme
                  f.stop.pivot.extreme 1 0 (tl.take tl.length)]? with
              | none => rfl
              | some p =>
                dsimp only
                rw [splicePen?_eq_splice?]
                cases FM33.Absorb.splice? f p with
                | none => rfl
                | some g => dsimp only [Option.map, winKey]; rw [hend]; rfl
          · rw [ite_eq_right hr, ite_eq_right hr]
            dsimp only [Option.map, winKey]; rw [hend]; rfl

private theorem winnerMain_eq_map_winnerLand (ps : List (Pen P)) :
    ps.inits.findSome? atTimeMain = (FM33.SegLand.winnerLand 0 0 ps).map winKey := by
  unfold FM33.SegLand.winnerLand
  have hfun : (atTimeMain : List (Pen P) → _) = fun x => (FM33.SegLand.atTimeLand 0 0 x).map winKey :=
    funext atTimeMain_eq_map_atTimeLand
  rw [hfun]
  exact findSome?_map_comm _ _ _

private theorem openRow_endVertex_eq (ps : List (Pen P)) :
    ((FM33.Absorb.sizes ps.length).reverse.findSome? fun n =>
      match segmentOfPens 0 none (ps.take n) with
      | some _ => some n
      | none => none) =
    (FM33.Absorb.openRow 0 0 ps).map (fun r => r.endVertex) := by
  unfold FM33.Absorb.openRow
  generalize (FM33.Absorb.sizes ps.length).reverse = ls
  induction ls with
  | nil => rfl
  | cons n ns ih =>
    simp only [List.findSome?_cons]
    cases segmentOfPens 0 none (ps.take n) with
    | none => simpa using ih
    | some s => simp

private theorem openRow_endedBy_none {ps : List (Pen P)} {r : FM33.Absorb.Row P}
    (h : FM33.Absorb.openRow 0 0 ps = some r) : r.seg.endedBy = none := by
  unfold FM33.Absorb.openRow at h
  obtain ⟨n, _, hn⟩ := List.exists_of_findSome?_eq_some h
  cases hs : segmentOfPens 0 none (ps.take n) with
  | none => simp [hs] at hn
  | some s =>
    rw [hs] at hn
    simp only [Option.map_some, Option.some.injEq] at hn
    subst hn
    exact FM33.Absorb.B.segmentOfPens_endedBy 0 none _ s hs

private theorem winnerLand_row_fields {ps : List (Pen P)} {w : FM33.Absorb.Win P}
    (h : FM33.SegLand.winnerLand 0 0 ps = some w) :
    w.row.endVertex = w.size ∧ w.row.seg.endedBy.isSome = true ∧ w.row.confirmIdx.isSome = true := by
  unfold FM33.SegLand.winnerLand at h
  obtain ⟨pre, _, hpre⟩ := List.exists_of_findSome?_eq_some h
  unfold FM33.SegLand.atTimeLand at hpre
  cases pre with
  | nil => simp at hpre
  | cons a rest =>
    dsimp only at hpre
    obtain ⟨n, _, hcand⟩ := List.exists_of_findSome?_eq_some hpre
    cases hb : FM33.Step5.breakTieBase a.dir ((a :: rest).take n) ((a :: rest).drop n) with
    | none => rw [hb] at hcand; simp at hcand
    | some r =>
      rw [hb] at hcand; dsimp only at hcand
      cases hs : segmentOfPens 0 (some r) ((a :: rest).take n) with
      | none => rw [hs] at hcand; simp at hcand
      | some s =>
        have hend := FM33.Absorb.B.segmentOfPens_endedBy 0 (some r) _ s hs
        rw [hs] at hcand
        cases ha : (a :: rest).drop n with
        | nil => rw [ha] at hcand; simp at hcand
        | cons f tl =>
          rw [ha] at hcand; dsimp only at hcand
          cases hc : (if r = .noGap then FM33.SegLand.cutAtLand a.dir f tl tl.length else some ⟨f, 0⟩) with
          | none => rw [hc] at hcand; simp at hcand
          | some c =>
            rw [hc] at hcand
            cases hcand
            simp [hend]

private theorem walkMain_eq_filterMap_walkLand (orig : List (Pen P)) :
    ∀ (fuel : Nat) (pos : Nat → Nat) (rest : List (Pen P)),
      segmentTrace.walkMain orig pos rest fuel =
        (FM33.SegLand.walkLand pos rest fuel).filterMap (FM33.SegLand.Main.rawSegmentOfRowLand orig)
  | 0, _, _ => rfl
  | fuel + 1, pos, rest => by
    unfold segmentTrace.walkMain
    simp only [FM33.SegLand.walkLand, FM33.SegLand.walkLandWith]
    rw [winnerMain_eq_map_winnerLand]
    cases hw : FM33.SegLand.winnerLand 0 0 rest with
    | none =>
      dsimp only
      change (match (FM33.Absorb.sizes rest.length).reverse.findSome? (fun n =>
          match segmentOfPens 0 none (rest.take n) with
          | some _ => some n
          | none => none) with
        | none => ([] : List (Segment P))
        | some n =>
          match segmentOfPens (pos 0) none ((orig.drop (pos 0)).take (pos n - pos 0)) with
          | some s => [s]
          | none => []) = _
      rw [openRow_endVertex_eq]
      cases ho : FM33.Absorb.openRow 0 0 rest with
      | none => rfl
      | some r =>
        have hend := openRow_endedBy_none ho
        simp only [Option.map_some, Option.toList_some, List.map_cons, List.map_nil,
          List.filterMap_cons, List.filterMap_nil]
        unfold FM33.SegLand.Main.rawSegmentOfRowLand FM33.Step4.rawSlice
        simp only [FM33.Absorb.B.rowAt, hend]
        cases segmentOfPens (pos 0) none ((orig.drop (pos 0)).take (pos r.endVertex - pos 0)) <;> rfl
    | some w =>
      obtain ⟨hev, hend_some, _⟩ := winnerLand_row_fields hw
      obtain ⟨rk, hrk⟩ := Option.isSome_iff_exists.mp hend_some
      simp only [Option.map_some, winKey, hrk, Option.getD_some]
      have hred_eq :
          (if rk = .noGap then editConfirmOnce (w.row.confirmIdx.getD 0 - w.cut.extra)
              (w.cut.head :: (rest.drop (w.size + 1)).drop w.cut.extra)
           else (w.cut.head :: (rest.drop (w.size + 1)).drop w.cut.extra, 0)) =
          FM33.Combo.Variants.reduceB1 w.cut (some rk) (w.row.confirmIdx.getD 0) (rest.drop (w.size + 1)) := by
        unfold FM33.Combo.Variants.reduceB1
        change (if rk = .noGap then editConfirmOnce (w.row.confirmIdx.getD 0 - w.cut.extra)
              (w.cut.apply (rest.drop (w.size + 1)))
           else (w.cut.apply (rest.drop (w.size + 1)), 0)) =
          (if some rk = some .noGap then FM33.Combo.Variants.edit1 (w.row.confirmIdx.getD 0 - w.cut.extra)
              (w.cut.apply (rest.drop (w.size + 1)))
           else (w.cut.apply (rest.drop (w.size + 1)), 0))
        by_cases hng : rk = .noGap
        · subst hng
          simp [editConfirmOnce_eq_edit1]
        · have hne : some rk ≠ some SegTermKind.noGap := fun h => hng (Option.some.inj h)
          rw [ite_eq_right hng, ite_eq_right hne]
      rw [hred_eq]
      have hpos_eq :
          (fun v => pos (w.size + v + (if 0 < v then w.cut.extra else 0) +
            (if w.row.confirmIdx.getD 0 - w.cut.extra < v then
              (FM33.Combo.Variants.reduceB1 w.cut (some rk) (w.row.confirmIdx.getD 0) (rest.drop (w.size + 1))).2
            else 0))) =
          FM33.Absorb.B.shift pos w.size w.cut.extra (w.row.confirmIdx.getD 0 - w.cut.extra)
            (FM33.Combo.Variants.reduceB1 w.cut (some rk) (w.row.confirmIdx.getD 0) (rest.drop (w.size + 1))).2 := rfl
      rw [hpos_eq, walkMain_eq_filterMap_walkLand orig fuel]
      simp only [List.filterMap_cons]
      unfold FM33.SegLand.Main.rawSegmentOfRowLand FM33.Step4.rawSlice
      simp only [FM33.Absorb.B.rowAt, hrk, hev]
      cases segmentOfPens (pos 0) (some rk) ((orig.drop (pos 0)).take (pos w.size - pos 0)) <;> rfl

/-- **主配置无条件等价定理（任意宇宙 `P : Type u`）**：
打补丁后的 `segmentTrace .main` 与定稿候选 `segLandTrace` 对任意笔列、任意起点逐点相等。 -/
theorem patched_segmentTrace_main_eq_segLandTrace (pens : List (Pen P)) (start : Nat) :
    segmentTrace .main pens start = FM33.SegLand.Main.segLandTrace pens start := by
  unfold segmentTrace FM33.SegLand.Main.segLandTrace FM33.SegLand.traceSegLand
  simp only [ite_true]
  exact walkMain_eq_filterMap_walkLand pens _ _ _

/-- **主配置 `parseSegments` 无条件等价定理（任意宇宙 `P : Type u`）**。 -/
theorem patched_parseSegments_main_eq_segLandParseSegments (pens : List (Pen P)) (start : Nat) :
    parseSegments .main pens start = FM33.SegLand.Main.segLandParseSegments pens start := by
  unfold parseSegments FM33.SegLand.Main.segLandParseSegments
  rw [patched_segmentTrace_main_eq_segLandTrace]; rfl

/-! ## 三、打补丁后 `.main` 直接继承全部 `P : Type u` 一般定理 -/

theorem patched_main_segment_fields (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) (hs : start ≤ pens.length) :
    ∀ s ∈ segmentTrace .main pens start,
      let slice := FM33.Step4.rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      s.a :: s.b :: s.c :: s.more = slice ∧
      s.firstPen + 3 + s.more.length ≤ pens.length ∧
      s.penSpan.first = s.firstPen ∧
      s.penSpan.last = s.firstPen + 2 + s.more.length ∧
      overlapsList s.a.range [s.b.range, s.c.range] ∧
      s.more.length % 2 = 0 ∧
      slice.IsChain (fun x y => x.dir ≠ y.dir ∧ x.stop.pivot = y.start.pivot) ∧
      advances s.a.dir s.a.start.pivot.extreme ((s.c :: s.more).getLast (by simp)).stop.pivot.extreme = true := by
  rw [patched_segmentTrace_main_eq_segLandTrace]
  exact FM33.SegLand.Main.segLandTrace_segment_fields pens start ch hg hs

theorem patched_main_toSeg_extrema (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) (hs : start ≤ pens.length) :
    ∀ s ∈ segmentTrace .main pens start,
      let slice := FM33.Step4.rawSlice pens s.firstPen (s.firstPen + 3 + s.more.length)
      FM33.ComboHull.hullOfPens slice = some (s.toSeg.range, s.toSeg.source) ∧
      (∀ p ∈ slice, s.toSeg.range.lo ≤ p.range.lo) ∧
      (∃ p ∈ slice, p.range.lo = s.toSeg.range.lo) ∧
      (∀ p ∈ slice, p.range.hi ≤ s.toSeg.range.hi) ∧
      (∃ p ∈ slice, p.range.hi = s.toSeg.range.hi) := by
  rw [patched_segmentTrace_main_eq_segLandTrace]
  exact FM33.SegLand.Main.segLandTrace_toSeg_extrema pens start ch hg hs

theorem patched_main_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) (hs : start ≤ pens.length) :
    let ss := segmentTrace .main pens start
    (∀ s ∈ ss.head?, s.firstPen = start) ∧
    ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir) ∧
    (∀ s ∈ ss, s.firstPen + 3 + s.more.length ≤ pens.length) ∧
    (∀ s ∈ ss.dropLast, s.endedBy.isSome = true) := by
  simp only [patched_segmentTrace_main_eq_segLandTrace]
  have hwf := FM33.SegLand.Main.segLandTrace_wellformed pens start ch hg hs
  have hfd := FM33.SegLand.Main.segLandTrace_segment_fields pens start ch hg hs
  exact ⟨hwf.1, hwf.2.1, fun s hs' => (hfd s hs').2.1, hwf.2.2⟩

theorem patched_main_confirmed_stable (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain FM33.links)
    (hg : ∀ d', FM33.geometry d' (pens ++ extra))
    (hs : start ≤ pens.length) :
    ((segmentTrace .main pens start).filter fun s => s.endedBy.isSome) <+:
      ((segmentTrace .main (pens ++ extra) start).filter fun s => s.endedBy.isSome) := by
  rw [patched_segmentTrace_main_eq_segLandTrace, patched_segmentTrace_main_eq_segLandTrace]
  exact FM33.SegLand.Main.segLandTrace_confirmed_stable pens extra start ch hg hs

theorem patched_main_deterministic (pens : List (Pen P)) (start : Nat) :
    ∀ fuel ≥ (pens.drop start).length,
      segmentTrace.walkMain pens (start + ·) (pens.drop start) fuel = segmentTrace .main pens start := by
  intro fuel hfuel
  rw [walkMain_eq_filterMap_walkLand, patched_segmentTrace_main_eq_segLandTrace]
  unfold FM33.SegLand.Main.segLandTrace
  rw [FM33.SegLand.segLand_deterministic pens start fuel hfuel]

end FM33.SegLand.Patched
