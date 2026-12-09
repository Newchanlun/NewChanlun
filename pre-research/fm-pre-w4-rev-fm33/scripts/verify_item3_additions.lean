import Chan.Proofs.SegmentBasics
import ChanTest.SegmentBasicsWitnesses

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBridge Chan.Proofs.SegmentBasics ChanTest.SegmentBasicsWitnesses

namespace RevItem3

/-! ## A. `fm33_segmentBreak_no_revive` 独立穷举与前提恰好性 -/

def genVerts (maxV : Nat) (strict : Bool) (startDir : Dir) (numPens : Nat) : List (List Int) :=
  let vals := (List.range (maxV + 1)).map Int.ofNat
  let rec extend (curDir : Dir) (stepsLeft : Nat) (acc : List (List Int)) : List (List Int) :=
    match stepsLeft with
    | 0 => acc.map List.reverse
    | k + 1 =>
      let nextAcc := acc.flatMap fun rev =>
        match rev with
        | [] => []
        | v :: _ =>
          let nexts := vals.filter fun w =>
            match curDir with
            | .up => if strict then v < w else v ≤ w
            | .down => if strict then w < v else w ≤ v
          nexts.map fun w => w :: rev
      extend curDir.flip k nextAcc
  extend startDir numPens (vals.map fun v => [v])

def testAdditionA : IO Unit := do
  let mut chains : Nat := 0
  let mut premHits : Nat := 0
  let mut nonVacNoGap : Nat := 0
  let mut nonVacCase2 : Nat := 0
  let mut preEmptyHits : Nat := 0
  let mut fails : Nat := 0
  -- 1. Exhaustive non-strict chains on 0..3 of lengths 5..7 pens
  for numP in [5:8] do
    for d in [Dir.up, Dir.down] do
      let vsList := genVerts 3 false d numP
      for vs in vsList do
        let ps := pensFromVertsInt d vs
        chains := chains + 1
        -- Try split positions bLen in {3, 5} and test both d and d.flip!
        for bLen in [3, 5] do
          if bLen + 2 ≤ ps.length then
            let before := ps.take bLen
            let after := ps.drop bLen
            match after with
            | f :: tail =>
              for (p, pIdx) in tail.zipIdx do
                let pre := tail.take pIdx
                let ext := tail.drop (pIdx + 1)
                for obsD in [d, d.flip] do
                  if advances obsD f.start.pivot.extreme p.stop.pivot.extreme then
                    for cfg in allCfgs do
                      if segmentBreak cfg obsD before (f :: (pre ++ [p])) == none then
                        premHits := premHits + 1
                        if pre.isEmpty then preEmptyHits := preEmptyHits + 1
                        -- Check if this is a non-vacuous entry (valid entry guards on f :: tail)
                        match (stdFeatureSeq obsD (featureSeq obsD before)).getLast?, tail with
                        | some l, s :: t :: _ =>
                          if f.dir != obsD && s.dir == obsD && t.dir != obsD &&
                             decide (overlapsList f.range [s.range, t.range]) &&
                             advances obsD (if obsD == .up then l.range.hi else l.range.lo) f.start.pivot.extreme then
                            if decide (hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩) then
                              nonVacCase2 := nonVacCase2 + 1
                            else
                              nonVacNoGap := nonVacNoGap + 1
                        | _, _ => pure ()
                        if segmentBreak cfg obsD before (f :: (pre ++ p :: ext)) != none then
                          fails := fails + 1
            | [] => pure ()
  IO.println s!"[Add-A nonstrict 0..3 len 5..7] chains={chains} premHits={premHits} (preEmpty={preEmptyHits}, nonVacNoGap={nonVacNoGap}, nonVacCase2={nonVacCase2}) fails={fails}"
  -- 2. Also test unchained / arbitrary-direction pens (no IsChain / penGeometry!)
  let pool : List (Pen Int) :=
    (pensFromVertsInt .up [0, 3, 1, 4, 2, 5, 0, 4]) ++
    (pensFromVertsInt .down [4, 1, 3, 0, 2, 0, 4, 2])
  let mut arbHits : Nat := 0
  let mut arbFails : Nat := 0
  let before0 := (pensFromVertsInt .up [0, 2, 1, 4]).take 3
  match (pensFromVertsInt .up [0, 2, 1, 4, 2])[3]? with
  | none => pure ()
  | some f0 =>
  for p1 in pool do
    for p2 in pool do
      for p3 in pool.take 6 do
        for preLen in [0, 1, 2] do
          let (pre, p, ext) :=
            match preLen with
            | 0 => ([], p1, [p2, p3])
            | 1 => ([p1], p2, [p3])
            | _ => ([p1, p2], p3, [p1])
          if advances .up f0.start.pivot.extreme p.stop.pivot.extreme then
            for cfg in allCfgs do
              if segmentBreak cfg .up before0 (f0 :: (pre ++ [p])) == none then
                arbHits := arbHits + 1
                if segmentBreak cfg .up before0 (f0 :: (pre ++ p :: ext)) != none then
                  arbFails := arbFails + 1
  IO.println s!"[Add-A unchained arbitrary] premHits={arbHits} fails={arbFails}"

/-- A 的前提必要性见证：去 `hnone` 或去 `hadv` 均使结论失效。 -/
theorem addA_premises_necessary :
    -- 去 hnone 反例：在 [f, s, t] 已确认（无缺口）后，追加越界笔 p 仍返回 some .noGap
    let psConfirmed := pensFromVertsInt .up [0, 4, 1, 5, 3, 4, 2, 6, 1]
    let b1 := psConfirmed.take 3
    let a1 := psConfirmed.drop 3
    (match a1 with
     | f :: s :: t :: p :: ext =>
       advances .up f.start.pivot.extreme p.stop.pivot.extreme &&
       allCfgs.all (fun cfg => segmentBreak cfg .up b1 (f :: ([s, t] ++ [p])) == some .noGap &&
                               segmentBreak cfg .up b1 (f :: ([s, t] ++ p :: ext)) == some .noGap)
     | _ => false) = true ∧
    -- 去 hadv 反例：p 未越过 tip，前缀 [f, s] 返回 none，但加 ext=[t] 后返回 some .noGap
    let psTied := pensFromVertsInt .up [0, 4, 0, 8, 4, 8, 0]
    let b2 := psTied.take 3
    let a2 := psTied.drop 3
    (match a2 with
     | f :: p :: ext =>
       !advances .up f.start.pivot.extreme p.stop.pivot.extreme &&
       allCfgs.all (fun cfg => segmentBreak cfg .up b2 (f :: ([] ++ [p])) == none &&
                               segmentBreak cfg .up b2 (f :: ([] ++ p :: ext)) == some .noGap)
     | _ => false) = true := by
  decide +kernel

/-! ## B. `fm33_fin_case2_pending_secondStack_unbounded` 的退化解证伪与加强版核验 -/

/-- 在 `Fin 8` 上按方向与价位自动选合法翼点构造分型。 -/
def mkAutoFin8 (d : Dir) (v : Fin 8) (i : Nat)
    (h : if d = .up then v.val < 7 else 0 < v.val) : LocalFractal (Fin 8) :=
  match d with
  | .up => mkVertexFin .up v ⟨v.val + 1, by simp at h; omega⟩ i (by simp [Fin.lt_def])
  | .down => mkVertexFin .down v ⟨v.val - 1, by omega⟩ i (by simp at h; simp [Fin.lt_def]; omega)

/-- 构造反方向（`before` 向下、`f` 向上）的 `Fin 8` 笔列：
`before = 7 → 6 → 7 → 4`，`after = 4 → 5 → (1 → 3 → 2 → 4)^r`。
该笔列满足 Claude 版 `fm33_fin_case2_pending_secondStack_unbounded` 的全部合取项，
但在 `segmentBreak cfg .up before after` 首行即因 `f.dir = .up` 被方向守卫拒收，从未进入第二种情况。 -/
def cheatFin8Fs (r : Nat) : List (LocalFractal (Fin 8)) :=
  let pref : List (LocalFractal (Fin 8)) :=
    [ mkAutoFin8 .down ⟨7, by decide⟩ 0  (by decide)
    , mkAutoFin8 .up   ⟨6, by decide⟩ 4  (by decide)
    , mkAutoFin8 .down ⟨7, by decide⟩ 8  (by decide)
    , mkAutoFin8 .up   ⟨4, by decide⟩ 12 (by decide)
    , mkAutoFin8 .down ⟨5, by decide⟩ 16 (by decide) ]
  let rec mkLoop (idx : Nat) : Nat → List (LocalFractal (Fin 8))
    | 0 => []
    | k + 1 =>
      [ mkAutoFin8 .up   ⟨1, by decide⟩ idx       (by decide)
      , mkAutoFin8 .down ⟨3, by decide⟩ (idx + 4) (by decide)
      , mkAutoFin8 .up   ⟨2, by decide⟩ (idx + 8) (by decide)
      , mkAutoFin8 .down ⟨4, by decide⟩ (idx + 12) (by decide) ] ++ mkLoop (idx + 16) k
  pref ++ mkLoop 20 r

def cheatFin8Pens (r : Nat) : List (Pen (Fin 8)) :=
  pensFromFinVerts (cheatFin8Fs r)

/-- 内核证明：反方向退化笔列 `cheatFin8Pens` 满足 Claude 版 `fm33_fin_case2_pending_secondStack_unbounded`
的全部合取项（这里演示 `N = 5`，`r = 3`），同时 `f.dir = .up`（未进入第二种情况）且 `advances .up l.range.hi tip = false`！ -/
theorem claude_additionB_degenerate_cheat_N5 :
    let ps := cheatFin8Pens 3
    let before := ps.take 3
    let after := ps.drop 3
    (before ++ after).IsChain penLinks ∧
    (∀ d', penGeometry d' (before ++ after)) ∧
    before.length = 3 ∧
    (segmentOfPens 0 none before).isSome = true ∧
    (∃ l f rest,
      (stdFeatureSeq .up (featureSeq .up before)).getLast? = some l ∧
      after = f :: rest ∧
      hasFeatureGap l ⟨f.range, ⟨before.length, before.length, Nat.le_refl _⟩⟩ ∧
      (∀ p ∈ rest, advances .up f.start.pivot.extreme p.stop.pivot.extreme = false) ∧
      -- 以下三项证明它根本不是向上段的第二种情况候选：
      f.dir = .up ∧
      advances .up l.range.hi f.start.pivot.extreme = false) ∧
    (∀ cfg : SegRuleConfig, segmentBreak cfg .up before after = none) ∧
    5 ≤ (fm33Case2SecondStack .up after).length := by
  dsimp only
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel⟩
  · show ((cheatFin8Pens 3).take 3 ++ (cheatFin8Pens 3).drop 3).IsChain (fun p q => p.stop.pivot = q.start.pivot)
    decide +kernel
  · intro d'
    unfold penGeometry penFits penNear penFar
    cases d' <;> decide +kernel
  · have hok :
        (match (stdFeatureSeq .up (featureSeq .up ((cheatFin8Pens 3).take 3))).getLast?,
              (cheatFin8Pens 3).drop 3 with
        | some l, f :: rest =>
          decide (hasFeatureGap l ⟨f.range, ⟨((cheatFin8Pens 3).take 3).length, ((cheatFin8Pens 3).take 3).length, Nat.le_refl _⟩⟩) &&
          rest.all (fun p => advances .up f.start.pivot.extreme p.stop.pivot.extreme == false) &&
          (f.dir == .up) &&
          (advances .up l.range.hi f.start.pivot.extreme == false)
        | _, _ => false) = true := by decide +kernel
    cases hlast : (stdFeatureSeq .up (featureSeq .up ((cheatFin8Pens 3).take 3))).getLast? with
    | none => simp [hlast] at hok
    | some l =>
      cases hafter : (cheatFin8Pens 3).drop 3 with
      | nil => simp [hlast, hafter] at hok
      | cons f rest =>
        rw [hlast, hafter] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hok
        exact ⟨l, f, rest, rfl, rfl, hok.1.1.1, hok.1.1.2, hok.1.2, hok.2⟩
  · intro cfg
    cases cfg with
    | mk bc pv => cases bc <;> cases pv <;> decide +kernel

/-- 真正的 `Fin 8` 第二种情况未决族（由 `latticeVerts j` 映射到 `Fin 8`）。 -/
def latticeFin8Fs (j : Nat) : List (LocalFractal (Fin 8)) :=
  let pref : List (LocalFractal (Fin 8)) :=
    [ mkAutoFin8 .up   ⟨0, by decide⟩ 0  (by decide)
    , mkAutoFin8 .down ⟨2, by decide⟩ 4  (by decide)
    , mkAutoFin8 .up   ⟨1, by decide⟩ 8  (by decide)
    , mkAutoFin8 .down ⟨7, by decide⟩ 12 (by decide)
    , mkAutoFin8 .up   ⟨3, by decide⟩ 16 (by decide) ]
  let rec mkLoop (idx : Nat) : Nat → List (LocalFractal (Fin 8))
    | 0 =>
      [ mkAutoFin8 .down ⟨7, by decide⟩ idx       (by decide)
      , mkAutoFin8 .up   ⟨1, by decide⟩ (idx + 4) (by decide) ]
    | k + 1 =>
      [ mkAutoFin8 .down ⟨7, by decide⟩ idx        (by decide)
      , mkAutoFin8 .up   ⟨1, by decide⟩ (idx + 4)  (by decide)
      , mkAutoFin8 .down ⟨5, by decide⟩ (idx + 8)  (by decide)
      , mkAutoFin8 .up   ⟨3, by decide⟩ (idx + 12) (by decide) ] ++ mkLoop (idx + 16) k
  pref ++ mkLoop 20 j

def latticeFin8Pens (j : Nat) : List (Pen (Fin 8)) :=
  pensFromFinVerts (latticeFin8Fs j)

def checkStrengthenedAddB : IO Unit := do
  -- Also check cheatFin8Pens stack lengths for r = 1..6
  let mut cheatLens : List (Nat × Nat) := []
  for r in [1:7] do
    let ps := cheatFin8Pens r
    cheatLens := cheatLens ++ [(r, (fm33Case2SecondStack .up (ps.drop 3)).length)]
  IO.println s!"[Add-B cheatFin8 stack lengths (r,len)]={cheatLens}"
  -- Check real latticeFin8Pens j for j = 0..10 against strengthened signature + bottom fractal check
  let mut okCount : Nat := 0
  let mut failCount : Nat := 0
  let mut lens : List (Nat × Nat × Bool) := []
  for j in [0:11] do
    let ps := latticeFin8Pens j
    let before := ps.take 3
    let after := ps.drop 3
    let st := fm33Case2SecondStack .up after
    let bars := st.map FeatureElem.range
    let hasBotFrac := (List.range bars.length).any fun i =>
      if h : i + 2 < bars.length then
        classifyTriple bars[i] bars[i+1] bars[i+2] == some .bottom
      else false
    let strictPos := ps.all fun p => decide (p.range.lo < p.range.hi)
    let segOk := (segmentOfPens 0 none before).isSome
    let entryOk :=
      match (stdFeatureSeq .up (featureSeq .up before)).getLast?, after with
      | some l, f :: s :: t :: rest =>
        f.dir == .down && s.dir == .up && t.dir == .down &&
        decide (overlapsList f.range [s.range, t.range]) &&
        advances .up l.range.hi f.start.pivot.extreme &&
        decide (hasFeatureGap l ⟨f.range, ⟨3, 3, Nat.le_refl _⟩⟩) &&
        (s :: t :: rest).all (fun p => !advances .up f.start.pivot.extreme p.stop.pivot.extreme)
      | _, _ => false
    let breakNone := allCfgs.all fun cfg => segmentBreak cfg .up before after == none
    -- Also check first feature stack (sameSide) after processing all of after
    let firstStackLen :=
      match after with
      | f :: rest =>
        let m : FeatureElem (Fin 8) := ⟨f.range, ⟨3, 3, Nat.le_refl _⟩⟩
        let u := rest.foldl (fun st p => if p.dir != .up then pushFeature .up ⟨p.range, ⟨0, 0, Nat.le_refl _⟩⟩ st else st) [m]
        u.length
      | [] => 0
    lens := lens ++ [(j, st.length, hasBotFrac)]
    if strictPos && segOk && entryOk && breakNone && firstStackLen == 1 && (j == 0 || hasBotFrac) then
      okCount := okCount + 1
    else
      failCount := failCount + 1
  IO.println s!"[Add-B latticeFin8 strengthened j=0..10] ok={okCount} fail={failCount} (j,stackLen,hasBotFrac)={lens}"
  -- Check Fin 5 minimality: [0,1,0,4,2] ++ replicate j [4,1,3,2] ++ [4,1]
  let mut fin5Ok : Nat := 0
  for j in [1:6] do
    let vs := [0, 1, 0, 4, 2] ++ (List.replicate j [4, 1, 3, 2]).flatten ++ [4, 1]
    let ps := pensFromVertsInt .up vs
    let before := ps.take 3
    let after := ps.drop 3
    let inFin5 := ps.all fun p => decide ((0 : Int) ≤ p.range.lo ∧ p.range.hi ≤ 4)
    let breakNone := allCfgs.all fun cfg => segmentBreak cfg .up before after == none
    let stLen := (fm33Case2SecondStack .up after).length
    if inFin5 && breakNone && stLen == 2 * j + 1 then fin5Ok := fin5Ok + 1
  IO.println s!"[Add-B Fin5 check j=1..5] ok={fin5Ok}/5"

/-! ## C、D 与 `fm33PenConfirmedEndingAt` 核验 -/

def testAdditionCD : IO Unit := do
  -- 1. Exhaustive check on strict-positive chains on 0..3 len 0..9:
  --    (i) result length <= 1
  --    (ii) zero revocation across ALL prefixes (monotonicity)
  --    (iii) segment penSpan.last + 1 == i (so take (i+1) already contains whole segment + pen i)
  let mut chains : Nat := 0
  let mut hits : Nat := 0
  let mut lenGt1 : Nat := 0
  let mut revocations : Nat := 0
  let mut badSpan : Nat := 0
  for numP in [0:10] do
    for d in [Dir.up, Dir.down] do
      let vsList := genVerts 3 true d numP
      for vs in vsList do
        let ps := pensFromVertsInt d vs
        chains := chains + 1
        for i in [0:ps.length + 1] do
          let full := fm33PenConfirmedEndingAt 0 ps i
          if full.length > 1 then lenGt1 := lenGt1 + 1
          for s in full do
            hits := hits + 1
            if s.penSpan.last + 1 != i then badSpan := badSpan + 1
          for m in [0:ps.length + 1] do
            let pref := fm33PenConfirmedEndingAt 0 (ps.take m) i
            if !pref.isEmpty && pref != full then
              revocations := revocations + 1
  IO.println s!"[Add-CD strict 0..3 len 0..9] chains={chains} confirmedHits={hits} lenGt1={lenGt1} revocations={revocations} badSpan={badSpan}"
  -- 2. Check latencyVerts j for j = 0..12
  let latencyVertsLocal (j : Nat) : List Int :=
    [0, 2, 1, 4] ++ (List.replicate j [2, 4]).flatten ++ [2, 4, 1]
  let mut latOk : Nat := 0
  let mut latRev : Nat := 0
  for j in [0:13] do
    let ps := pensFromVertsInt .up (latencyVertsLocal j)
    let k := 2 * j + 1
    let strictPos := ps.all fun p => decide (p.range.lo < p.range.hi)
    let lenOk := 3 + k < ps.length
    let prefEmpty := (fm33PenConfirmedEndingAt 0 (ps.take (3 + k + 1)) 3).isEmpty
    let fullNonEmpty := !(fm33PenConfirmedEndingAt 0 ps 3).isEmpty
    -- Check open segment [0,3) already exists at take 4
    let openAt4 := match segmentTrace .main (ps.take 4) 0 with
      | [s] => s.firstPen == 0 && s.more.isEmpty && s.endedBy.isNone
      | _ => false
    if strictPos && lenOk && prefEmpty && fullNonEmpty && openAt4 then latOk := latOk + 1
    -- Check zero revocation across all prefixes
    for m in [0:ps.length] do
      let c1 := (segmentTrace .main (ps.take m) 0).filter (·.endedBy.isSome)
      let c2 := (segmentTrace .main (ps.take (m + 1)) 0).filter (·.endedBy.isSome)
      if c2.take c1.length != c1 then latRev := latRev + 1
  IO.println s!"[Add-CD latencyVerts j=0..12] ok={latOk}/13 prefixRevocations={latRev}"
  -- 3. Check 3-price minimality: [0,1,0,2] ++ replicate j [1,2] ++ [1,2,0] (only 3 distinct values!)
  let mut p3Ok : Nat := 0
  for j in [0:11] do
    let vs := [0, 1, 0, 2] ++ (List.replicate j [1, 2]).flatten ++ [1, 2, 0]
    let ps := pensFromVertsInt .up vs
    let k := 2 * j + 1
    let in3 := ps.all fun p => decide ((0 : Int) ≤ p.range.lo ∧ p.range.hi ≤ 2)
    let strictPos := ps.all fun p => decide (p.range.lo < p.range.hi)
    let prefEmpty := (fm33PenConfirmedEndingAt 0 (ps.take (3 + k + 1)) 3).isEmpty
    let fullNonEmpty := !(fm33PenConfirmedEndingAt 0 ps 3).isEmpty
    if in3 && strictPos && 3 + k < ps.length && prefEmpty && fullNonEmpty then p3Ok := p3Ok + 1
  IO.println s!"[Add-CD 3-price family j=0..10] ok={p3Ok}/11"
  -- 4. Check 2-price impossibility (strict-positive on 0..1, len 0..10)
  let mut p2Confirmed : Nat := 0
  for numP in [0:11] do
    for d in [Dir.up, Dir.down] do
      for vs in genVerts 1 true d numP do
        let ps := pensFromVertsInt d vs
        let c := (segmentTrace .main ps 0).filter (·.endedBy.isSome)
        if !c.isEmpty then p2Confirmed := p2Confirmed + 1
  IO.println s!"[Add-CD 2-price strict confirmed count len 0..10]={p2Confirmed}"

#eval do
  testAdditionA
  checkStrengthenedAddB
  testAdditionCD

#print axioms addA_premises_necessary
#print axioms claude_additionB_degenerate_cheat_N5

end RevItem3
