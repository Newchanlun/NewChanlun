import Chan.Proofs.SegmentBasics
import ChanTest.SegmentBasicsWitnesses

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBridge Chan.Proofs.SegmentBasics ChanTest.SegmentBasicsWitnesses

namespace RevItem1

/-- 1a. 正式在内核证否原第 16 条陈述（不带 `hpos`）：存在非主配置、共端双向几何笔列与末段，
该段已确认却无后继段。 -/
def zeroLenPensLocal : List (Pen Int) :=
  pensFromVertsInt .down [3, 3, 3, 2, 3, 2, 2, 2]

theorem orig_thm16_false :
    ∃ (cfg : SegRuleConfig), cfg ≠ .main ∧
    ∃ (pens : List (Pen Int)) (start : Nat),
      pens.IsChain penLinks ∧
      (∀ d', penGeometry d' pens) ∧
      ∃ (j : Nat) (s : Segment Int),
        (segmentTrace cfg pens start)[j]? = some s ∧
        ¬ (s.endedBy.isSome = true ↔
          ∃ s' : Segment Int,
            (segmentTrace cfg pens start)[j + 1]? = some s' ∧
            s.firstPen + 3 + s.more.length = s'.firstPen ∧
            s.a.dir ≠ s'.a.dir) := by
  refine ⟨⟨.anyThreePens, .eachTurningPoint⟩, by decide, zeroLenPensLocal, 0, ?_, ?_, 0, ?_⟩
  · show zeroLenPensLocal.IsChain (fun p q => p.stop.pivot = q.start.pivot)
    decide +kernel
  · intro d'
    unfold penGeometry penFits penNear penFar
    cases d' <;> decide +kernel
  · have hlen : (segmentTrace ⟨.anyThreePens, .eachTurningPoint⟩ zeroLenPensLocal 0).length = 1 := by
      decide +kernel
    cases htr : segmentTrace ⟨.anyThreePens, .eachTurningPoint⟩ zeroLenPensLocal 0 with
    | nil => simp [htr] at hlen
    | cons s rest =>
      have hrest : rest = [] := by
        simpa [htr] using hlen
      subst hrest
      refine ⟨s, by simp, ?_⟩
      have hend : s.endedBy.isSome = true := by
        have h : ((segmentTrace ⟨.anyThreePens, .eachTurningPoint⟩ zeroLenPensLocal 0).head?.map
            (·.endedBy.isSome)) = some true := by decide +kernel
        rw [htr] at h
        simpa using h
      intro hiff
      obtain ⟨s', hs', _⟩ := hiff.mp hend
      simp at hs'

/-- 1b. 正式证明 `parsePens` 的输出自动满足 `hpos`（每笔严格正宽）。 -/
theorem parsePens_pos_width {P : Type _} [LinearOrder P]
    (r : PenRule) (bars : List (MergedBar P)) (tie : PenTiePolicy) :
    ∀ p ∈ parsePens r bars tie, p.range.lo < p.range.hi := by
  intro p hp
  have hadv := parsePens_advances r bars tie p hp
  unfold Pen.range
  cases hd : p.dir
  · simp [hd, advances] at hadv
    dsimp only
    rw [min_eq_left (le_of_lt hadv), max_eq_right (le_of_lt hadv)]
    exact hadv
  · simp [hd, advances] at hadv
    dsimp only
    rw [min_eq_right (le_of_lt hadv), max_eq_left (le_of_lt hadv)]
    exact hadv

/-- 检查单条笔列在给定配置与起点下是否满足第 16 条（双向充要）。 -/
def check5bOne (cfg : SegRuleConfig) (ps : List (Pen Int)) (start : Nat) : Bool :=
  let ss := segmentTrace cfg ps start
  let rec go (xs : List (Segment Int)) : Bool :=
    match xs with
    | [] => true
    | [s] => !s.endedBy.isSome
    | s :: s' :: rest =>
      s.endedBy.isSome &&
      (s.firstPen + 3 + s.more.length == s'.firstPen) &&
      (s.a.dir != s'.a.dir) &&
      go (s' :: rest)
  go ss

/-- 生成值域 `0..maxV`、恰有 `numPens` 笔的交替顶点表（`strict = true` 要求严格正宽，`false` 允许零长笔）。 -/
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

def runGrid (label : String) (maxV : Nat) (strict : Bool) (minP maxP : Nat) (starts : List Nat) : IO Unit := do
  let mut chains : Nat := 0
  let mut instances : Nat := 0
  let mut failByCfg : Array Nat := #[0, 0, 0, 0]
  let cfgs := allCfgs.toArray
  for numP in [minP:maxP+1] do
    for d in [Dir.up, Dir.down] do
      let vsList := genVerts maxV strict d numP
      for vs in vsList do
        let ps := pensFromVertsInt d vs
        chains := chains + 1
        for st in starts do
          for (cfg, ci) in allCfgs.zipIdx do
            instances := instances + 1
            if !check5bOne cfg ps st then
              failByCfg := failByCfg.set! ci (failByCfg[ci]! + 1)
  IO.println s!"[{label}] chains={chains} instances={instances} fails(main,tpf-ext,any-each,any-ext)={failByCfg.toList}"

def lcgNext (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def runRandomStrict (seed0 : UInt64) (count : Nat) (maxV : Nat) (minP maxP : Nat) : IO Unit := do
  let mut seed := seed0
  let mut chains : Nat := 0
  let mut instances : Nat := 0
  let mut failByCfg : Array Nat := #[0, 0, 0, 0]
  let cfgs := allCfgs.toArray
  for _ in [0:count] do
    seed := lcgNext seed
    let d : Dir := if seed % 2 == 0 then .up else .down
    seed := lcgNext seed
    let numP := minP + (seed.toNat % (maxP - minP + 1))
    seed := lcgNext seed
    -- Pick first vertex avoiding impossible extreme for strict move
    let v0 : Int :=
      match d with
      | .up => Int.ofNat (seed.toNat % maxV)
      | .down => Int.ofNat (1 + (seed.toNat % maxV))
    let mut vs : List Int := [v0]
    let mut cur := v0
    let mut curDir := d
    for _ in [0:numP] do
      seed := lcgNext seed
      let nxt : Int :=
        match curDir with
        | .up =>
          let lo := cur.toNat + 1
          let span := maxV + 1 - lo
          Int.ofNat (lo + (seed.toNat % span))
        | .down =>
          let span := cur.toNat
          Int.ofNat (seed.toNat % span)
      vs := nxt :: vs
      cur := nxt
      curDir := curDir.flip
    let ps := pensFromVertsInt d vs.reverse
    chains := chains + 1
    let starts := [0, 1, 2, 3, 4, ps.length, ps.length + 1]
    for st in starts do
      for (cfg, ci) in allCfgs.zipIdx do
        instances := instances + 1
        if !check5bOne cfg ps st then
          failByCfg := failByCfg.set! ci (failByCfg[ci]! + 1)
  IO.println s!"[random-strict 0..{maxV} len {minP}..{maxP}] chains={chains} instances={instances} fails(main,tpf-ext,any-each,any-ext)={failByCfg.toList}"

#eval do
  -- Non-strict check on 0..3 len 6..7 (reproduce failure ONLY in anyThreePens)
  runGrid "nonstrict 0..3 len 6..7" 3 false 6 7 [0, 1]
  -- Strict exhaustive checks
  runGrid "strict 0..3 len 0..9" 3 true 0 9 [0, 1, 2, 3]
  runGrid "strict 0..4 len 0..7" 4 true 0 7 [0, 1, 2, 3]
  runGrid "strict 0..5 len 0..6" 5 true 0 6 [0, 1, 2]
  runRandomStrict 20261209 2000 7 10 24

#print axioms orig_thm16_false
#print axioms parsePens_pos_width

end RevItem1
