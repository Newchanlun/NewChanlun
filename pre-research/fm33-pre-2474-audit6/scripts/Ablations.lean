import ChanTest.Step5CompareA
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order FM33.Table2474
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000
namespace Probe2
universe u
variable {P : Type u} [LinearOrder P]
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
        if p.dir ≠ d && ((turned || p.start.pivot.extreme = tip) && advances d.flip base price)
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


def rows (xs : List (Pen ℚ)) := (segmentTrace .main xs 0).map fun s => (s.firstPen,s.firstPen+3+s.more.length,s.endedBy)
theorem checked : rows q79_upper = [(0,11,none)] := by decide +kernel
end Probe2
namespace Probe4
universe u
variable {P : Type u} [LinearOrder P]
def observeBreakMain (d : Dir) (kind : SegTermKind) (tip base : P) (i : Nat)
    (sameSide second : List (FeatureElem P)) (firstTurn secondTurn : Bool) :
    List (Pen P) → Option SegTermKind
  | [] => none
  | p :: ps =>
    let price := p.stop.pivot.extreme
    let e : FeatureElem P := ⟨p.range, ⟨i, i, Nat.le_refl _⟩⟩
    if advances d tip price then none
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


def rows (xs : List (Pen ℚ)) := (segmentTrace .main xs 0).map fun s => (s.firstPen,s.firstPen+3+s.more.length,s.endedBy)
theorem checked : rows q81_1g = [(0,9,none)] ∧ rows q81_2g = [(0,9,none)] := by decide +kernel
end Probe4
namespace Probe10
universe u
variable {P : Type u} [LinearOrder P]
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
              if j = 0 || true then some (f, 0)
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


def rows (xs : List (Pen ℚ)) := (segmentTrace .main xs 0).map fun s => (s.firstPen,s.firstPen+3+s.more.length,s.endedBy)
theorem checked : rows q79_upper = [(0,3,some .noGap),(3,10,none)] := by decide +kernel
end Probe10
namespace Probe13
universe u
variable {P : Type u} [LinearOrder P]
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
        let (qs, h) := if r = .noGap && false then editConfirmOnce (k - extra) tail else (tail, 0)
        let pos' := fun v => pos (n + v + (if 0 < v then extra else 0) + (if k - extra < v then h else 0))
        let next := walkMain orig pos' qs fuel
        match segmentOfPens s0 (some r) ((orig.drop s0).take (e0 - s0)) with
        | some s => s :: next
        | none => next

def parseSegments (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) : AltSeq P :=
  match (segmentTrace cfg pens start).map Segment.toSeg with
  | [] => ⟨[], .nil⟩
  | s :: ss => (alternateRanges s.dir ((s :: ss).map (fun x => (x.range, x.source)))).1


def rows (xs : List (Pen ℚ)) := (segmentTrace .main xs 0).map fun s => (s.firstPen,s.firstPen+3+s.more.length,s.endedBy)
theorem checked : rows q79_lower = [(0,3,some .noGap),(3,8,some .noGap),(8,11,none)] := by decide +kernel
end Probe13
namespace Probe17
universe u
variable {P : Type u} [LinearOrder P]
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
      match ((List.range ((rest.length - 1) / 2)).findSome? fun j => rest.inits.findSome? fun ys => (atTimeMain ys).filter (fun w => w.1 = 3 + 2*j)) with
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


def rows (xs : List (Pen ℚ)) := (segmentTrace .main xs 0).map fun s => (s.firstPen,s.firstPen+3+s.more.length,s.endedBy)
theorem checked : (rows (FM33.Step5.CompareA.pV17Rw13.take 12)).head? = some (0,7,some .noGap) ∧ (rows FM33.Step5.CompareA.pV17Rw13).head? = some (0,3,some .secondFractal) := by decide +kernel
end Probe17
