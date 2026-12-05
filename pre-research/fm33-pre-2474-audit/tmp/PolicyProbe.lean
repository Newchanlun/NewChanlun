import ChanTest.Table2474Input
open FM33.Table2474
namespace AuditInit

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
variable {P : Type _} [LinearOrder P]

/-- 旧教义配置：唯一显式开关是 G-4 缺口封闭（`xianduan.md` §4 / §10 规则 6 与
`feature_seq.rs:1076-1077` 为 `true`；仅按 §7.1 第 4 条 a-b 判缺口不走 `closed_by_c` 时为 `false`）。 -/
structure OldDoctrineConfig where
  strictGapClosure : Bool := true
  deriving DecidableEq, Repr

def OldDoctrineConfig.doctrine : OldDoctrineConfig := ⟨true⟩
def OldDoctrineConfig.noGapClosure : OldDoctrineConfig := ⟨false⟩

/-- 旧教义标准特征序列元素：区间高低点与代表笔下标（对应 `feature_seq.rs::FeatElem`）。 -/
structure OldFeatElem (P : Type _) [LinearOrder P] where
  high : P
  low : P
  strokeIdx : Nat
  deriving DecidableEq

/-- 第二种情况语义三态（`xianduan.md` §5.1，#1344 第一问）。 -/
inductive SecondTerminal where
  | confirmed
  | killedByNewExtreme
  | openAtPrefixEnd
  deriving DecidableEq, Repr

/-- 峰候选谓词：b 比前一标准元素 a 在段方向上更极端（向上看 high，向下看 low）。 -/
def isPeak (d : Dir) (a b : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high) else decide (b.low < a.low)

/-- a、b 之间是否存在缺口（`071:40`，相切口径 `closed`，#246 / #1600 / `xianduan.md` §6.3）。 -/
def hasGapAB (d : Dir) (a b : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.low) else decide (b.high < a.low)

/-- 第三元素 c 是否封闭 a、b 间缺口（`xianduan.md` §4 G-4 `strict`，相切口径 `closed`）。 -/
def closedByC (d : Dir) (a c : OldFeatElem P) : Bool :=
  if d = .up then decide (c.low ≤ a.high) else decide (a.low ≤ c.high)

/-- 第 67 课严格分型谓词（仅服务第二种情况，对齐 `feature_seq.rs:278,293` 与
`Origin.SegmentFeatureSeq.IsTopFractal`/`IsBottomFractal`）。 -/
def isStrictFractal (d : Dir) (a b c : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high ∧ c.high < b.high)
  else decide (b.low < a.low ∧ b.low < c.low)

/-- 第一种情况唯一确认判据（`xianduan.md` §7.1 第 4 条，`071:30` / `071:32` 先破判据；
向上段 `b.high > a.high ∧ c.high ≤ b.high ∧ c.low < b.low`，向下段镜像）。 -/
def caseOneConfirms (d : Dir) (a b c : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high ∧ c.high ≤ b.high ∧ c.low < b.low)
  else decide (b.low < a.low ∧ b.low ≤ c.low ∧ b.high < c.high)

/-- 单步方向性包含合并（对齐 `feature_seq.rs:335-366` `apply_inclusion`；栈顶在表头，不回溯）。 -/
def applySecondInclusion (elemsRev : List (P × P)) (h l : P) (dirState : Dir) :
    List (P × P) × Dir :=
  match elemsRev with
  | [] => ([(h, l)], dirState)
  | (lh, ll) :: rest =>
    let leftInc := decide (h ≤ lh ∧ ll ≤ l)
    let rightInc := decide (lh ≤ h ∧ l ≤ ll)
    if leftInc || rightInc then
      if dirState = .up then
        ((max lh h, max ll l) :: rest, dirState)
      else
        ((min lh h, min ll l) :: rest, dirState)
    else
      let newDir :=
        if lh < h ∧ ll < l then Dir.up
        else if h < lh ∧ l < ll then Dir.down
        else dirState
      ((h, l) :: (lh, ll) :: rest, newDir)

/-- 第二特征序列尾部三元组是否形成任意分型（顶或底，`xianduan.md` §3 G-3，`067:46`）。 -/
def checkSecondTail : List (P × P) → Bool
  | (ch, cl) :: (bh, bl) :: (ah, al) :: _ =>
    decide ((ah < bh ∧ ch < bh) ∨ (bl < al ∧ bl < cl))
  | _ => false

/-- 原方向价格严格越过候选极值 P（`078:52`，#1344 第二问；使用该笔原始极值，非合并后极值）。 -/
def breachesExtreme (segDir : Dir) (candExt : P) (p : Pen P) : Bool :=
  if segDir = .up then decide (candExt < p.range.hi)
  else decide (p.range.lo < candExt)

/-- 第二特征序列逐笔左折叠（#1344 第一、二问；对齐 `second_fold.rs:176-298`）。
同向笔先做包含处理并检查任意分型，未成分型再以原始极值检查严格越界。 -/
def evalSecondSeqAux (segDir : Dir) (candExt : P) (elemsRev : List (P × P)) (dirState : Dir) :
    List (Pen P) → SecondTerminal
  | [] => .openAtPrefixEnd
  | p :: ps =>
    if p.dir ≠ segDir then
      evalSecondSeqAux segDir candExt elemsRev dirState ps
    else
      let (elemsRev', dirState') := applySecondInclusion elemsRev p.range.hi p.range.lo dirState
      if checkSecondTail elemsRev' then
        .confirmed
      else if breachesExtreme segDir candExt p then
        .killedByNewExtreme
      else
        evalSecondSeqAux segDir candExt elemsRev' dirState' ps

/-- 第二特征序列入口：自 `bStroke + 1` 起收集同向笔，初始包含方向取 `segDir.flip`（`second_fold.rs:127-130`）。 -/
def evalSecondSeq (segDir : Dir) (candExt : P) (pensAfterB : List (Pen P)) : SecondTerminal :=
  evalSecondSeqAux segDir candExt [] segDir pensAfterB

/-- 第一特征序列状态机状态（对应 `feature_seq.rs::FeatureSeqState`，无限扫描窗口与无限尾窗）。 -/
structure FirstState (P : Type _) [LinearOrder P] where
  segDir : Dir
  std : List (OldFeatElem P)
  dirState : Dir
  lastChecked : Nat
  skipUntil : Option Nat
  unresolvedBlocked : Bool
  frozenFirst : List (Nat × OldFeatElem P × OldFeatElem P × OldFeatElem P)
  deriving DecidableEq

def FirstState.init (segDir : Dir) : FirstState P :=
  ⟨segDir, [], segDir.flip, 0, none, false, []⟩

def FirstState.skipTrigger (st : FirstState P) (k : Nat) : FirstState P :=
  { st with
    skipUntil := some k
    frozenFirst := st.frozenFirst.filter fun entry => entry.1 > k }

/-- 增量追加一根反向笔到第一特征序列（`xianduan.md` §7.1 第 2、3、4 条；对齐 `feature_seq.rs:683-820`）。
- R1（`rightInc && moreExtreme`）：转折点前后两元素 (a, b) 不做包含，直接追加，不更新 `dirState`；
- 无缺口并列（`rightInc && tieExtreme && !leftInc && peak && !gapAB`）：直接追加，交先破判据裁决；
- R2（`peak && (!gapAB || !leftInc)`）：第一种情况 `c ⊂ b` 或有缺口并列记为窗成员，b 区间与代表笔不动；
- R3（其余互含）：按 `dirState` 方向性单步合并；有缺口 `c ⊂ b`（`peak` 为真）代表笔保持 b，否则改为入笔。 -/
def appendFeature (st : FirstState P) (idx : Nat) (p : Pen P) : FirstState P :=
  let high := p.range.hi
  let low := p.range.lo
  let incoming : OldFeatElem P := ⟨high, low, idx⟩
  match st.std.reverse with
  | [] => { st with std := [incoming] }
  | last :: revInit =>
    let leftInc := decide (high ≤ last.high ∧ last.low ≤ low)
    let rightInc := decide (last.high ≤ high ∧ low ≤ last.low)
    if leftInc || rightInc then
      let moreExtreme :=
        if st.segDir = .up then decide (last.high < high) else decide (low < last.low)
      let tieExtreme :=
        if st.segDir = .up then decide (high = last.high) else decide (low = last.low)
      let peak := match revInit with
        | a :: _ => isPeak st.segDir a last
        | [] => false
      let gapAB := peak && match revInit with
        | a :: _ => hasGapAB st.segDir a last
        | [] => false
      if rightInc && moreExtreme then
        { st with std := st.std ++ [incoming] }
      else if rightInc && tieExtreme && !leftInc && peak && !gapAB then
        { st with std := st.std ++ [incoming] }
      else if peak && (!gapAB || !leftInc) then
        st
      else
        let (mh, ml) :=
          if st.dirState = .up then (max last.high high, max last.low low)
          else (min last.high high, min last.low low)
        let repIdx := if peak then last.strokeIdx else idx
        let newStd := revInit.reverse ++ [⟨mh, ml, repIdx⟩]
        { st with std := newStd, lastChecked := newStd.length - 3 }
    else
      let newDir :=
        if last.high < high ∧ last.low < low then Dir.up
        else if high < last.high ∧ low < last.low then Dir.down
        else st.dirState
      { st with std := st.std ++ [incoming], dirState := newDir }

/-- 从 `startIdx` 起按序检查标准特征序列上的候选三元组（`xianduan.md` §7.1 第 1、4、8 条；
对齐 `feature_seq.rs:1045-1204` `scan_trigger`）。遇到未决第二种候选即置 `unresolvedBlocked` 封段。 -/
def scanTriggerLoop (cfg : OldDoctrineConfig) (allPens : List (Pen P))
    (st : FirstState P) (i : Nat) : Nat → Option (Nat × SegTermKind) × FirstState P
  | 0 => (none, st)
  | steps + 1 =>
    match st.std[i - 1]?, st.std[i]?, st.std[i + 1]? with
    | some a0, some b0, some c0 =>
      let bStroke := b0.strokeIdx
      let skipped := match st.skipUntil with
        | some s => decide (bStroke ≤ s)
        | none => false
      if skipped then
        scanTriggerLoop cfg allPens st (i + 1) steps
      else
        let (a, b, c) :=
          match st.frozenFirst.find? (fun entry => entry.1 == bStroke) with
          | some (_, fa, fb, fc) => (fa, fb, fc)
          | none => (a0, b0, c0)
        let peak := isPeak st.segDir a b
        let rawGap := peak && hasGapAB st.segDir a b
        let closed := closedByC st.segDir a c
        let caseTwo := rawGap && (!cfg.strictGapClosure || !closed)
        let admissible :=
          if !peak then false
          else if caseTwo then isStrictFractal st.segDir a b c
          else caseOneConfirms st.segDir a b c
        if !admissible then
          scanTriggerLoop cfg allPens st (i + 1) steps
        else
          let frozen' :=
            if st.frozenFirst.any (fun entry => entry.1 == bStroke) then st.frozenFirst
            else (bStroke, a, b, c) :: st.frozenFirst
          let st' := { st with frozenFirst := frozen' }
          if !caseTwo then
            (some (bStroke, .noGap), { st' with lastChecked := i - 1 })
          else
            let candExt := if st.segDir = .up then b.high else b.low
            match evalSecondSeq st.segDir candExt (allPens.drop (bStroke + 1)) with
            | .confirmed =>
              (some (bStroke, .secondFractal), { st' with lastChecked := i - 1 })
            | .killedByNewExtreme =>
              scanTriggerLoop cfg allPens st' (i + 1) steps
            | .openAtPrefixEnd =>
              (none, { st' with unresolvedBlocked := true })
    | _, _, _ => (none, st)

def scanTrigger (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (st : FirstState P) :
    Option (Nat × SegTermKind) × FirstState P :=
  let n := st.std.length
  if n < 3 || st.unresolvedBlocked then
    (none, st)
  else
    let startIdx := max 1 st.lastChecked
    if startIdx + 1 < n then
      scanTriggerLoop cfg allPens st startIdx (n - 1 - startIdx)
    else
      (none, st)

/-- 给定段起点 `segStart`，逐笔推进寻找下一已确认线段；构造门不满足则 `skipTrigger` 后继续
（对齐 `segment.rs:1108-1182`）。 -/
def scanOneLoop (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (segStart : Nat)
    (cursor : Nat) (st : FirstState P) : List (Pen P) → Option (Segment P × Nat)
  | [] => none
  | p :: ps =>
    if p.dir = st.segDir then
      scanOneLoop cfg allPens segStart (cursor + 1) st ps
    else
      let st1 := appendFeature st cursor p
      let (hit?, st2) := scanTrigger cfg allPens st1
      match hit? with
      | none => scanOneLoop cfg allPens segStart (cursor + 1) st2 ps
      | some (k, kind) =>
        if k > segStart then
          let chunk := (allPens.drop segStart).take (k - segStart)
          match segmentOfPens segStart (some kind) chunk with
          | some seg => some (seg, k)
          | none => scanOneLoop cfg allPens segStart (cursor + 1) (st2.skipTrigger k) ps
        else
          scanOneLoop cfg allPens segStart (cursor + 1) (st2.skipTrigger k) ps

def scanOne (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (segStart : Nat) :
    Option (Segment P × Nat) :=
  match allPens.drop segStart with
  | [] => none
  | p :: ps => scanOneLoop cfg allPens segStart segStart (FirstState.init p.dir) (p :: ps)

/-- 剩余笔构成的最长合法开放末段（与 `Chan.Defs.Base.Segment.nextSegment` 同口径）。 -/
def openTail (segStart : Nat) (rest : List (Pen P)) : Option (Segment P) :=
  let sizes := (List.range ((rest.length - 1) / 2)).map (fun n => 3 + 2 * n)
  sizes.reverse.findSome? fun n => segmentOfPens segStart none (rest.take n)

/-- 旧教义主循环：输出全部已确认线段；若 `includeOpen = true`，尾部补开放末段以与其余候选同表对照。 -/
def walk (cfg : OldDoctrineConfig) (includeOpen : Bool) (allPens : List (Pen P))
    (segStart : Nat) : Nat → List (Segment P)
  | 0 => []
  | fuel + 1 =>
    match scanOne cfg allPens segStart with
    | some (seg, nextStart) => seg :: walk cfg includeOpen allPens nextStart fuel
    | none => if includeOpen then (openTail segStart (allPens.drop segStart)).toList else []

/-- 旧教义：仅输出已确认的线段序列（输入笔序列与起点）。 -/
def confirmedSegments (cfg : OldDoctrineConfig := .doctrine) (pens : List (Pen P)) (start : Nat) :
    List (Segment P) :=
  walk cfg false pens start pens.length

/-- 旧教义：输出完整轨迹（已确认线段加尾部开放末段，与 `segmentTrace` 同接口）。 -/
def trace (cfg : OldDoctrineConfig := .doctrine) (pens : List (Pen P)) (start : Nat) :
    List (Segment P) :=
  walk cfg true pens start pens.length

end AuditInit
#eval show IO Unit from do
  for (lab,_,v,_) in allCases do
    let ps := pensOfRat (toRatList v)
    for (g,orig) in [(true,runC8 ps 0),(false,runC8b ps 0)] do
      let r := projSegs (AuditInit.trace ⟨g⟩ ps 0)
      if orig != r then IO.println s!"改变 Init {lab} {g}"
  IO.println "完毕 Init"
namespace AuditAllPens

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
variable {P : Type _} [LinearOrder P]

/-- 旧教义配置：唯一显式开关是 G-4 缺口封闭（`xianduan.md` §4 / §10 规则 6 与
`feature_seq.rs:1076-1077` 为 `true`；仅按 §7.1 第 4 条 a-b 判缺口不走 `closed_by_c` 时为 `false`）。 -/
structure OldDoctrineConfig where
  strictGapClosure : Bool := true
  deriving DecidableEq, Repr

def OldDoctrineConfig.doctrine : OldDoctrineConfig := ⟨true⟩
def OldDoctrineConfig.noGapClosure : OldDoctrineConfig := ⟨false⟩

/-- 旧教义标准特征序列元素：区间高低点与代表笔下标（对应 `feature_seq.rs::FeatElem`）。 -/
structure OldFeatElem (P : Type _) [LinearOrder P] where
  high : P
  low : P
  strokeIdx : Nat
  deriving DecidableEq

/-- 第二种情况语义三态（`xianduan.md` §5.1，#1344 第一问）。 -/
inductive SecondTerminal where
  | confirmed
  | killedByNewExtreme
  | openAtPrefixEnd
  deriving DecidableEq, Repr

/-- 峰候选谓词：b 比前一标准元素 a 在段方向上更极端（向上看 high，向下看 low）。 -/
def isPeak (d : Dir) (a b : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high) else decide (b.low < a.low)

/-- a、b 之间是否存在缺口（`071:40`，相切口径 `closed`，#246 / #1600 / `xianduan.md` §6.3）。 -/
def hasGapAB (d : Dir) (a b : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.low) else decide (b.high < a.low)

/-- 第三元素 c 是否封闭 a、b 间缺口（`xianduan.md` §4 G-4 `strict`，相切口径 `closed`）。 -/
def closedByC (d : Dir) (a c : OldFeatElem P) : Bool :=
  if d = .up then decide (c.low ≤ a.high) else decide (a.low ≤ c.high)

/-- 第 67 课严格分型谓词（仅服务第二种情况，对齐 `feature_seq.rs:278,293` 与
`Origin.SegmentFeatureSeq.IsTopFractal`/`IsBottomFractal`）。 -/
def isStrictFractal (d : Dir) (a b c : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high ∧ c.high < b.high)
  else decide (b.low < a.low ∧ b.low < c.low)

/-- 第一种情况唯一确认判据（`xianduan.md` §7.1 第 4 条，`071:30` / `071:32` 先破判据；
向上段 `b.high > a.high ∧ c.high ≤ b.high ∧ c.low < b.low`，向下段镜像）。 -/
def caseOneConfirms (d : Dir) (a b c : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high ∧ c.high ≤ b.high ∧ c.low < b.low)
  else decide (b.low < a.low ∧ b.low ≤ c.low ∧ b.high < c.high)

/-- 单步方向性包含合并（对齐 `feature_seq.rs:335-366` `apply_inclusion`；栈顶在表头，不回溯）。 -/
def applySecondInclusion (elemsRev : List (P × P)) (h l : P) (dirState : Dir) :
    List (P × P) × Dir :=
  match elemsRev with
  | [] => ([(h, l)], dirState)
  | (lh, ll) :: rest =>
    let leftInc := decide (h ≤ lh ∧ ll ≤ l)
    let rightInc := decide (lh ≤ h ∧ l ≤ ll)
    if leftInc || rightInc then
      if dirState = .up then
        ((max lh h, max ll l) :: rest, dirState)
      else
        ((min lh h, min ll l) :: rest, dirState)
    else
      let newDir :=
        if lh < h ∧ ll < l then Dir.up
        else if h < lh ∧ l < ll then Dir.down
        else dirState
      ((h, l) :: (lh, ll) :: rest, newDir)

/-- 第二特征序列尾部三元组是否形成任意分型（顶或底，`xianduan.md` §3 G-3，`067:46`）。 -/
def checkSecondTail : List (P × P) → Bool
  | (ch, cl) :: (bh, bl) :: (ah, al) :: _ =>
    decide ((ah < bh ∧ ch < bh) ∨ (bl < al ∧ bl < cl))
  | _ => false

/-- 原方向价格严格越过候选极值 P（`078:52`，#1344 第二问；使用该笔原始极值，非合并后极值）。 -/
def breachesExtreme (segDir : Dir) (candExt : P) (p : Pen P) : Bool :=
  if segDir = .up then decide (candExt < p.range.hi)
  else decide (p.range.lo < candExt)

/-- 第二特征序列逐笔左折叠（#1344 第一、二问；对齐 `second_fold.rs:176-298`）。
同向笔先做包含处理并检查任意分型，未成分型再以原始极值检查严格越界。 -/
def evalSecondSeqAux (segDir : Dir) (candExt : P) (elemsRev : List (P × P)) (dirState : Dir) :
    List (Pen P) → SecondTerminal
  | [] => .openAtPrefixEnd
  | p :: ps =>
    if p.dir ≠ segDir then
      if breachesExtreme segDir candExt p then .killedByNewExtreme else
        evalSecondSeqAux segDir candExt elemsRev dirState ps
    else
      let (elemsRev', dirState') := applySecondInclusion elemsRev p.range.hi p.range.lo dirState
      if checkSecondTail elemsRev' then
        .confirmed
      else if breachesExtreme segDir candExt p then
        .killedByNewExtreme
      else
        evalSecondSeqAux segDir candExt elemsRev' dirState' ps

/-- 第二特征序列入口：自 `bStroke + 1` 起收集同向笔，初始包含方向取 `segDir.flip`（`second_fold.rs:127-130`）。 -/
def evalSecondSeq (segDir : Dir) (candExt : P) (pensAfterB : List (Pen P)) : SecondTerminal :=
  evalSecondSeqAux segDir candExt [] segDir.flip pensAfterB

/-- 第一特征序列状态机状态（对应 `feature_seq.rs::FeatureSeqState`，无限扫描窗口与无限尾窗）。 -/
structure FirstState (P : Type _) [LinearOrder P] where
  segDir : Dir
  std : List (OldFeatElem P)
  dirState : Dir
  lastChecked : Nat
  skipUntil : Option Nat
  unresolvedBlocked : Bool
  frozenFirst : List (Nat × OldFeatElem P × OldFeatElem P × OldFeatElem P)
  deriving DecidableEq

def FirstState.init (segDir : Dir) : FirstState P :=
  ⟨segDir, [], segDir, 0, none, false, []⟩

def FirstState.skipTrigger (st : FirstState P) (k : Nat) : FirstState P :=
  { st with
    skipUntil := some k
    frozenFirst := st.frozenFirst.filter fun entry => entry.1 > k }

/-- 增量追加一根反向笔到第一特征序列（`xianduan.md` §7.1 第 2、3、4 条；对齐 `feature_seq.rs:683-820`）。
- R1（`rightInc && moreExtreme`）：转折点前后两元素 (a, b) 不做包含，直接追加，不更新 `dirState`；
- 无缺口并列（`rightInc && tieExtreme && !leftInc && peak && !gapAB`）：直接追加，交先破判据裁决；
- R2（`peak && (!gapAB || !leftInc)`）：第一种情况 `c ⊂ b` 或有缺口并列记为窗成员，b 区间与代表笔不动；
- R3（其余互含）：按 `dirState` 方向性单步合并；有缺口 `c ⊂ b`（`peak` 为真）代表笔保持 b，否则改为入笔。 -/
def appendFeature (st : FirstState P) (idx : Nat) (p : Pen P) : FirstState P :=
  let high := p.range.hi
  let low := p.range.lo
  let incoming : OldFeatElem P := ⟨high, low, idx⟩
  match st.std.reverse with
  | [] => { st with std := [incoming] }
  | last :: revInit =>
    let leftInc := decide (high ≤ last.high ∧ last.low ≤ low)
    let rightInc := decide (last.high ≤ high ∧ low ≤ last.low)
    if leftInc || rightInc then
      let moreExtreme :=
        if st.segDir = .up then decide (last.high < high) else decide (low < last.low)
      let tieExtreme :=
        if st.segDir = .up then decide (high = last.high) else decide (low = last.low)
      let peak := match revInit with
        | a :: _ => isPeak st.segDir a last
        | [] => false
      let gapAB := peak && match revInit with
        | a :: _ => hasGapAB st.segDir a last
        | [] => false
      if rightInc && moreExtreme then
        { st with std := st.std ++ [incoming] }
      else if rightInc && tieExtreme && !leftInc && peak && !gapAB then
        { st with std := st.std ++ [incoming] }
      else if peak && (!gapAB || !leftInc) then
        st
      else
        let (mh, ml) :=
          if st.dirState = .up then (max last.high high, max last.low low)
          else (min last.high high, min last.low low)
        let repIdx := if peak then last.strokeIdx else idx
        let newStd := revInit.reverse ++ [⟨mh, ml, repIdx⟩]
        { st with std := newStd, lastChecked := newStd.length - 3 }
    else
      let newDir :=
        if last.high < high ∧ last.low < low then Dir.up
        else if high < last.high ∧ low < last.low then Dir.down
        else st.dirState
      { st with std := st.std ++ [incoming], dirState := newDir }

/-- 从 `startIdx` 起按序检查标准特征序列上的候选三元组（`xianduan.md` §7.1 第 1、4、8 条；
对齐 `feature_seq.rs:1045-1204` `scan_trigger`）。遇到未决第二种候选即置 `unresolvedBlocked` 封段。 -/
def scanTriggerLoop (cfg : OldDoctrineConfig) (allPens : List (Pen P))
    (st : FirstState P) (i : Nat) : Nat → Option (Nat × SegTermKind) × FirstState P
  | 0 => (none, st)
  | steps + 1 =>
    match st.std[i - 1]?, st.std[i]?, st.std[i + 1]? with
    | some a0, some b0, some c0 =>
      let bStroke := b0.strokeIdx
      let skipped := match st.skipUntil with
        | some s => decide (bStroke ≤ s)
        | none => false
      if skipped then
        scanTriggerLoop cfg allPens st (i + 1) steps
      else
        let (a, b, c) :=
          match st.frozenFirst.find? (fun entry => entry.1 == bStroke) with
          | some (_, fa, fb, fc) => (fa, fb, fc)
          | none => (a0, b0, c0)
        let peak := isPeak st.segDir a b
        let rawGap := peak && hasGapAB st.segDir a b
        let closed := closedByC st.segDir a c
        let caseTwo := rawGap && (!cfg.strictGapClosure || !closed)
        let admissible :=
          if !peak then false
          else if caseTwo then isStrictFractal st.segDir a b c
          else caseOneConfirms st.segDir a b c
        if !admissible then
          scanTriggerLoop cfg allPens st (i + 1) steps
        else
          let frozen' :=
            if st.frozenFirst.any (fun entry => entry.1 == bStroke) then st.frozenFirst
            else (bStroke, a, b, c) :: st.frozenFirst
          let st' := { st with frozenFirst := frozen' }
          if !caseTwo then
            (some (bStroke, .noGap), { st' with lastChecked := i - 1 })
          else
            let candExt := if st.segDir = .up then b.high else b.low
            match evalSecondSeq st.segDir candExt (allPens.drop (bStroke + 1)) with
            | .confirmed =>
              (some (bStroke, .secondFractal), { st' with lastChecked := i - 1 })
            | .killedByNewExtreme =>
              scanTriggerLoop cfg allPens st' (i + 1) steps
            | .openAtPrefixEnd =>
              (none, { st' with unresolvedBlocked := true })
    | _, _, _ => (none, st)

def scanTrigger (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (st : FirstState P) :
    Option (Nat × SegTermKind) × FirstState P :=
  let n := st.std.length
  if n < 3 || st.unresolvedBlocked then
    (none, st)
  else
    let startIdx := max 1 st.lastChecked
    if startIdx + 1 < n then
      scanTriggerLoop cfg allPens st startIdx (n - 1 - startIdx)
    else
      (none, st)

/-- 给定段起点 `segStart`，逐笔推进寻找下一已确认线段；构造门不满足则 `skipTrigger` 后继续
（对齐 `segment.rs:1108-1182`）。 -/
def scanOneLoop (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (segStart : Nat)
    (cursor : Nat) (st : FirstState P) : List (Pen P) → Option (Segment P × Nat)
  | [] => none
  | p :: ps =>
    if p.dir = st.segDir then
      scanOneLoop cfg allPens segStart (cursor + 1) st ps
    else
      let st1 := appendFeature st cursor p
      let (hit?, st2) := scanTrigger cfg allPens st1
      match hit? with
      | none => scanOneLoop cfg allPens segStart (cursor + 1) st2 ps
      | some (k, kind) =>
        if k > segStart then
          let chunk := (allPens.drop segStart).take (k - segStart)
          match segmentOfPens segStart (some kind) chunk with
          | some seg => some (seg, k)
          | none => scanOneLoop cfg allPens segStart (cursor + 1) (st2.skipTrigger k) ps
        else
          scanOneLoop cfg allPens segStart (cursor + 1) (st2.skipTrigger k) ps

def scanOne (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (segStart : Nat) :
    Option (Segment P × Nat) :=
  match allPens.drop segStart with
  | [] => none
  | p :: ps => scanOneLoop cfg allPens segStart segStart (FirstState.init p.dir) (p :: ps)

/-- 剩余笔构成的最长合法开放末段（与 `Chan.Defs.Base.Segment.nextSegment` 同口径）。 -/
def openTail (segStart : Nat) (rest : List (Pen P)) : Option (Segment P) :=
  let sizes := (List.range ((rest.length - 1) / 2)).map (fun n => 3 + 2 * n)
  sizes.reverse.findSome? fun n => segmentOfPens segStart none (rest.take n)

/-- 旧教义主循环：输出全部已确认线段；若 `includeOpen = true`，尾部补开放末段以与其余候选同表对照。 -/
def walk (cfg : OldDoctrineConfig) (includeOpen : Bool) (allPens : List (Pen P))
    (segStart : Nat) : Nat → List (Segment P)
  | 0 => []
  | fuel + 1 =>
    match scanOne cfg allPens segStart with
    | some (seg, nextStart) => seg :: walk cfg includeOpen allPens nextStart fuel
    | none => if includeOpen then (openTail segStart (allPens.drop segStart)).toList else []

/-- 旧教义：仅输出已确认的线段序列（输入笔序列与起点）。 -/
def confirmedSegments (cfg : OldDoctrineConfig := .doctrine) (pens : List (Pen P)) (start : Nat) :
    List (Segment P) :=
  walk cfg false pens start pens.length

/-- 旧教义：输出完整轨迹（已确认线段加尾部开放末段，与 `segmentTrace` 同接口）。 -/
def trace (cfg : OldDoctrineConfig := .doctrine) (pens : List (Pen P)) (start : Nat) :
    List (Segment P) :=
  walk cfg true pens start pens.length

end AuditAllPens
#eval show IO Unit from do
  for (lab,_,v,_) in allCases do
    let ps := pensOfRat (toRatList v)
    for (g,orig) in [(true,runC8 ps 0),(false,runC8b ps 0)] do
      let r := projSegs (AuditAllPens.trace ⟨g⟩ ps 0)
      if orig != r then IO.println s!"改变 AllPens {lab} {g}"
  IO.println "完毕 AllPens"
namespace AuditOriented

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
variable {P : Type _} [LinearOrder P]

/-- 旧教义配置：唯一显式开关是 G-4 缺口封闭（`xianduan.md` §4 / §10 规则 6 与
`feature_seq.rs:1076-1077` 为 `true`；仅按 §7.1 第 4 条 a-b 判缺口不走 `closed_by_c` 时为 `false`）。 -/
structure OldDoctrineConfig where
  strictGapClosure : Bool := true
  deriving DecidableEq, Repr

def OldDoctrineConfig.doctrine : OldDoctrineConfig := ⟨true⟩
def OldDoctrineConfig.noGapClosure : OldDoctrineConfig := ⟨false⟩

/-- 旧教义标准特征序列元素：区间高低点与代表笔下标（对应 `feature_seq.rs::FeatElem`）。 -/
structure OldFeatElem (P : Type _) [LinearOrder P] where
  high : P
  low : P
  strokeIdx : Nat
  deriving DecidableEq

/-- 第二种情况语义三态（`xianduan.md` §5.1，#1344 第一问）。 -/
inductive SecondTerminal where
  | confirmed
  | killedByNewExtreme
  | openAtPrefixEnd
  deriving DecidableEq, Repr

/-- 峰候选谓词：b 比前一标准元素 a 在段方向上更极端（向上看 high，向下看 low）。 -/
def isPeak (d : Dir) (a b : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high) else decide (b.low < a.low)

/-- a、b 之间是否存在缺口（`071:40`，相切口径 `closed`，#246 / #1600 / `xianduan.md` §6.3）。 -/
def hasGapAB (d : Dir) (a b : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.low) else decide (b.high < a.low)

/-- 第三元素 c 是否封闭 a、b 间缺口（`xianduan.md` §4 G-4 `strict`，相切口径 `closed`）。 -/
def closedByC (d : Dir) (a c : OldFeatElem P) : Bool :=
  if d = .up then decide (c.low ≤ a.high) else decide (a.low ≤ c.high)

/-- 第 67 课严格分型谓词（仅服务第二种情况，对齐 `feature_seq.rs:278,293` 与
`Origin.SegmentFeatureSeq.IsTopFractal`/`IsBottomFractal`）。 -/
def isStrictFractal (d : Dir) (a b c : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high ∧ c.high < b.high)
  else decide (b.low < a.low ∧ b.low < c.low)

/-- 第一种情况唯一确认判据（`xianduan.md` §7.1 第 4 条，`071:30` / `071:32` 先破判据；
向上段 `b.high > a.high ∧ c.high ≤ b.high ∧ c.low < b.low`，向下段镜像）。 -/
def caseOneConfirms (d : Dir) (a b c : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high ∧ c.high ≤ b.high ∧ c.low < b.low)
  else decide (b.low < a.low ∧ b.low ≤ c.low ∧ b.high < c.high)

/-- 单步方向性包含合并（对齐 `feature_seq.rs:335-366` `apply_inclusion`；栈顶在表头，不回溯）。 -/
def applySecondInclusion (elemsRev : List (P × P)) (h l : P) (dirState : Dir) :
    List (P × P) × Dir :=
  match elemsRev with
  | [] => ([(h, l)], dirState)
  | (lh, ll) :: rest =>
    let leftInc := decide (h ≤ lh ∧ ll ≤ l)
    let rightInc := decide (lh ≤ h ∧ l ≤ ll)
    if leftInc || rightInc then
      if dirState = .up then
        ((max lh h, max ll l) :: rest, dirState)
      else
        ((min lh h, min ll l) :: rest, dirState)
    else
      let newDir :=
        if lh < h ∧ ll < l then Dir.up
        else if h < lh ∧ l < ll then Dir.down
        else dirState
      ((h, l) :: (lh, ll) :: rest, newDir)

/-- 第二特征序列尾部三元组是否形成任意分型（顶或底，`xianduan.md` §3 G-3，`067:46`）。 -/
def checkSecondTail : List (P × P) → Bool
  | (ch, cl) :: (bh, bl) :: (ah, al) :: _ =>
    decide ((ah < bh ∧ ch < bh) ∨ (bl < al ∧ bl < cl))
  | _ => false

/-- 原方向价格严格越过候选极值 P（`078:52`，#1344 第二问；使用该笔原始极值，非合并后极值）。 -/
def breachesExtreme (segDir : Dir) (candExt : P) (p : Pen P) : Bool :=
  if segDir = .up then decide (candExt < p.range.hi)
  else decide (p.range.lo < candExt)

/-- 第二特征序列逐笔左折叠（#1344 第一、二问；对齐 `second_fold.rs:176-298`）。
同向笔先做包含处理并检查任意分型，未成分型再以原始极值检查严格越界。 -/
def evalSecondSeqAux (segDir : Dir) (candExt : P) (elemsRev : List (P × P)) (dirState : Dir) :
    List (Pen P) → SecondTerminal
  | [] => .openAtPrefixEnd
  | p :: ps =>
    if p.dir ≠ segDir then
      evalSecondSeqAux segDir candExt elemsRev dirState ps
    else
      let (elemsRev', dirState') := applySecondInclusion elemsRev p.range.hi p.range.lo dirState
      if (match elemsRev' with | (ch,cl)::(bh,bl)::(ah,al)::_ => if segDir = .up then decide (bl < al ∧ bl < cl) else decide (ah < bh ∧ ch < bh) | _ => false : Bool) then
        .confirmed
      else if breachesExtreme segDir candExt p then
        .killedByNewExtreme
      else
        evalSecondSeqAux segDir candExt elemsRev' dirState' ps

/-- 第二特征序列入口：自 `bStroke + 1` 起收集同向笔，初始包含方向取 `segDir.flip`（`second_fold.rs:127-130`）。 -/
def evalSecondSeq (segDir : Dir) (candExt : P) (pensAfterB : List (Pen P)) : SecondTerminal :=
  evalSecondSeqAux segDir candExt [] segDir.flip pensAfterB

/-- 第一特征序列状态机状态（对应 `feature_seq.rs::FeatureSeqState`，无限扫描窗口与无限尾窗）。 -/
structure FirstState (P : Type _) [LinearOrder P] where
  segDir : Dir
  std : List (OldFeatElem P)
  dirState : Dir
  lastChecked : Nat
  skipUntil : Option Nat
  unresolvedBlocked : Bool
  frozenFirst : List (Nat × OldFeatElem P × OldFeatElem P × OldFeatElem P)
  deriving DecidableEq

def FirstState.init (segDir : Dir) : FirstState P :=
  ⟨segDir, [], segDir, 0, none, false, []⟩

def FirstState.skipTrigger (st : FirstState P) (k : Nat) : FirstState P :=
  { st with
    skipUntil := some k
    frozenFirst := st.frozenFirst.filter fun entry => entry.1 > k }

/-- 增量追加一根反向笔到第一特征序列（`xianduan.md` §7.1 第 2、3、4 条；对齐 `feature_seq.rs:683-820`）。
- R1（`rightInc && moreExtreme`）：转折点前后两元素 (a, b) 不做包含，直接追加，不更新 `dirState`；
- 无缺口并列（`rightInc && tieExtreme && !leftInc && peak && !gapAB`）：直接追加，交先破判据裁决；
- R2（`peak && (!gapAB || !leftInc)`）：第一种情况 `c ⊂ b` 或有缺口并列记为窗成员，b 区间与代表笔不动；
- R3（其余互含）：按 `dirState` 方向性单步合并；有缺口 `c ⊂ b`（`peak` 为真）代表笔保持 b，否则改为入笔。 -/
def appendFeature (st : FirstState P) (idx : Nat) (p : Pen P) : FirstState P :=
  let high := p.range.hi
  let low := p.range.lo
  let incoming : OldFeatElem P := ⟨high, low, idx⟩
  match st.std.reverse with
  | [] => { st with std := [incoming] }
  | last :: revInit =>
    let leftInc := decide (high ≤ last.high ∧ last.low ≤ low)
    let rightInc := decide (last.high ≤ high ∧ low ≤ last.low)
    if leftInc || rightInc then
      let moreExtreme :=
        if st.segDir = .up then decide (last.high < high) else decide (low < last.low)
      let tieExtreme :=
        if st.segDir = .up then decide (high = last.high) else decide (low = last.low)
      let peak := match revInit with
        | a :: _ => isPeak st.segDir a last
        | [] => false
      let gapAB := peak && match revInit with
        | a :: _ => hasGapAB st.segDir a last
        | [] => false
      if rightInc && moreExtreme then
        { st with std := st.std ++ [incoming] }
      else if rightInc && tieExtreme && !leftInc && peak && !gapAB then
        { st with std := st.std ++ [incoming] }
      else if peak && (!gapAB || !leftInc) then
        st
      else
        let (mh, ml) :=
          if st.dirState = .up then (max last.high high, max last.low low)
          else (min last.high high, min last.low low)
        let repIdx := if peak then last.strokeIdx else idx
        let newStd := revInit.reverse ++ [⟨mh, ml, repIdx⟩]
        { st with std := newStd, lastChecked := newStd.length - 3 }
    else
      let newDir :=
        if last.high < high ∧ last.low < low then Dir.up
        else if high < last.high ∧ low < last.low then Dir.down
        else st.dirState
      { st with std := st.std ++ [incoming], dirState := newDir }

/-- 从 `startIdx` 起按序检查标准特征序列上的候选三元组（`xianduan.md` §7.1 第 1、4、8 条；
对齐 `feature_seq.rs:1045-1204` `scan_trigger`）。遇到未决第二种候选即置 `unresolvedBlocked` 封段。 -/
def scanTriggerLoop (cfg : OldDoctrineConfig) (allPens : List (Pen P))
    (st : FirstState P) (i : Nat) : Nat → Option (Nat × SegTermKind) × FirstState P
  | 0 => (none, st)
  | steps + 1 =>
    match st.std[i - 1]?, st.std[i]?, st.std[i + 1]? with
    | some a0, some b0, some c0 =>
      let bStroke := b0.strokeIdx
      let skipped := match st.skipUntil with
        | some s => decide (bStroke ≤ s)
        | none => false
      if skipped then
        scanTriggerLoop cfg allPens st (i + 1) steps
      else
        let (a, b, c) :=
          match st.frozenFirst.find? (fun entry => entry.1 == bStroke) with
          | some (_, fa, fb, fc) => (fa, fb, fc)
          | none => (a0, b0, c0)
        let peak := isPeak st.segDir a b
        let rawGap := peak && hasGapAB st.segDir a b
        let closed := closedByC st.segDir a c
        let caseTwo := rawGap && (!cfg.strictGapClosure || !closed)
        let admissible :=
          if !peak then false
          else if caseTwo then isStrictFractal st.segDir a b c
          else caseOneConfirms st.segDir a b c
        if !admissible then
          scanTriggerLoop cfg allPens st (i + 1) steps
        else
          let frozen' :=
            if st.frozenFirst.any (fun entry => entry.1 == bStroke) then st.frozenFirst
            else (bStroke, a, b, c) :: st.frozenFirst
          let st' := { st with frozenFirst := frozen' }
          if !caseTwo then
            (some (bStroke, .noGap), { st' with lastChecked := i - 1 })
          else
            let candExt := if st.segDir = .up then b.high else b.low
            match evalSecondSeq st.segDir candExt (allPens.drop (bStroke + 1)) with
            | .confirmed =>
              (some (bStroke, .secondFractal), { st' with lastChecked := i - 1 })
            | .killedByNewExtreme =>
              scanTriggerLoop cfg allPens st' (i + 1) steps
            | .openAtPrefixEnd =>
              (none, { st' with unresolvedBlocked := true })
    | _, _, _ => (none, st)

def scanTrigger (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (st : FirstState P) :
    Option (Nat × SegTermKind) × FirstState P :=
  let n := st.std.length
  if n < 3 || st.unresolvedBlocked then
    (none, st)
  else
    let startIdx := max 1 st.lastChecked
    if startIdx + 1 < n then
      scanTriggerLoop cfg allPens st startIdx (n - 1 - startIdx)
    else
      (none, st)

/-- 给定段起点 `segStart`，逐笔推进寻找下一已确认线段；构造门不满足则 `skipTrigger` 后继续
（对齐 `segment.rs:1108-1182`）。 -/
def scanOneLoop (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (segStart : Nat)
    (cursor : Nat) (st : FirstState P) : List (Pen P) → Option (Segment P × Nat)
  | [] => none
  | p :: ps =>
    if p.dir = st.segDir then
      scanOneLoop cfg allPens segStart (cursor + 1) st ps
    else
      let st1 := appendFeature st cursor p
      let (hit?, st2) := scanTrigger cfg allPens st1
      match hit? with
      | none => scanOneLoop cfg allPens segStart (cursor + 1) st2 ps
      | some (k, kind) =>
        if k > segStart then
          let chunk := (allPens.drop segStart).take (k - segStart)
          match segmentOfPens segStart (some kind) chunk with
          | some seg => some (seg, k)
          | none => scanOneLoop cfg allPens segStart (cursor + 1) (st2.skipTrigger k) ps
        else
          scanOneLoop cfg allPens segStart (cursor + 1) (st2.skipTrigger k) ps

def scanOne (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (segStart : Nat) :
    Option (Segment P × Nat) :=
  match allPens.drop segStart with
  | [] => none
  | p :: ps => scanOneLoop cfg allPens segStart segStart (FirstState.init p.dir) (p :: ps)

/-- 剩余笔构成的最长合法开放末段（与 `Chan.Defs.Base.Segment.nextSegment` 同口径）。 -/
def openTail (segStart : Nat) (rest : List (Pen P)) : Option (Segment P) :=
  let sizes := (List.range ((rest.length - 1) / 2)).map (fun n => 3 + 2 * n)
  sizes.reverse.findSome? fun n => segmentOfPens segStart none (rest.take n)

/-- 旧教义主循环：输出全部已确认线段；若 `includeOpen = true`，尾部补开放末段以与其余候选同表对照。 -/
def walk (cfg : OldDoctrineConfig) (includeOpen : Bool) (allPens : List (Pen P))
    (segStart : Nat) : Nat → List (Segment P)
  | 0 => []
  | fuel + 1 =>
    match scanOne cfg allPens segStart with
    | some (seg, nextStart) => seg :: walk cfg includeOpen allPens nextStart fuel
    | none => if includeOpen then (openTail segStart (allPens.drop segStart)).toList else []

/-- 旧教义：仅输出已确认的线段序列（输入笔序列与起点）。 -/
def confirmedSegments (cfg : OldDoctrineConfig := .doctrine) (pens : List (Pen P)) (start : Nat) :
    List (Segment P) :=
  walk cfg false pens start pens.length

/-- 旧教义：输出完整轨迹（已确认线段加尾部开放末段，与 `segmentTrace` 同接口）。 -/
def trace (cfg : OldDoctrineConfig := .doctrine) (pens : List (Pen P)) (start : Nat) :
    List (Segment P) :=
  walk cfg true pens start pens.length

end AuditOriented
#eval show IO Unit from do
  for (lab,_,v,_) in allCases do
    let ps := pensOfRat (toRatList v)
    for (g,orig) in [(true,runC8 ps 0),(false,runC8b ps 0)] do
      let r := projSegs (AuditOriented.trace ⟨g⟩ ps 0)
      if orig != r then IO.println s!"改变 Oriented {lab} {g}"
  IO.println "完毕 Oriented"
namespace AuditGate

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
variable {P : Type _} [LinearOrder P]

/-- 旧教义配置：唯一显式开关是 G-4 缺口封闭（`xianduan.md` §4 / §10 规则 6 与
`feature_seq.rs:1076-1077` 为 `true`；仅按 §7.1 第 4 条 a-b 判缺口不走 `closed_by_c` 时为 `false`）。 -/
structure OldDoctrineConfig where
  strictGapClosure : Bool := true
  deriving DecidableEq, Repr

def OldDoctrineConfig.doctrine : OldDoctrineConfig := ⟨true⟩
def OldDoctrineConfig.noGapClosure : OldDoctrineConfig := ⟨false⟩

/-- 旧教义标准特征序列元素：区间高低点与代表笔下标（对应 `feature_seq.rs::FeatElem`）。 -/
structure OldFeatElem (P : Type _) [LinearOrder P] where
  high : P
  low : P
  strokeIdx : Nat
  deriving DecidableEq

/-- 第二种情况语义三态（`xianduan.md` §5.1，#1344 第一问）。 -/
inductive SecondTerminal where
  | confirmed
  | killedByNewExtreme
  | openAtPrefixEnd
  deriving DecidableEq, Repr

/-- 峰候选谓词：b 比前一标准元素 a 在段方向上更极端（向上看 high，向下看 low）。 -/
def isPeak (d : Dir) (a b : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high) else decide (b.low < a.low)

/-- a、b 之间是否存在缺口（`071:40`，相切口径 `closed`，#246 / #1600 / `xianduan.md` §6.3）。 -/
def hasGapAB (d : Dir) (a b : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.low) else decide (b.high < a.low)

/-- 第三元素 c 是否封闭 a、b 间缺口（`xianduan.md` §4 G-4 `strict`，相切口径 `closed`）。 -/
def closedByC (d : Dir) (a c : OldFeatElem P) : Bool :=
  if d = .up then decide (c.low ≤ a.high) else decide (a.low ≤ c.high)

/-- 第 67 课严格分型谓词（仅服务第二种情况，对齐 `feature_seq.rs:278,293` 与
`Origin.SegmentFeatureSeq.IsTopFractal`/`IsBottomFractal`）。 -/
def isStrictFractal (d : Dir) (a b c : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high ∧ c.high < b.high)
  else decide (b.low < a.low ∧ b.low < c.low)

/-- 第一种情况唯一确认判据（`xianduan.md` §7.1 第 4 条，`071:30` / `071:32` 先破判据；
向上段 `b.high > a.high ∧ c.high ≤ b.high ∧ c.low < b.low`，向下段镜像）。 -/
def caseOneConfirms (d : Dir) (a b c : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high ∧ c.high ≤ b.high ∧ c.low < b.low)
  else decide (b.low < a.low ∧ b.low ≤ c.low ∧ b.high < c.high)

/-- 单步方向性包含合并（对齐 `feature_seq.rs:335-366` `apply_inclusion`；栈顶在表头，不回溯）。 -/
def applySecondInclusion (elemsRev : List (P × P)) (h l : P) (dirState : Dir) :
    List (P × P) × Dir :=
  match elemsRev with
  | [] => ([(h, l)], dirState)
  | (lh, ll) :: rest =>
    let leftInc := decide (h ≤ lh ∧ ll ≤ l)
    let rightInc := decide (lh ≤ h ∧ l ≤ ll)
    if leftInc || rightInc then
      if dirState = .up then
        ((max lh h, max ll l) :: rest, dirState)
      else
        ((min lh h, min ll l) :: rest, dirState)
    else
      let newDir :=
        if lh < h ∧ ll < l then Dir.up
        else if h < lh ∧ l < ll then Dir.down
        else dirState
      ((h, l) :: (lh, ll) :: rest, newDir)

/-- 第二特征序列尾部三元组是否形成任意分型（顶或底，`xianduan.md` §3 G-3，`067:46`）。 -/
def checkSecondTail : List (P × P) → Bool
  | (ch, cl) :: (bh, bl) :: (ah, al) :: _ =>
    decide ((ah < bh ∧ ch < bh) ∨ (bl < al ∧ bl < cl))
  | _ => false

/-- 原方向价格严格越过候选极值 P（`078:52`，#1344 第二问；使用该笔原始极值，非合并后极值）。 -/
def breachesExtreme (segDir : Dir) (candExt : P) (p : Pen P) : Bool :=
  if segDir = .up then decide (candExt < p.range.hi)
  else decide (p.range.lo < candExt)

/-- 第二特征序列逐笔左折叠（#1344 第一、二问；对齐 `second_fold.rs:176-298`）。
同向笔先做包含处理并检查任意分型，未成分型再以原始极值检查严格越界。 -/
def evalSecondSeqAux (segDir : Dir) (candExt : P) (elemsRev : List (P × P)) (dirState : Dir) :
    List (Pen P) → SecondTerminal
  | [] => .openAtPrefixEnd
  | p :: ps =>
    if p.dir ≠ segDir then
      evalSecondSeqAux segDir candExt elemsRev dirState ps
    else
      let (elemsRev', dirState') := applySecondInclusion elemsRev p.range.hi p.range.lo dirState
      if checkSecondTail elemsRev' then
        .confirmed
      else if breachesExtreme segDir candExt p then
        .killedByNewExtreme
      else
        evalSecondSeqAux segDir candExt elemsRev' dirState' ps

/-- 第二特征序列入口：自 `bStroke + 1` 起收集同向笔，初始包含方向取 `segDir.flip`（`second_fold.rs:127-130`）。 -/
def evalSecondSeq (segDir : Dir) (candExt : P) (pensAfterB : List (Pen P)) : SecondTerminal :=
  evalSecondSeqAux segDir candExt [] segDir.flip pensAfterB

/-- 第一特征序列状态机状态（对应 `feature_seq.rs::FeatureSeqState`，无限扫描窗口与无限尾窗）。 -/
structure FirstState (P : Type _) [LinearOrder P] where
  segDir : Dir
  std : List (OldFeatElem P)
  dirState : Dir
  lastChecked : Nat
  skipUntil : Option Nat
  unresolvedBlocked : Bool
  frozenFirst : List (Nat × OldFeatElem P × OldFeatElem P × OldFeatElem P)
  deriving DecidableEq

def FirstState.init (segDir : Dir) : FirstState P :=
  ⟨segDir, [], segDir, 0, none, false, []⟩

def FirstState.skipTrigger (st : FirstState P) (k : Nat) : FirstState P :=
  { st with
    skipUntil := some k
    frozenFirst := st.frozenFirst.filter fun entry => entry.1 > k }

/-- 增量追加一根反向笔到第一特征序列（`xianduan.md` §7.1 第 2、3、4 条；对齐 `feature_seq.rs:683-820`）。
- R1（`rightInc && moreExtreme`）：转折点前后两元素 (a, b) 不做包含，直接追加，不更新 `dirState`；
- 无缺口并列（`rightInc && tieExtreme && !leftInc && peak && !gapAB`）：直接追加，交先破判据裁决；
- R2（`peak && (!gapAB || !leftInc)`）：第一种情况 `c ⊂ b` 或有缺口并列记为窗成员，b 区间与代表笔不动；
- R3（其余互含）：按 `dirState` 方向性单步合并；有缺口 `c ⊂ b`（`peak` 为真）代表笔保持 b，否则改为入笔。 -/
def appendFeature (st : FirstState P) (idx : Nat) (p : Pen P) : FirstState P :=
  let high := p.range.hi
  let low := p.range.lo
  let incoming : OldFeatElem P := ⟨high, low, idx⟩
  match st.std.reverse with
  | [] => { st with std := [incoming] }
  | last :: revInit =>
    let leftInc := decide (high ≤ last.high ∧ last.low ≤ low)
    let rightInc := decide (last.high ≤ high ∧ low ≤ last.low)
    if leftInc || rightInc then
      let moreExtreme :=
        if st.segDir = .up then decide (last.high < high) else decide (low < last.low)
      let tieExtreme :=
        if st.segDir = .up then decide (high = last.high) else decide (low = last.low)
      let peak := match revInit with
        | a :: _ => isPeak st.segDir a last
        | [] => false
      let gapAB := peak && match revInit with
        | a :: _ => hasGapAB st.segDir a last
        | [] => false
      if rightInc && moreExtreme then
        { st with std := st.std ++ [incoming] }
      else if rightInc && tieExtreme && !leftInc && peak && !gapAB then
        { st with std := st.std ++ [incoming] }
      else if peak && (!gapAB || !leftInc) then
        st
      else
        let (mh, ml) :=
          if st.dirState = .up then (max last.high high, max last.low low)
          else (min last.high high, min last.low low)
        let repIdx := if peak then last.strokeIdx else idx
        let newStd := revInit.reverse ++ [⟨mh, ml, repIdx⟩]
        { st with std := newStd, lastChecked := newStd.length - 3 }
    else
      let newDir :=
        if last.high < high ∧ last.low < low then Dir.up
        else if high < last.high ∧ low < last.low then Dir.down
        else st.dirState
      { st with std := st.std ++ [incoming], dirState := newDir }

/-- 从 `startIdx` 起按序检查标准特征序列上的候选三元组（`xianduan.md` §7.1 第 1、4、8 条；
对齐 `feature_seq.rs:1045-1204` `scan_trigger`）。遇到未决第二种候选即置 `unresolvedBlocked` 封段。 -/
def scanTriggerLoop (cfg : OldDoctrineConfig) (allPens : List (Pen P))
    (st : FirstState P) (i : Nat) : Nat → Option (Nat × SegTermKind) × FirstState P
  | 0 => (none, st)
  | steps + 1 =>
    match st.std[i - 1]?, st.std[i]?, st.std[i + 1]? with
    | some a0, some b0, some c0 =>
      let bStroke := b0.strokeIdx
      let skipped := match st.skipUntil with
        | some s => decide (bStroke ≤ s)
        | none => false
      if skipped then
        scanTriggerLoop cfg allPens st (i + 1) steps
      else
        let (a, b, c) :=
          match st.frozenFirst.find? (fun entry => entry.1 == bStroke) with
          | some (_, fa, fb, fc) => (fa, fb, fc)
          | none => (a0, b0, c0)
        let peak := isPeak st.segDir a b
        let rawGap := peak && hasGapAB st.segDir a b
        let closed := closedByC st.segDir a c
        let caseTwo := rawGap && (!cfg.strictGapClosure || !closed)
        let admissible :=
          if !peak then false
          else if caseTwo then isStrictFractal st.segDir a b c
          else caseOneConfirms st.segDir a b c
        if !admissible then
          scanTriggerLoop cfg allPens st (i + 1) steps
        else
          let frozen' :=
            if st.frozenFirst.any (fun entry => entry.1 == bStroke) then st.frozenFirst
            else (bStroke, a, b, c) :: st.frozenFirst
          let st' := { st with frozenFirst := frozen' }
          if !caseTwo then
            (some (bStroke, .noGap), { st' with lastChecked := i - 1 })
          else
            let candExt := if st.segDir = .up then b.high else b.low
            match evalSecondSeq st.segDir candExt (allPens.drop (bStroke + 1)) with
            | .confirmed =>
              (some (bStroke, .secondFractal), { st' with lastChecked := i - 1 })
            | .killedByNewExtreme =>
              scanTriggerLoop cfg allPens st' (i + 1) steps
            | .openAtPrefixEnd =>
              (none, { st' with unresolvedBlocked := true })
    | _, _, _ => (none, st)

def scanTrigger (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (st : FirstState P) :
    Option (Nat × SegTermKind) × FirstState P :=
  let n := st.std.length
  if n < 3 || st.unresolvedBlocked then
    (none, st)
  else
    let startIdx := max 1 st.lastChecked
    if startIdx + 1 < n then
      scanTriggerLoop cfg allPens st startIdx (n - 1 - startIdx)
    else
      (none, st)

/-- 给定段起点 `segStart`，逐笔推进寻找下一已确认线段；构造门不满足则 `skipTrigger` 后继续
（对齐 `segment.rs:1108-1182`）。 -/
def scanOneLoop (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (segStart : Nat)
    (cursor : Nat) (st : FirstState P) : List (Pen P) → Option (Segment P × Nat)
  | [] => none
  | p :: ps =>
    if p.dir = st.segDir then
      scanOneLoop cfg allPens segStart (cursor + 1) st ps
    else
      let st1 := appendFeature st cursor p
      let (hit?, st2) := scanTrigger cfg allPens st1
      match hit? with
      | none => scanOneLoop cfg allPens segStart (cursor + 1) st2 ps
      | some (k, kind) =>
        if k > segStart then
          let chunk := (allPens.drop segStart).take (k - segStart)
          match segmentOfPens segStart (some kind) chunk with
          | some seg => some (seg, k)
          | none => if chunk.length < 3 then scanOneLoop cfg allPens segStart (cursor + 1) (st2.skipTrigger k) ps else none
        else
          scanOneLoop cfg allPens segStart (cursor + 1) (st2.skipTrigger k) ps

def scanOne (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (segStart : Nat) :
    Option (Segment P × Nat) :=
  match allPens.drop segStart with
  | [] => none
  | p :: ps => scanOneLoop cfg allPens segStart segStart (FirstState.init p.dir) (p :: ps)

/-- 剩余笔构成的最长合法开放末段（与 `Chan.Defs.Base.Segment.nextSegment` 同口径）。 -/
def openTail (segStart : Nat) (rest : List (Pen P)) : Option (Segment P) :=
  let sizes := (List.range ((rest.length - 1) / 2)).map (fun n => 3 + 2 * n)
  sizes.reverse.findSome? fun n => segmentOfPens segStart none (rest.take n)

/-- 旧教义主循环：输出全部已确认线段；若 `includeOpen = true`，尾部补开放末段以与其余候选同表对照。 -/
def walk (cfg : OldDoctrineConfig) (includeOpen : Bool) (allPens : List (Pen P))
    (segStart : Nat) : Nat → List (Segment P)
  | 0 => []
  | fuel + 1 =>
    match scanOne cfg allPens segStart with
    | some (seg, nextStart) => seg :: walk cfg includeOpen allPens nextStart fuel
    | none => if includeOpen then (openTail segStart (allPens.drop segStart)).toList else []

/-- 旧教义：仅输出已确认的线段序列（输入笔序列与起点）。 -/
def confirmedSegments (cfg : OldDoctrineConfig := .doctrine) (pens : List (Pen P)) (start : Nat) :
    List (Segment P) :=
  walk cfg false pens start pens.length

/-- 旧教义：输出完整轨迹（已确认线段加尾部开放末段，与 `segmentTrace` 同接口）。 -/
def trace (cfg : OldDoctrineConfig := .doctrine) (pens : List (Pen P)) (start : Nat) :
    List (Segment P) :=
  walk cfg true pens start pens.length

end AuditGate
#eval show IO Unit from do
  for (lab,_,v,_) in allCases do
    let ps := pensOfRat (toRatList v)
    for (g,orig) in [(true,runC8 ps 0),(false,runC8b ps 0)] do
      let r := projSegs (AuditGate.trace ⟨g⟩ ps 0)
      if orig != r then IO.println s!"改变 Gate {lab} {g}"
  IO.println "完毕 Gate"
namespace AuditFreeze

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
variable {P : Type _} [LinearOrder P]

/-- 旧教义配置：唯一显式开关是 G-4 缺口封闭（`xianduan.md` §4 / §10 规则 6 与
`feature_seq.rs:1076-1077` 为 `true`；仅按 §7.1 第 4 条 a-b 判缺口不走 `closed_by_c` 时为 `false`）。 -/
structure OldDoctrineConfig where
  strictGapClosure : Bool := true
  deriving DecidableEq, Repr

def OldDoctrineConfig.doctrine : OldDoctrineConfig := ⟨true⟩
def OldDoctrineConfig.noGapClosure : OldDoctrineConfig := ⟨false⟩

/-- 旧教义标准特征序列元素：区间高低点与代表笔下标（对应 `feature_seq.rs::FeatElem`）。 -/
structure OldFeatElem (P : Type _) [LinearOrder P] where
  high : P
  low : P
  strokeIdx : Nat
  deriving DecidableEq

/-- 第二种情况语义三态（`xianduan.md` §5.1，#1344 第一问）。 -/
inductive SecondTerminal where
  | confirmed
  | killedByNewExtreme
  | openAtPrefixEnd
  deriving DecidableEq, Repr

/-- 峰候选谓词：b 比前一标准元素 a 在段方向上更极端（向上看 high，向下看 low）。 -/
def isPeak (d : Dir) (a b : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high) else decide (b.low < a.low)

/-- a、b 之间是否存在缺口（`071:40`，相切口径 `closed`，#246 / #1600 / `xianduan.md` §6.3）。 -/
def hasGapAB (d : Dir) (a b : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.low) else decide (b.high < a.low)

/-- 第三元素 c 是否封闭 a、b 间缺口（`xianduan.md` §4 G-4 `strict`，相切口径 `closed`）。 -/
def closedByC (d : Dir) (a c : OldFeatElem P) : Bool :=
  if d = .up then decide (c.low ≤ a.high) else decide (a.low ≤ c.high)

/-- 第 67 课严格分型谓词（仅服务第二种情况，对齐 `feature_seq.rs:278,293` 与
`Origin.SegmentFeatureSeq.IsTopFractal`/`IsBottomFractal`）。 -/
def isStrictFractal (d : Dir) (a b c : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high ∧ c.high < b.high)
  else decide (b.low < a.low ∧ b.low < c.low)

/-- 第一种情况唯一确认判据（`xianduan.md` §7.1 第 4 条，`071:30` / `071:32` 先破判据；
向上段 `b.high > a.high ∧ c.high ≤ b.high ∧ c.low < b.low`，向下段镜像）。 -/
def caseOneConfirms (d : Dir) (a b c : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high ∧ c.high ≤ b.high ∧ c.low < b.low)
  else decide (b.low < a.low ∧ b.low ≤ c.low ∧ b.high < c.high)

/-- 单步方向性包含合并（对齐 `feature_seq.rs:335-366` `apply_inclusion`；栈顶在表头，不回溯）。 -/
def applySecondInclusion (elemsRev : List (P × P)) (h l : P) (dirState : Dir) :
    List (P × P) × Dir :=
  match elemsRev with
  | [] => ([(h, l)], dirState)
  | (lh, ll) :: rest =>
    let leftInc := decide (h ≤ lh ∧ ll ≤ l)
    let rightInc := decide (lh ≤ h ∧ l ≤ ll)
    if leftInc || rightInc then
      if dirState = .up then
        ((max lh h, max ll l) :: rest, dirState)
      else
        ((min lh h, min ll l) :: rest, dirState)
    else
      let newDir :=
        if lh < h ∧ ll < l then Dir.up
        else if h < lh ∧ l < ll then Dir.down
        else dirState
      ((h, l) :: (lh, ll) :: rest, newDir)

/-- 第二特征序列尾部三元组是否形成任意分型（顶或底，`xianduan.md` §3 G-3，`067:46`）。 -/
def checkSecondTail : List (P × P) → Bool
  | (ch, cl) :: (bh, bl) :: (ah, al) :: _ =>
    decide ((ah < bh ∧ ch < bh) ∨ (bl < al ∧ bl < cl))
  | _ => false

/-- 原方向价格严格越过候选极值 P（`078:52`，#1344 第二问；使用该笔原始极值，非合并后极值）。 -/
def breachesExtreme (segDir : Dir) (candExt : P) (p : Pen P) : Bool :=
  if segDir = .up then decide (candExt < p.range.hi)
  else decide (p.range.lo < candExt)

/-- 第二特征序列逐笔左折叠（#1344 第一、二问；对齐 `second_fold.rs:176-298`）。
同向笔先做包含处理并检查任意分型，未成分型再以原始极值检查严格越界。 -/
def evalSecondSeqAux (segDir : Dir) (candExt : P) (elemsRev : List (P × P)) (dirState : Dir) :
    List (Pen P) → SecondTerminal
  | [] => .openAtPrefixEnd
  | p :: ps =>
    if p.dir ≠ segDir then
      evalSecondSeqAux segDir candExt elemsRev dirState ps
    else
      let (elemsRev', dirState') := applySecondInclusion elemsRev p.range.hi p.range.lo dirState
      if checkSecondTail elemsRev' then
        .confirmed
      else if breachesExtreme segDir candExt p then
        .killedByNewExtreme
      else
        evalSecondSeqAux segDir candExt elemsRev' dirState' ps

/-- 第二特征序列入口：自 `bStroke + 1` 起收集同向笔，初始包含方向取 `segDir.flip`（`second_fold.rs:127-130`）。 -/
def evalSecondSeq (segDir : Dir) (candExt : P) (pensAfterB : List (Pen P)) : SecondTerminal :=
  evalSecondSeqAux segDir candExt [] segDir.flip pensAfterB

/-- 第一特征序列状态机状态（对应 `feature_seq.rs::FeatureSeqState`，无限扫描窗口与无限尾窗）。 -/
structure FirstState (P : Type _) [LinearOrder P] where
  segDir : Dir
  std : List (OldFeatElem P)
  dirState : Dir
  lastChecked : Nat
  skipUntil : Option Nat
  unresolvedBlocked : Bool
  frozenFirst : List (Nat × OldFeatElem P × OldFeatElem P × OldFeatElem P)
  deriving DecidableEq

def FirstState.init (segDir : Dir) : FirstState P :=
  ⟨segDir, [], segDir, 0, none, false, []⟩

def FirstState.skipTrigger (st : FirstState P) (k : Nat) : FirstState P :=
  { st with
    skipUntil := some k
    frozenFirst := st.frozenFirst.filter fun entry => entry.1 > k }

/-- 增量追加一根反向笔到第一特征序列（`xianduan.md` §7.1 第 2、3、4 条；对齐 `feature_seq.rs:683-820`）。
- R1（`rightInc && moreExtreme`）：转折点前后两元素 (a, b) 不做包含，直接追加，不更新 `dirState`；
- 无缺口并列（`rightInc && tieExtreme && !leftInc && peak && !gapAB`）：直接追加，交先破判据裁决；
- R2（`peak && (!gapAB || !leftInc)`）：第一种情况 `c ⊂ b` 或有缺口并列记为窗成员，b 区间与代表笔不动；
- R3（其余互含）：按 `dirState` 方向性单步合并；有缺口 `c ⊂ b`（`peak` 为真）代表笔保持 b，否则改为入笔。 -/
def appendFeature (st : FirstState P) (idx : Nat) (p : Pen P) : FirstState P :=
  let high := p.range.hi
  let low := p.range.lo
  let incoming : OldFeatElem P := ⟨high, low, idx⟩
  match st.std.reverse with
  | [] => { st with std := [incoming] }
  | last :: revInit =>
    let leftInc := decide (high ≤ last.high ∧ last.low ≤ low)
    let rightInc := decide (last.high ≤ high ∧ low ≤ last.low)
    if leftInc || rightInc then
      let moreExtreme :=
        if st.segDir = .up then decide (last.high < high) else decide (low < last.low)
      let tieExtreme :=
        if st.segDir = .up then decide (high = last.high) else decide (low = last.low)
      let peak := match revInit with
        | a :: _ => isPeak st.segDir a last
        | [] => false
      let gapAB := peak && match revInit with
        | a :: _ => hasGapAB st.segDir a last
        | [] => false
      if rightInc && moreExtreme then
        { st with std := st.std ++ [incoming] }
      else if rightInc && tieExtreme && !leftInc && peak && !gapAB then
        { st with std := st.std ++ [incoming] }
      else if peak && (!gapAB || !leftInc) then
        st
      else
        let (mh, ml) :=
          if st.dirState = .up then (max last.high high, max last.low low)
          else (min last.high high, min last.low low)
        let repIdx := if peak then last.strokeIdx else idx
        let newStd := revInit.reverse ++ [⟨mh, ml, repIdx⟩]
        { st with std := newStd, lastChecked := newStd.length - 3 }
    else
      let newDir :=
        if last.high < high ∧ last.low < low then Dir.up
        else if high < last.high ∧ low < last.low then Dir.down
        else st.dirState
      { st with std := st.std ++ [incoming], dirState := newDir }

/-- 从 `startIdx` 起按序检查标准特征序列上的候选三元组（`xianduan.md` §7.1 第 1、4、8 条；
对齐 `feature_seq.rs:1045-1204` `scan_trigger`）。遇到未决第二种候选即置 `unresolvedBlocked` 封段。 -/
def scanTriggerLoop (cfg : OldDoctrineConfig) (allPens : List (Pen P))
    (st : FirstState P) (i : Nat) : Nat → Option (Nat × SegTermKind) × FirstState P
  | 0 => (none, st)
  | steps + 1 =>
    match st.std[i - 1]?, st.std[i]?, st.std[i + 1]? with
    | some a0, some b0, some c0 =>
      let bStroke := b0.strokeIdx
      let skipped := match st.skipUntil with
        | some s => decide (bStroke ≤ s)
        | none => false
      if skipped then
        scanTriggerLoop cfg allPens st (i + 1) steps
      else
        let (a, b, c) :=
          match st.frozenFirst.find? (fun entry => entry.1 == bStroke) with
          | some (_, fa, fb, fc) => (fa, fb, fc)
          | none => (a0, b0, c0)
        let peak := isPeak st.segDir a b
        let rawGap := peak && hasGapAB st.segDir a b
        let closed := closedByC st.segDir a c
        let caseTwo := rawGap && (!cfg.strictGapClosure || !closed)
        let admissible :=
          if !peak then false
          else if caseTwo then isStrictFractal st.segDir a b c
          else caseOneConfirms st.segDir a b c
        if !admissible then
          scanTriggerLoop cfg allPens st (i + 1) steps
        else
          let frozen' :=
            if st.frozenFirst.any (fun entry => entry.1 == bStroke) then st.frozenFirst
            else (bStroke, a, b, c) :: st.frozenFirst
          let st' := { st with frozenFirst := frozen'.take 0 }
          if !caseTwo then
            (some (bStroke, .noGap), { st' with lastChecked := i - 1 })
          else
            let candExt := if st.segDir = .up then b.high else b.low
            match evalSecondSeq st.segDir candExt (allPens.drop (bStroke + 1)) with
            | .confirmed =>
              (some (bStroke, .secondFractal), { st' with lastChecked := i - 1 })
            | .killedByNewExtreme =>
              scanTriggerLoop cfg allPens st' (i + 1) steps
            | .openAtPrefixEnd =>
              (none, { st' with unresolvedBlocked := true })
    | _, _, _ => (none, st)

def scanTrigger (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (st : FirstState P) :
    Option (Nat × SegTermKind) × FirstState P :=
  let n := st.std.length
  if n < 3 || st.unresolvedBlocked then
    (none, st)
  else
    let startIdx := max 1 st.lastChecked
    if startIdx + 1 < n then
      scanTriggerLoop cfg allPens st startIdx (n - 1 - startIdx)
    else
      (none, st)

/-- 给定段起点 `segStart`，逐笔推进寻找下一已确认线段；构造门不满足则 `skipTrigger` 后继续
（对齐 `segment.rs:1108-1182`）。 -/
def scanOneLoop (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (segStart : Nat)
    (cursor : Nat) (st : FirstState P) : List (Pen P) → Option (Segment P × Nat)
  | [] => none
  | p :: ps =>
    if p.dir = st.segDir then
      scanOneLoop cfg allPens segStart (cursor + 1) st ps
    else
      let st1 := appendFeature st cursor p
      let (hit?, st2) := scanTrigger cfg allPens st1
      match hit? with
      | none => scanOneLoop cfg allPens segStart (cursor + 1) st2 ps
      | some (k, kind) =>
        if k > segStart then
          let chunk := (allPens.drop segStart).take (k - segStart)
          match segmentOfPens segStart (some kind) chunk with
          | some seg => some (seg, k)
          | none => scanOneLoop cfg allPens segStart (cursor + 1) (st2.skipTrigger k) ps
        else
          scanOneLoop cfg allPens segStart (cursor + 1) (st2.skipTrigger k) ps

def scanOne (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (segStart : Nat) :
    Option (Segment P × Nat) :=
  match allPens.drop segStart with
  | [] => none
  | p :: ps => scanOneLoop cfg allPens segStart segStart (FirstState.init p.dir) (p :: ps)

/-- 剩余笔构成的最长合法开放末段（与 `Chan.Defs.Base.Segment.nextSegment` 同口径）。 -/
def openTail (segStart : Nat) (rest : List (Pen P)) : Option (Segment P) :=
  let sizes := (List.range ((rest.length - 1) / 2)).map (fun n => 3 + 2 * n)
  sizes.reverse.findSome? fun n => segmentOfPens segStart none (rest.take n)

/-- 旧教义主循环：输出全部已确认线段；若 `includeOpen = true`，尾部补开放末段以与其余候选同表对照。 -/
def walk (cfg : OldDoctrineConfig) (includeOpen : Bool) (allPens : List (Pen P))
    (segStart : Nat) : Nat → List (Segment P)
  | 0 => []
  | fuel + 1 =>
    match scanOne cfg allPens segStart with
    | some (seg, nextStart) => seg :: walk cfg includeOpen allPens nextStart fuel
    | none => if includeOpen then (openTail segStart (allPens.drop segStart)).toList else []

/-- 旧教义：仅输出已确认的线段序列（输入笔序列与起点）。 -/
def confirmedSegments (cfg : OldDoctrineConfig := .doctrine) (pens : List (Pen P)) (start : Nat) :
    List (Segment P) :=
  walk cfg false pens start pens.length

/-- 旧教义：输出完整轨迹（已确认线段加尾部开放末段，与 `segmentTrace` 同接口）。 -/
def trace (cfg : OldDoctrineConfig := .doctrine) (pens : List (Pen P)) (start : Nat) :
    List (Segment P) :=
  walk cfg true pens start pens.length

end AuditFreeze
#eval show IO Unit from do
  for (lab,_,v,_) in allCases do
    let ps := pensOfRat (toRatList v)
    for (g,orig) in [(true,runC8 ps 0),(false,runC8b ps 0)] do
      let r := projSegs (AuditFreeze.trace ⟨g⟩ ps 0)
      if orig != r then IO.println s!"改变 Freeze {lab} {g}"
  IO.println "完毕 Freeze"
namespace AuditTail

open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
variable {P : Type _} [LinearOrder P]

/-- 旧教义配置：唯一显式开关是 G-4 缺口封闭（`xianduan.md` §4 / §10 规则 6 与
`feature_seq.rs:1076-1077` 为 `true`；仅按 §7.1 第 4 条 a-b 判缺口不走 `closed_by_c` 时为 `false`）。 -/
structure OldDoctrineConfig where
  strictGapClosure : Bool := true
  deriving DecidableEq, Repr

def OldDoctrineConfig.doctrine : OldDoctrineConfig := ⟨true⟩
def OldDoctrineConfig.noGapClosure : OldDoctrineConfig := ⟨false⟩

/-- 旧教义标准特征序列元素：区间高低点与代表笔下标（对应 `feature_seq.rs::FeatElem`）。 -/
structure OldFeatElem (P : Type _) [LinearOrder P] where
  high : P
  low : P
  strokeIdx : Nat
  deriving DecidableEq

/-- 第二种情况语义三态（`xianduan.md` §5.1，#1344 第一问）。 -/
inductive SecondTerminal where
  | confirmed
  | killedByNewExtreme
  | openAtPrefixEnd
  deriving DecidableEq, Repr

/-- 峰候选谓词：b 比前一标准元素 a 在段方向上更极端（向上看 high，向下看 low）。 -/
def isPeak (d : Dir) (a b : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high) else decide (b.low < a.low)

/-- a、b 之间是否存在缺口（`071:40`，相切口径 `closed`，#246 / #1600 / `xianduan.md` §6.3）。 -/
def hasGapAB (d : Dir) (a b : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.low) else decide (b.high < a.low)

/-- 第三元素 c 是否封闭 a、b 间缺口（`xianduan.md` §4 G-4 `strict`，相切口径 `closed`）。 -/
def closedByC (d : Dir) (a c : OldFeatElem P) : Bool :=
  if d = .up then decide (c.low ≤ a.high) else decide (a.low ≤ c.high)

/-- 第 67 课严格分型谓词（仅服务第二种情况，对齐 `feature_seq.rs:278,293` 与
`Origin.SegmentFeatureSeq.IsTopFractal`/`IsBottomFractal`）。 -/
def isStrictFractal (d : Dir) (a b c : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high ∧ c.high < b.high)
  else decide (b.low < a.low ∧ b.low < c.low)

/-- 第一种情况唯一确认判据（`xianduan.md` §7.1 第 4 条，`071:30` / `071:32` 先破判据；
向上段 `b.high > a.high ∧ c.high ≤ b.high ∧ c.low < b.low`，向下段镜像）。 -/
def caseOneConfirms (d : Dir) (a b c : OldFeatElem P) : Bool :=
  if d = .up then decide (a.high < b.high ∧ c.high ≤ b.high ∧ c.low < b.low)
  else decide (b.low < a.low ∧ b.low ≤ c.low ∧ b.high < c.high)

/-- 单步方向性包含合并（对齐 `feature_seq.rs:335-366` `apply_inclusion`；栈顶在表头，不回溯）。 -/
def applySecondInclusion (elemsRev : List (P × P)) (h l : P) (dirState : Dir) :
    List (P × P) × Dir :=
  match elemsRev with
  | [] => ([(h, l)], dirState)
  | (lh, ll) :: rest =>
    let leftInc := decide (h ≤ lh ∧ ll ≤ l)
    let rightInc := decide (lh ≤ h ∧ l ≤ ll)
    if leftInc || rightInc then
      if dirState = .up then
        ((max lh h, max ll l) :: rest, dirState)
      else
        ((min lh h, min ll l) :: rest, dirState)
    else
      let newDir :=
        if lh < h ∧ ll < l then Dir.up
        else if h < lh ∧ l < ll then Dir.down
        else dirState
      ((h, l) :: (lh, ll) :: rest, newDir)

/-- 第二特征序列尾部三元组是否形成任意分型（顶或底，`xianduan.md` §3 G-3，`067:46`）。 -/
def checkSecondTail : List (P × P) → Bool
  | (ch, cl) :: (bh, bl) :: (ah, al) :: _ =>
    decide ((ah < bh ∧ ch < bh) ∨ (bl < al ∧ bl < cl))
  | _ => false

/-- 原方向价格严格越过候选极值 P（`078:52`，#1344 第二问；使用该笔原始极值，非合并后极值）。 -/
def breachesExtreme (segDir : Dir) (candExt : P) (p : Pen P) : Bool :=
  if segDir = .up then decide (candExt < p.range.hi)
  else decide (p.range.lo < candExt)

/-- 第二特征序列逐笔左折叠（#1344 第一、二问；对齐 `second_fold.rs:176-298`）。
同向笔先做包含处理并检查任意分型，未成分型再以原始极值检查严格越界。 -/
def evalSecondSeqAux (segDir : Dir) (candExt : P) (elemsRev : List (P × P)) (dirState : Dir) :
    List (Pen P) → SecondTerminal
  | [] => .openAtPrefixEnd
  | p :: ps =>
    if p.dir ≠ segDir then
      evalSecondSeqAux segDir candExt elemsRev dirState ps
    else
      let (elemsRev', dirState') := applySecondInclusion elemsRev p.range.hi p.range.lo dirState
      if checkSecondTail elemsRev' then
        .confirmed
      else if breachesExtreme segDir candExt p then
        .killedByNewExtreme
      else
        evalSecondSeqAux segDir candExt elemsRev' dirState' ps

/-- 第二特征序列入口：自 `bStroke + 1` 起收集同向笔，初始包含方向取 `segDir.flip`（`second_fold.rs:127-130`）。 -/
def evalSecondSeq (segDir : Dir) (candExt : P) (pensAfterB : List (Pen P)) : SecondTerminal :=
  evalSecondSeqAux segDir candExt [] segDir.flip pensAfterB

/-- 第一特征序列状态机状态（对应 `feature_seq.rs::FeatureSeqState`，无限扫描窗口与无限尾窗）。 -/
structure FirstState (P : Type _) [LinearOrder P] where
  segDir : Dir
  std : List (OldFeatElem P)
  dirState : Dir
  lastChecked : Nat
  skipUntil : Option Nat
  unresolvedBlocked : Bool
  frozenFirst : List (Nat × OldFeatElem P × OldFeatElem P × OldFeatElem P)
  deriving DecidableEq

def FirstState.init (segDir : Dir) : FirstState P :=
  ⟨segDir, [], segDir, 0, none, false, []⟩

def FirstState.skipTrigger (st : FirstState P) (k : Nat) : FirstState P :=
  { st with
    skipUntil := some k
    frozenFirst := st.frozenFirst.filter fun entry => entry.1 > k }

/-- 增量追加一根反向笔到第一特征序列（`xianduan.md` §7.1 第 2、3、4 条；对齐 `feature_seq.rs:683-820`）。
- R1（`rightInc && moreExtreme`）：转折点前后两元素 (a, b) 不做包含，直接追加，不更新 `dirState`；
- 无缺口并列（`rightInc && tieExtreme && !leftInc && peak && !gapAB`）：直接追加，交先破判据裁决；
- R2（`peak && (!gapAB || !leftInc)`）：第一种情况 `c ⊂ b` 或有缺口并列记为窗成员，b 区间与代表笔不动；
- R3（其余互含）：按 `dirState` 方向性单步合并；有缺口 `c ⊂ b`（`peak` 为真）代表笔保持 b，否则改为入笔。 -/
def appendFeature (st : FirstState P) (idx : Nat) (p : Pen P) : FirstState P :=
  let high := p.range.hi
  let low := p.range.lo
  let incoming : OldFeatElem P := ⟨high, low, idx⟩
  match st.std.reverse with
  | [] => { st with std := [incoming] }
  | last :: revInit =>
    let leftInc := decide (high ≤ last.high ∧ last.low ≤ low)
    let rightInc := decide (last.high ≤ high ∧ low ≤ last.low)
    if leftInc || rightInc then
      let moreExtreme :=
        if st.segDir = .up then decide (last.high < high) else decide (low < last.low)
      let tieExtreme :=
        if st.segDir = .up then decide (high = last.high) else decide (low = last.low)
      let peak := match revInit with
        | a :: _ => isPeak st.segDir a last
        | [] => false
      let gapAB := peak && match revInit with
        | a :: _ => hasGapAB st.segDir a last
        | [] => false
      if rightInc && moreExtreme then
        { st with std := st.std ++ [incoming] }
      else if rightInc && tieExtreme && !leftInc && peak && !gapAB then
        { st with std := st.std ++ [incoming] }
      else if peak && (!gapAB || !leftInc) then
        st
      else
        let (mh, ml) :=
          if st.dirState = .up then (max last.high high, max last.low low)
          else (min last.high high, min last.low low)
        let repIdx := if peak then last.strokeIdx else idx
        let newStd := revInit.reverse ++ [⟨mh, ml, repIdx⟩]
        { st with std := newStd, lastChecked := newStd.length - 3 }
    else
      let newDir :=
        if last.high < high ∧ last.low < low then Dir.up
        else if high < last.high ∧ low < last.low then Dir.down
        else st.dirState
      { st with std := st.std ++ [incoming], dirState := newDir }

/-- 从 `startIdx` 起按序检查标准特征序列上的候选三元组（`xianduan.md` §7.1 第 1、4、8 条；
对齐 `feature_seq.rs:1045-1204` `scan_trigger`）。遇到未决第二种候选即置 `unresolvedBlocked` 封段。 -/
def scanTriggerLoop (cfg : OldDoctrineConfig) (allPens : List (Pen P))
    (st : FirstState P) (i : Nat) : Nat → Option (Nat × SegTermKind) × FirstState P
  | 0 => (none, st)
  | steps + 1 =>
    match st.std[i - 1]?, st.std[i]?, st.std[i + 1]? with
    | some a0, some b0, some c0 =>
      let bStroke := b0.strokeIdx
      let skipped := match st.skipUntil with
        | some s => decide (bStroke ≤ s)
        | none => false
      if skipped then
        scanTriggerLoop cfg allPens st (i + 1) steps
      else
        let (a, b, c) :=
          match st.frozenFirst.find? (fun entry => entry.1 == bStroke) with
          | some (_, fa, fb, fc) => (fa, fb, fc)
          | none => (a0, b0, c0)
        let peak := isPeak st.segDir a b
        let rawGap := peak && hasGapAB st.segDir a b
        let closed := closedByC st.segDir a c
        let caseTwo := rawGap && (!cfg.strictGapClosure || !closed)
        let admissible :=
          if !peak then false
          else if caseTwo then isStrictFractal st.segDir a b c
          else caseOneConfirms st.segDir a b c
        if !admissible then
          scanTriggerLoop cfg allPens st (i + 1) steps
        else
          let frozen' :=
            if st.frozenFirst.any (fun entry => entry.1 == bStroke) then st.frozenFirst
            else (bStroke, a, b, c) :: st.frozenFirst
          let st' := { st with frozenFirst := frozen' }
          if !caseTwo then
            (some (bStroke, .noGap), { st' with lastChecked := i - 1 })
          else
            let candExt := if st.segDir = .up then b.high else b.low
            match evalSecondSeq st.segDir candExt (allPens.drop (bStroke + 1)) with
            | .confirmed =>
              (some (bStroke, .secondFractal), { st' with lastChecked := i - 1 })
            | .killedByNewExtreme =>
              scanTriggerLoop cfg allPens st' (i + 1) steps
            | .openAtPrefixEnd =>
              (none, { st' with unresolvedBlocked := true })
    | _, _, _ => (none, st)

def scanTrigger (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (st : FirstState P) :
    Option (Nat × SegTermKind) × FirstState P :=
  let n := st.std.length
  if n < 3 || st.unresolvedBlocked then
    (none, st)
  else
    let startIdx := max (max 1 st.lastChecked) (n - 7)
    if startIdx + 1 < n then
      scanTriggerLoop cfg allPens st startIdx (n - 1 - startIdx)
    else
      (none, st)

/-- 给定段起点 `segStart`，逐笔推进寻找下一已确认线段；构造门不满足则 `skipTrigger` 后继续
（对齐 `segment.rs:1108-1182`）。 -/
def scanOneLoop (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (segStart : Nat)
    (cursor : Nat) (st : FirstState P) : List (Pen P) → Option (Segment P × Nat)
  | [] => none
  | p :: ps =>
    if p.dir = st.segDir then
      scanOneLoop cfg allPens segStart (cursor + 1) st ps
    else
      let st1 := appendFeature st cursor p
      let (hit?, st2) := scanTrigger cfg allPens st1
      match hit? with
      | none => scanOneLoop cfg allPens segStart (cursor + 1) st2 ps
      | some (k, kind) =>
        if k > segStart then
          let chunk := (allPens.drop segStart).take (k - segStart)
          match segmentOfPens segStart (some kind) chunk with
          | some seg => some (seg, k)
          | none => scanOneLoop cfg allPens segStart (cursor + 1) (st2.skipTrigger k) ps
        else
          scanOneLoop cfg allPens segStart (cursor + 1) (st2.skipTrigger k) ps

def scanOne (cfg : OldDoctrineConfig) (allPens : List (Pen P)) (segStart : Nat) :
    Option (Segment P × Nat) :=
  match allPens.drop segStart with
  | [] => none
  | p :: ps => scanOneLoop cfg allPens segStart segStart (FirstState.init p.dir) (p :: ps)

/-- 剩余笔构成的最长合法开放末段（与 `Chan.Defs.Base.Segment.nextSegment` 同口径）。 -/
def openTail (segStart : Nat) (rest : List (Pen P)) : Option (Segment P) :=
  let sizes := (List.range ((rest.length - 1) / 2)).map (fun n => 3 + 2 * n)
  sizes.reverse.findSome? fun n => segmentOfPens segStart none (rest.take n)

/-- 旧教义主循环：输出全部已确认线段；若 `includeOpen = true`，尾部补开放末段以与其余候选同表对照。 -/
def walk (cfg : OldDoctrineConfig) (includeOpen : Bool) (allPens : List (Pen P))
    (segStart : Nat) : Nat → List (Segment P)
  | 0 => []
  | fuel + 1 =>
    match scanOne cfg allPens segStart with
    | some (seg, nextStart) => seg :: walk cfg includeOpen allPens nextStart fuel
    | none => if includeOpen then (openTail segStart (allPens.drop segStart)).toList else []

/-- 旧教义：仅输出已确认的线段序列（输入笔序列与起点）。 -/
def confirmedSegments (cfg : OldDoctrineConfig := .doctrine) (pens : List (Pen P)) (start : Nat) :
    List (Segment P) :=
  walk cfg false pens start pens.length

/-- 旧教义：输出完整轨迹（已确认线段加尾部开放末段，与 `segmentTrace` 同接口）。 -/
def trace (cfg : OldDoctrineConfig := .doctrine) (pens : List (Pen P)) (start : Nat) :
    List (Segment P) :=
  walk cfg true pens start pens.length

end AuditTail
#eval show IO Unit from do
  for (lab,_,v,_) in allCases do
    let ps := pensOfRat (toRatList v)
    for (g,orig) in [(true,runC8 ps 0),(false,runC8b ps 0)] do
      let r := projSegs (AuditTail.trace ⟨g⟩ ps 0)
      if orig != r then IO.println s!"改变 Tail {lab} {g}"
  IO.println "完毕 Tail"
