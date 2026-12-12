module

public import Chan.Exec.Incremental
public import Chan.Exec.Tower
public import Chan.Exec.Center
public import Chan.Defs.Base.Instance
public import Chan.Defs.Signal.Phase

/-!
# 从原始 K 线到逐层读数的增量机与批量对照（#2756）

`execPrefixes` 从空历史开始，每根 K 线推进一次。`execPrefixes_eq` 对齐批量重算的
全部前缀，不要求选定笔规则或级别规则。塔的规范性另要求 `DeterministicRule` 与
`MinThree`。每个切点行都用底层段坐标；还原层后才读取本层窗口、局部切点和原 K 来源。

`machineRead` 问几何窗口；`bookThird?` 问认证枢账中的序号，须给主干认可的认证器。
两者都不作跨未来公布承诺。
-/

@[expose] public section

namespace Chan.Exec

open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Defs.Path
open Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal Chan.Proofs.CanonicalTower

universe u v
variable {P : Type u} [LinearOrder P]

/-- 由调用者指定包含、笔与破平、线段起点和规则，以及建塔和粗化策略。 -/

structure ExecConfig where
  policy : InitIncludePolicy
  pen : PenExecParams
  seg : SegRuleConfig
  start : Nat
  rule : BlockRule.{u}
  dir : CoarseDirPolicy

/-- K 线诊断快照。 -/
structure Snapshot (P : Type u) [LinearOrder P] where
  merged : List (MergedBar P)
  fractals : List (LocalFractal P)
  pens : List (Pen P)
  segs : List (Segment P)
  base : AltSeq P
  cuts : List (List Nat)

/-- 批量重算：每个前缀从头算。 -/
def batchSnapshot (c : ExecConfig.{u}) (h : History (Bar P)) : Snapshot P :=
  let merged := klineNormalize c.policy h
  let pens := parsePens c.pen.rule merged c.pen.tie
  let base := parseSegments c.seg pens c.start
  ⟨merged, scanLocalFractals merged, pens, segmentTrace c.seg pens c.start, base, execTower c.rule c.dir base⟩

/-- K 线诊断层总执行体：笔层以下增量，线段与塔按当前笔读数重算。 -/
def execMachine (c : ExecConfig.{u}) : Machine.{u, u, u} (Bar P) (Snapshot P) where
  State := PenState P
  init := PenState.init c.policy
  step := PenState.step c.pen
  read s :=
    let pens := s.read c.pen
    let base := parseSegments c.seg pens c.start
    ⟨s.fractal.kline.read, s.fractal.read, pens, segmentTrace c.seg pens c.start, base,
      execTower c.rule c.dir base⟩

theorem execMachine_refines (c : ExecConfig.{u}) :
    Refines (execMachine (P := P) c) (batchSnapshot c) := by
 intro h
 let p:=(penMachine c.policy c.pen).run h
 have hf:= (pRun c.policy c.pen h).1
 have hk:= (fRun c.policy h).1
 have h1:=klineMachine_refines (P:=P) c.policy h
 have h2:=fractalMachine_refines (P:=P) c.policy h
 have h3:=penMachine_refines (P:=P) c.policy c.pen h
 change Snapshot.mk p.fractal.kline.read p.fractal.read (p.read c.pen) _ _ _=_
 have merged:p.fractal.kline.read=klineNormalize c.policy h:=by rw [show p.fractal=(fractalMachine c.policy).run h from hf,hk];exact h1
 have frac:p.fractal.read=scanLocalFractals (klineNormalize c.policy h):=by rw [show p.fractal=(fractalMachine c.policy).run h from hf];exact h2
 have pens:p.read c.pen=parsePens c.pen.rule (klineNormalize c.policy h) c.pen.tie:=h3
 change Snapshot.mk p.fractal.kline.read p.fractal.read (p.read c.pen) (segmentTrace c.seg (p.read c.pen) c.start) (parseSegments c.seg (p.read c.pen) c.start) (execTower c.rule c.dir (parseSegments c.seg (p.read c.pen) c.start))=_
 simp only [batchSnapshot,merged,frac,pens]

/-- 依次输出空历史、每个非空前缀及完整历史的快照。 -/
def execPrefixes (c : ExecConfig.{u}) (h : List (Bar P)) : List (Snapshot P) :=
  (execMachine c).scanFrom (execMachine c).init h

/-- 整个读数序列的精化，不只比较最后一次读数。 -/
theorem execPrefixes_eq (c : ExecConfig.{u}) (h : List (Bar P)) :
    execPrefixes c h = h.inits.map (batchSnapshot c) := by
  rw [execPrefixes, Machine.scanFrom_eq]
  exact List.map_congr_left fun p _ => execMachine_refines c p

/-- 默认破平时的基底与主干 `segmentBase` 相同。 -/
theorem execMachine_segmentBase (c : ExecConfig.{u}) (h : List (Bar P))
    (early : c.pen.tie = .preferEarlier) :
    ((execMachine c).eval h).base =
      ((segmentBase c.policy c.pen.rule c.start c.seg).build h).seq := by
  rw [execMachine_refines c h]
  unfold batchSnapshot
  rw [early]
  rfl

def execLevelTower? (c:ExecConfig.{u}) (h:List (Order.Bar P)):Option (LevelTower c.rule c.dir ((execMachine c).eval h).base):=
 let B:=(execMachine c).eval h; tryTower c.rule c.dir B.base B.cuts
theorem snapshotCuts (c:ExecConfig.{u}) (h:List (Order.Bar P)):
 ((execMachine c).eval h).cuts=execTower c.rule c.dir ((execMachine c).eval h).base:=rfl

theorem execMachine_cuts_canonical (c : ExecConfig.{u}) (hd : DeterministicRule c.rule)
    (hm : Chan.Proofs.CanonicalTower.MinThree c.rule) (h : History (Bar P)) :
    ∃ t : LocalCanonicalDecomp c.rule c.dir (batchSnapshot c h).base,
      t.val.cuts = ((execMachine (P := P) c).eval h).cuts := by
 rw [execMachine_refines c h]
 exact execTower_eq_localCanonical c.rule c.dir _ hd hm
/-- 可执行认证的产物实际是合法且局部规范的主线塔，不止 isSome。 -/
theorem validDecoded (c:ExecConfig.{u}) (h:List (Bar P)) (hd:DeterministicRule c.rule) (hm:MinThree c.rule):
 ∃t:LocalCanonicalDecomp c.rule c.dir ((execMachine c).eval h).base, execLevelTower? c h=some t.val:=by
 obtain ⟨t,e⟩:=execTower_eq_localCanonical c.rule c.dir ((execMachine c).eval h).base hd hm
 refine ⟨t,?_⟩
 have ct:((execMachine c).eval h).cuts=t.val.cuts:=e.symm
 unfold execLevelTower?;dsimp only;rw [ct,towerRound]

theorem execLevelTower_isSome (c : ExecConfig.{u}) (h : List (Bar P))
    (hd : DeterministicRule c.rule) (hm : MinThree c.rule) :
    (execLevelTower? c h).isSome = true := by
  obtain ⟨_, e⟩ := validDecoded c h hd hm
  rw [e]; rfl

abbrev LevelView (P:Type u) [LinearOrder P]:=Stage P × List Nat
def pick (depth:Nat) (x:List (LevelView P)×Stage P):Option (LevelView P):=
 if depth==x.1.length then some (x.2,[0]) else x.1[depth]?
def selected {r:BlockRule.{u}} {dir:CoarseDirPolicy} {b:AltSeq P} (t:LevelTower r dir b) (d:Nat):=t.stages?.bind (pick d)
/-- 从同一配置生成的快照回读一层。外层 `none` 是 `realize` 无法还原切点，内层 `none` 是缺层；
顶层仍保留段表，局部切点为 `[0]`。此处只读基底和切点，不为手填的快照认证切点链或零锚。
从原 K 线验证切点链、嵌套和零锚用 `execLevelTower?`，按枢账判定用 `bookThird?`。 -/
def snapshotStage (c : ExecConfig.{u}) (s : Snapshot P) (depth : Nat) :
    Option (Option (LevelView P)) :=
  (realize c.dir (Stage.bottom s.base) s.cuts).map (pick depth)

/-- 原始行情的指定层；不接受预先拼好的段列。 -/
def execStage (c : ExecConfig.{u}) (h : List (Bar P)) (depth : Nat) :
    Option (Option (LevelView P)) :=
  snapshotStage c ((execMachine c).eval h) depth

theorem execStage_eq (c:ExecConfig.{u}) (h:List (Bar P)) (k:Nat) (hd:DeterministicRule c.rule) (hm:MinThree c.rule)
 (t:LevelTower c.rule c.dir (batchSnapshot c h).base) (can:IsLocalCanonical t=true):
 execStage c h k=some (selected t k):=by
 have rows:(batchSnapshot c h).cuts=t.cuts:=towerCuts hd hm t can
 simp only [execStage,snapshotStage,execMachine_refines c h,rows,selected]
 change t.stages?.map (pick k)=some (t.stages?.bind (pick k))
 cases ht:t.stages? with
 | none=>have hf:=t.realized;change t.stages?.isSome=true at hf;rw [ht] at hf;contradiction
 | some p=>rfl
/-- 有账本时，把同一层直接喂给主线消费者；不据窗口伪造 Finished 或手填完整的中心表。 -/
def execDecomposition? (c:ExecConfig.{u}) (h:List (Bar P)) (k:Nat)
 (cert:(xs:List (Seg P))→(marks:List Nat)→Option (StageLedger c.rule k xs marks)):Option (Decomposition P):=
 (execLevelTower? c h).bind (fun t=>Decomposition.ofTowerStage? t k cert)
theorem certBridge (c:ExecConfig.{u}) (h:List (Bar P)) (k:Nat)
 (cert:(xs:List (Seg P))→(marks:List Nat)→Option (StageLedger c.rule k xs marks))
 (t:LevelTower c.rule c.dir ((execMachine c).eval h).base) (can:IsLocalCanonical t=true)
 (hd:DeterministicRule c.rule) (hm:MinThree c.rule):
 execDecomposition? c h k cert=Decomposition.ofTowerStage? t k cert:=by
 have rows:((execMachine c).eval h).cuts=t.cuts:=towerCuts hd hm t can
 unfold execDecomposition? execLevelTower?;dsimp only;rw [rows,towerRound];rfl

structure OriginPart where
 /-- 本层窗口/事件对应的底层段边界（右开）；不是原 K 线下标。 -/
 baseEdges:List Nat
 /-- 原始 K 线下标，对每段均使用主线的闭跨度。 -/
 bars:List Span
 deriving DecidableEq
def originPart (s:Stage P) (i j:Nat):OriginPart:=
 ⟨s.raw.extract i (j+1),(s.items.extract i j).map Seg.source⟩
structure Observed (P:Type u) [LinearOrder P] where
 zone:CoreHull P
 third:Bool
 covered:OriginPart
 leave:Option Span
 back:Option Span
inductive Status (A:Type v)
 | invalidTower | noLayer | noWindow | observed (out:A)
def mapStatus {A:Type u} {B:Type v} (f:A→B):Status A→Status B
 | .observed x=>.observed (f x)|.invalidTower=>.invalidTower|.noLayer=>.noLayer|.noWindow=>.noWindow
def classifyRead {A:Type v} (s:Option (Option (LevelView P))) (f:LevelView P→Option A):Status A:=
 match s with
 | none=>.invalidTower | some none=>.noLayer
 | some (some st)=>match f st with |none=>.noWindow|some x=>.observed x
def readAcc (i j:Nat) (d:Dir) (k:Nat) (s:LevelView P):Option (Observed P):=
 (CenterAcc.ofWindow? s.1.items i j).map (fun a=>⟨a.zZone,a.thirdAt d s.1.items k,originPart s.1 i j,s.1.items[k]?.map Seg.source,s.1.items[k+1]?.map Seg.source⟩)
def readFormal (i j:Nat) (d:Dir) (k:Nat) (s:LevelView P):Option (Observed P):=
 (window? s.1.items i j).map (fun z=>⟨z.zZone,z.thirdAt d s.1.items k,originPart s.1 i j,s.1.items[k]?.map Seg.source,s.1.items[k+1]?.map Seg.source⟩)
theorem readEq (i j:Nat) (d:Dir) (k:Nat) (s:LevelView P):readAcc i j d k s=readFormal i j d k s:=by
 unfold readAcc readFormal;rw [fullWindow]
 cases w:window? s.1.items i j with
 | none=>rfl
 | some z=>
   have ac:CenterAcc.ofWindow? s.1.items i j=some (CenterAcc.ofCenter z):=by rw [fullWindow,w];rfl
   have e:=ofWindow_thirdAt_append _ [] _ _ _ _ w ac d k;rw [List.append_nil] at e
   have f:(CenterAcc.ofCenter z).zZone=z.zZone:=execZZone_eq z
   simp only [Option.map_some,f,e]
/-- 按 `snapshotStage` 的输入约定读取当前快照，不根据已知后缀补全回试。 -/
def readSnapshot (c : ExecConfig.{u}) (s : Snapshot P) (depth i j : Nat) (d : Dir) (k : Nat) :
    Status (Observed P) :=
  classifyRead (snapshotStage c s depth) (readAcc i j d k)

/-- 原 K 前缀上的几何读数，包括候选离开和回试的原 K 来源。 -/
def machineRead (c:ExecConfig.{u}) (h:List (Bar P)) (depth i j:Nat) (d:Dir) (k:Nat):Status (Observed P):=
 classifyRead (execStage c h depth) (readAcc i j d k)
def towerRead {r:BlockRule.{u}} {dir:CoarseDirPolicy} {base:AltSeq P} (t:LevelTower r dir base)
 (depth i j:Nat) (d:Dir) (k:Nat):Status (Observed P):=classifyRead (some (selected t depth)) (readFormal i j d k)
theorem sourceAndReading (c:ExecConfig.{u}) (h:List (Bar P)) (depth i j:Nat) (d:Dir) (k:Nat)
 (hd:DeterministicRule c.rule) (hm:MinThree c.rule) (t:LevelTower c.rule c.dir (batchSnapshot c h).base) (can:IsLocalCanonical t=true):
 machineRead c h depth i j d k=towerRead t depth i j d k:=by
 rw [machineRead,execStage_eq c h depth hd hm t can,towerRead]
 rw [show readAcc (P:=P) i j d k=readFormal i j d k from funext (readEq i j d k)]
theorem execMachine_zZone_eq (c:ExecConfig.{u}) (h:List (Bar P)) (depth i j:Nat) (d:Dir) (k:Nat)
 (hd:DeterministicRule c.rule) (hm:MinThree c.rule) (t:LevelTower c.rule c.dir (batchSnapshot c h).base) (can:IsLocalCanonical t=true):
 mapStatus Observed.zone (machineRead c h depth i j d k)=mapStatus Observed.zone (towerRead t depth i j d k):=by rw [sourceAndReading c h depth i j d k hd hm t can]
theorem execMachine_thirdAt_eq (c:ExecConfig.{u}) (h:List (Bar P)) (depth i j:Nat) (d:Dir) (k:Nat)
 (hd:DeterministicRule c.rule) (hm:MinThree c.rule) (t:LevelTower c.rule c.dir (batchSnapshot c h).base) (can:IsLocalCanonical t=true):
 mapStatus Observed.third (machineRead c h depth i j d k)=mapStatus Observed.third (towerRead t depth i j d k):=by rw [sourceAndReading c h depth i j d k hd hm t can]

/-- 调用者只给规则前提和原始历史，即有一座合法局部规范塔承接整份读数。 -/
theorem realizedRead {P : Type u} [LinearOrder P] (c : ExecConfig.{u}) (h : List (Bar P))
    (hd : DeterministicRule c.rule) (hm : Chan.Proofs.CanonicalTower.MinThree c.rule)
    (depth i j : Nat) (side : Dir) (k : Nat) :
    ∃ t : LocalCanonicalDecomp c.rule c.dir (batchSnapshot c h).base,
      machineRead c h depth i j side k = towerRead t.val depth i j side k := by
  obtain ⟨t,_⟩ := execMachine_cuts_canonical c hd hm h
  exact ⟨t,sourceAndReading c h depth i j side k hd hm t.val t.property.2⟩

/-- 同一配置逐前缀读出的观察，等于对每个前缀分别查询。 -/
theorem prefixRead_eq (c : ExecConfig.{u}) (h : List (Bar P)) (depth i j : Nat)
    (d : Dir) (k : Nat) :
    (execPrefixes c h).map (fun s => readSnapshot c s depth i j d k) =
      h.inits.map (fun p => machineRead c p depth i j d k) := by
  rw [execPrefixes_eq, List.map_map]
  apply List.map_congr_left
  intro p _
  change readSnapshot c (batchSnapshot c p) depth i j d k =
    readSnapshot c ((execMachine c).eval p) depth i j d k
  rw [execMachine_refines c p]

theorem beyond {r:BlockRule.{u}} {dir:CoarseDirPolicy} {base:AltSeq P} (t:LevelTower r dir base)
 (rows:List (LevelView P)) (top:Stage P) (ev:t.stages?=some (rows,top)) (k:Nat) (out:rows.length<k):
 selected t k=none:=by simp only [selected,ev,Option.bind_some,pick,beq_iff_eq,show k≠rows.length by omega,ite_false];exact List.getElem?_eq_none out.le
/-- 即便提供任意诚实的依类型认证器，也不能从缺层造出该层分解。 -/
theorem noLedgerOffStage {r:BlockRule.{u}} {dir:CoarseDirPolicy} {base:AltSeq P} (t:LevelTower r dir base)
 (k:Nat) (miss:selected t k=none)
 (cert:(xs:List (Seg P))→(marks:List Nat)→Option (StageLedger r k xs marks)):
 Decomposition.ofTowerStage? t k cert=none:=by
 unfold Decomposition.ofTowerStage?;split
 · rfl
 · rename_i rows top ev
   unfold selected at miss
   rw [ev] at miss
   change (if k==rows.length then some (top,[0]) else rows[k]?)=none at miss
   split
   · rfl
   · rename_i st marks got;rw [miss] at got;contradiction

/-- 指定窗口真的成枢且等于枢账上的对象；不把“任意几何窗”强制列入账。 -/
theorem actualWindow (xs:List (Seg P)) (z:Center P) (bound:z.stop≤xs.length) (exactCover:xs.extract z.start z.stop=z.cover):
 Center.window? xs z.start z.stop=some z:=by
 unfold Center.window?;rw [ite_eq_right (not_lt_of_ge bound),exactCover]
 rcases z with ⟨i,a,b,c,tail,seed,ext⟩
 simp only [Center.cover,seed,↓reduceDIte];rw [dite_eq_left ext]
theorem ledgerWindow (l:Decomposition P) (z:Center P) (hz:z∈l.ledger.centers):
 Center.window? l.steps z.start z.stop=some z:=by
 obtain ⟨bd,ok⟩:=l.ledger.actual _ hz;exact actualWindow l.steps z bd ok

/-- 由认证账本选择第 `idx` 个枢。外层空表示未取得分解，内层空表示该账中不存在该序号。 -/
def bookThird? (c:ExecConfig.{u}) (h:List (Bar P)) (depth:Nat)
 (cert:(xs:List (Seg P))→(marks:List Nat)→Option (StageLedger c.rule depth xs marks)) (idx:Nat) (d:Dir) (k:Nat):Option (Option Bool):=
 (execDecomposition? c h depth cert).map (fun l=>l.ledger.centers[idx]?.map (fun z=>execThirdAt z d l.steps k))

/-- 事件必须取自认证账本中的同一个对象、同一层实际段表。 -/
theorem bookThird_eq (c : ExecConfig.{u}) (h : List (Bar P)) (depth : Nat)
    (cert : (xs : List (Seg P)) → (marks : List Nat) → Option (StageLedger c.rule depth xs marks))
    (idx : Nat) (d : Dir) (k : Nat) :
    bookThird? c h depth cert idx d k =
      (execDecomposition? c h depth cert).map (fun l =>
        l.ledger.centers[idx]?.map (fun z => z.thirdAt d l.steps k)) := by
  simp only [bookThird?, execThirdAt_eq]

end Chan.Exec
