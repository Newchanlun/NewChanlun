import PenProof
import Chan.Defs.Base.Instance
import Chan.Defs.Level.Tower
import ChanLab.Proved.Tower.Evaluator
namespace Chan.Exec
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Base Chan.Defs.Order Chan.Defs.Path
universe u
variable {P:Type u} [LinearOrder P]
def ruleWinners (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) (p : List Nat) (i : Nat) : List Nat :=
  ((r.ends k xs p i).filter (fun q => r.preferred k xs p i q.1)).map Prod.fst

/-- 一层占优行走的燃料版：唯一占优时前进，否则停。结构递归，便于 `decide`。 -/
def ruleWalk (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) : Nat → List Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, past, i =>
    match ruleWinners r k xs past i with
    | [j] => j :: ruleWalk r k xs fuel (i :: past) j
    | _ => []

/-- 一层切点行（本层坐标，以 0 开头；燃料取段数加一）。 -/
def ruleRow (r : BlockRule.{u}) (k : Nat) (xs : List (Seg P)) : List Nat :=
  0 :: ruleWalk r k xs (xs.length + 1) [] 0


def execTowerFrom (r : BlockRule.{u}) (dir : CoarseDirPolicy) : Nat → Nat → Stage P → List (List Nat)
  | 0, _, _ => []
  | fuel + 1, k, s =>
    let row := ruleRow r k s.items
    if row.length < 2 then [] else
      let raw := row.map (fun j => s.raw.getD j 0)
      match s.ascend dir raw with
      | none => []
      | some (_, up) => raw :: execTowerFrom r dir fuel (k + 1) up

/-- 规范塔执行体：底层交替段列上的各层原始切点表。 -/
def execTower (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) : List (List Nat) :=
  execTowerFrom r dir (base.items.length + 1) 0 (Stage.bottom base)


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


end Chan.Exec
