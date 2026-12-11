module

public import ChanLab.Proved.Signal.NT16Forward.Clock
public import ChanLab.Proved.Signal.NT16Forward.Ledger

/-! # 从已见报价读正式三买：层切点、底段界与原报价各用自己的坐标。 -/

@[expose] public section
namespace ChanLab.Signal.NT16Price
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open NT17Reversal (rule coarseDir centerPolicy)
open NT16Forward (extract rawAt)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- 返回 (正深度，层内切点，底段右开界，左底段来源末拍)。原始时标从零开始。 -/
def hits (ps : List ℚ) : List (Nat × Nat × Nat × Nat) := Id.run do
  let b := extract ps
  let some w := canonicalTower? rule coarseDir b | return []
  return (List.range w.cuts.length).flatMap fun k =>
    let m := k + 1
    match Decomposition.ofTowerStage? w m (certifyStage centerPolicy rule m 0) with
    | none => []
    | some d => (List.range d.steps.length).filterMap fun j => do
        let c := j + 1
        guard (isThirdBuy d c)
        let some (i+1) := rawAt w m c | none
        let last ← b.items[i]?
        return (m,c,i+1,last.source.last)

def visible (ps : List ℚ) (p : Nat) : Bool :=
  decide (p < ps.length) && (hits ps).any (fun h => h.2.2.2 == p)

/-- 以原报价 p 的身份跨前缀寻找首读；允许先前在同一层切点读到另一个 p。 -/
def FirstRead (ps : List ℚ) (p : Nat) : Prop :=
  visible ps p = true ∧ ∀ n < ps.length, visible (ps.take n) p = false

-- 冻结原带的前 64 笔：每组九摆交替报终点、起点。后缀仍逐笔交给 extract。
def common : List ℚ :=
  let levels : List ℚ := [9,57/5,10,11,10,56/5,21/2,25/2]
  [9] ++ (levels.zip levels.tail).flatMap fun (a,b) =>
    (List.range 9).map fun i => if i % 2 = 0 then b else a

def calibration : List ℚ :=
  common ++ [58/5,25/2,58/5,25/2,58/5,25/2,58/5,25/2,58/5,13]

def counter : List ℚ :=
  common ++ [12,57/5,121/10,119/10,12,227/20,231/20,57/5,58/5,23/2]

def shortBlock : List ℚ :=
  common ++ [123/10,121/10,119/10,117/10,23/2,56/5,227/20,45/4,58/5,57/5,23/2]

theorem candidateRows :
    hits (counter.take 73) = [(1,8,68,69)] ∧ hits counter = [(1,8,71,72)] ∧
    hits (calibration.take 73) = [] ∧ hits calibration = [(1,8,72,72)] := by
  decide +kernel

theorem firstRead74 (ps : List ℚ) (h : ps = counter ∨ ps = calibration) : FirstRead ps 72 := by
  have len : ps.length = 74 := by rcases h with rfl|rfl <;> decide +kernel
  constructor
  · rcases h with rfl|rfl <;> decide +kernel
  · intro n hn
    by_cases early : n ≤ 72
    · have absent : ¬ 72 < (ps.take n).length := by simp only [List.length_take]; omega
      simp only [visible,decide_eq_false absent,Bool.false_and]
    · have eq : n = 73 := by omega
      subst n
      rcases h with rfl|rfl <;> decide +kernel

def book (ps : List ℚ) (depth : Nat) := decompAtDepth? centerPolicy rule coarseDir depth 0 (extract ps)
def row (s : Seg ℚ) := (s.dir,s.source.first,s.source.last,s.entry,s.exit)
def flags (ps : List ℚ) :=
  let b := extract ps
  (canonicalTower? rule coarseDir b).bind fun w => w.cuts.head?.map fun cs =>
    (cs.zip cs.tail).zipIdx.map fun ((a,e),i) => rule.confirmed 0 b.items (cs.take i).reverse a e

/-- 两本真账共用整颗最近枢与进出价。反例的窗底在 t=69，不是回试出口 t=72。 -/
theorem samePointBooks :
    ∃ d g, book counter 1 = some d ∧ book calibration 1 = some g ∧
      isThirdBuy d 8 = true ∧ isThirdBuy g 8 = true ∧
      d.recent d.origin 8 = g.recent g.origin 8 ∧
      (d.recent d.origin 8).map (fun z => (z.start,z.stop,z.core.lo,z.core.hi)) = some (0,7,10,11) ∧
      d.steps[6]?.map row = some (.up,54,63,21/2,25/2) ∧ d.steps[6]? = g.steps[6]? ∧
      d.steps[7]?.map row = some (.down,63,72,25/2,58/5) ∧ d.steps[7]?.map row = g.steps[7]?.map row ∧
      (counter.extract 63 73).min? = some (227/20) ∧ counter[69]? = some (227/20) ∧
      (calibration.extract 63 73).min? = some (58/5) := by
  refine ⟨(book counter 1).get (by decide +kernel),(book calibration 1).get (by decide +kernel),(Option.some_get _).symm,(Option.some_get _).symm,?_⟩
  decide +kernel

/-- 八块均经规则确认。最后已封底段在两带方向相反；下行的第 74 笔封住反例末上段。 -/
theorem confirmed74 :
    flags counter = some (List.replicate 8 true) ∧ flags calibration = some (List.replicate 8 true) ∧
    (extract counter).items.getLast?.map row = some (.up,71,72,57/5,58/5) ∧
    (extract calibration).items.getLast?.map row = some (.down,71,72,25/2,58/5) ∧
    (extract counter).items.length = 71 ∧
    earlyTimingPullback (extract counter).items 63 71 = true ∧
    rule.rank 0 (extract counter).items [54,45,36,27,18,9,0] 63 71 = some 2 := by
  decide +kernel

end ChanLab.Signal.NT16Price
