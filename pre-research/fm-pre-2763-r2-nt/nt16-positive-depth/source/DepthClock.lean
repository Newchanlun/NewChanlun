import Reachable
import RawFund
import SignalChecks

open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal
open Chan.Defs.Center Fund7a
namespace NT16Depth
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4096

def ticks (ps : List ℚ) : List (Tick ℚ) :=
  ps.zipIdx.map fun (q,i) => ⟨i,q⟩

theorem clockOK (ps : List ℚ) : RawCover.Increasing (ticks ps) := by
  rw [RawCover.Increasing,List.isChain_iff_getElem]
  intro i hi
  simp [ticks, List.getElem_zipIdx]

/-- 每个前缀的报价都从下标 0 连续编号。这里的 base 与全量 tickBase 去活动尾相等。 -/
theorem sameBase (ps : List ℚ) :
    RawCover.closedBase (ticks ps) (clockOK ps) = base ps := by
  simp [RawCover.closedBase,tickBase,base,ticks,samples,List.map_map,Function.comp_def]

def calibration : List ℚ := Fund7c.live .clear
/-- 共享已审样本至 t=63。t=64 的 12 是同向段内部的一笔，不是另一个底段切点。 -/
def counter : List ℚ := pre 64 ++ [12,57/5,121/10,119/10,12,227/20,231/20,57/5,58/5,23/2]

/-- (深度, 层切点, 实际 stage.raw 的底段边界, 该边界左底段的真实来源末拍)。 -/
abbrev Hit := Nat × Nat × Nat × Nat
def hits (ps : List ℚ) : List Hit :=
  let t := (tower ps).val
  (List.range t.cuts.length).flatMap fun k =>
    let depth := k + 1
    match read depth ps with
    | none => []
    | some d => (List.range d.steps.length).filterMap fun j => do
        let c := j+1
        guard (isThirdBuy d c)
        let raw ← T2763.rawAt t depth c
        let last ← (base ps).items[raw-1]?
        return (depth,c,raw,last.source.last)
/-- 必须是此时已经有实价的那个点；查全部实际正层和其中全部回试段。 -/
def visible (ps : List ℚ) (p : Nat) : Bool :=
  decide (p < ps.length) && (hits ps).any (fun h => h.2.2.2 == p)

def earlier (ps : List ℚ) (p n : Nat) := visible (ps.take n) p

theorem timestamps :
    calibration.length = 74 ∧ counter.length = 74 ∧
    calibration.take 64 = counter.take 64 ∧
    ([63,64,65,66,67,68,69,70,71,72,73].map (fun i => counter[i]?)) =
      ([25/2,12,57/5,121/10,119/10,12,227/20,231/20,57/5,58/5,23/2] : List ℚ).map some ∧
    calibration[72]? = some (58/5) ∧ calibration[73]? = some 13 ∧
    (∀ q ∈ counter, 0 < q) := by decide +kernel

theorem candidateRows :
    hits calibration = [(1,8,72,72)] ∧ hits counter = [(1,8,71,72)] ∧
    hits (calibration.take 73) = [] ∧ hits (counter.take 73) = [(1,8,68,69)] := by
  decide +kernel

theorem firstRead (ps : List ℚ) (hp : ps = calibration ∨ ps = counter) :
    earlier ps 72 74 = true ∧ ∀ n < 74, earlier ps 72 n = false := by
  constructor
  · rcases hp with rfl|rfl <;> decide +kernel
  · intro n hn
    by_cases before : n ≤ 72
    · have short : ¬ 72 < (ps.take n).length := by simp only [List.length_take]; omega
      simp only [earlier,visible,decide_eq_false short,Bool.false_and]
    · have eq : n = 73 := by omega
      subst n
      rcases hp with rfl|rfl <;> decide +kernel

theorem hasBook : (read 1 counter).isSome := by decide +kernel
def book := (read 1 counter).get hasBook
theorem inFund : Fund7c.InScope counter (base counter) 1 (tower counter) book := by
  constructor
  · exact timestamps.2.2.2.2.2.2
  · decide +kernel
  · decide
  · exact (Option.some_get hasBook).symm
  · decide +kernel
  · decide +kernel
  · decide +kernel

def spanRow (s : Seg ℚ) := (s.dir,s.source.first,s.source.last,s.entry,s.exit)
def closing (ps : List ℚ) (i : Nat) := ((base ps).items[i]?).map spanRow
theorem samePointBooks :
    book.depth = 1 ∧ book.origin = 0 ∧
    isThirdBuy book 8 = true ∧ isThirdBuy (Fund7c.run .clear) 8 = true ∧
    centerAt book 8 = centerAt (Fund7c.run .clear) 8 ∧
    (centerAt book 8).map zinfo = some (0,7,10,11) ∧
    Fund7c.backRow book 7 = some (.up,54,63,21/2,25/2,21/2,25/2) ∧
    Fund7c.backRow book 8 = some (.down,63,72,25/2,58/5,227/20,25/2) ∧
    (book.prices? 7) = some (25/2,58/5) ∧
    Fund7c.backRow (Fund7c.run .clear) 8 = some (.down,63,72,25/2,58/5,58/5,25/2) ∧
    phaseAt book 6 = some .oscillation ∧ phaseAt book 8 = some .departure ∧
    closing counter 70 = some (.up,71,72,57/5,58/5) ∧
    closing calibration 71 = some (.down,71,72,25/2,58/5) := by decide +kernel

def flags (ps : List ℚ) : List Bool :=
  let row := (tower ps).val.cuts.headD []
  (row.zip row.tail).zipIdx.map fun ((a,b),i) =>
    rule.confirmed 0 (base ps).items (row.take i).reverse a b

theorem confirmedBlock :
    ((tower counter).val.cuts.head?) = some [0,9,18,27,36,45,54,63,71] ∧
    (base counter).items.length = 71 ∧
    (tickBase.build ⟨ticks counter,clockOK counter⟩).seq.items.getLast?.map spanRow =
      some (.down,72,73,58/5,23/2) ∧
    ((base counter).items.drop 63).map spanRow = [
      (.down,63,65,25/2,57/5),(.up,65,66,57/5,121/10),
      (.down,66,67,121/10,119/10),(.up,67,68,119/10,12),
      (.down,68,69,12,227/20),(.up,69,70,227/20,231/20),
      (.down,70,71,231/20,57/5),(.up,71,72,57/5,58/5)] ∧
    flags counter = List.replicate 8 true ∧ flags calibration = List.replicate 8 true ∧
    earlyTimingPullback (base counter).items 63 71 = true ∧
    rule.rank 0 (base counter).items [54,45,36,27,18,9,0] 63 71 = some 2 := by
  decide +kernel

/-- 实际消费逐笔极值引理：11.35 是全窗真最低，不是几何出口 11.6。 -/
theorem windowLow :
    IsLeast {q | RawCover.Seen (ticks counter) ⟨63,72,by decide⟩ q} (227/20) := by
  let t : LocalCanonicalDecomp rule .firstSegment
      (RawCover.closedBase (ticks counter) (clockOK counter)) :=
    (sameBase counter).symm ▸ tower counter
  have readback : Decomposition.ofTowerStage? t.val 1 (certify 1) = some book := by
    unfold t
    generalize_proofs h
    cases h
    exact (Option.some_get hasBook).symm
  let s := book.steps[7]'(by decide +kernel)
  have hm : s ∈ book.steps := List.mem_iff_getElem.mpr ⟨7,by decide +kernel,by rfl⟩
  have ex := (RawCover.allLevelExtrema (clockOK counter) t.val 1 _ readback hm).1
  have span : s.source = ⟨63,72,by decide⟩ := by decide +kernel
  have price : s.range.lo = 227/20 := by decide +kernel
  rwa [span,price] at ex

/-- CSV 提供全部原笔；两个整数报价列均以 1/20 为单位，序列与证书输入逐点相等。 -/
def rawCSV : String :=
  let lines := (calibration.zip counter).zipIdx.map fun ((a,b),i) =>
    s!"{i},{(20*a).num},{(20*b).num}"
  "index,calibration_x20,counter_x20\n" ++ String.intercalate "\n" lines ++ "\n"

theorem csvExact :
    rawCSV = (include_str "quotes.csv") ∧ ((calibration ++ counter).all (fun q => (20*q).den == 1)) = true := by
  decide +kernel

#print axioms csvExact
#print axioms sameBase
#print axioms candidateRows
#print axioms firstRead
#print axioms inFund
#print axioms samePointBooks
#print axioms confirmedBlock
#print axioms windowLow
end
end NT16Depth
