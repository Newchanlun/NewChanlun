module

public import ChanLab.Proved.Base.QuietPrefix.Replay
public import ChanLab.Proved.Base.QuietPrefix.Graph
public import ChanLab.Proved.Base.QuietPrefix.Witness

/-! 从真实已封前驱核验三档入口。S₁₆ 的取早与取晚分别有五类和一类后继。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual.QuietPrefix
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Path
open Fold Guard MixedEntry

abbrev history := MixedEntry.seed 16

theorem priceTransfer {P : Type} [LinearOrder P] (f : OrderEmb (Fin 3) P)
    {p tie h width budget q} (ok : transfer p tie h width budget = some q) (u : List RawBar) :
    emptyAt p tie ((h ++ u).map (mapBarEmb f)) = out (u.foldl next q) := by
  rw [emptyAt_map, transferOK ok]

/-- 特定历史以互不包含的点 2、点 1 开始；无论原先指定上还是下，此后整条规范线相同。 -/
theorem normalize16 (p : InitIncludePolicy) (u : List RawBar) :
    klineNormalize p (history ++ u) = klineNormalize ⟨.up⟩ (history ++ u) := by
  have s : history = point 2 :: point 1 :: history.drop 2 := by decide +kernel
  have non : ¬hasInclusion (point 2) (point 1) := by decide
  rw [s]; simp only [List.cons_append,klineNormalize,klineNormalize.loop,MergedBar.singleton,non,ite_false]

theorem read16 (p : InitIncludePolicy) (u : List RawBar) :
    emptyAt p .preferEarlier (history ++ u) = out (u.foldl next .one) ∧
    emptyAt p .preferLater (history ++ u) = false := by
  have early : transfer ⟨.up⟩ .preferEarlier history 3 6 = some .one := by decide +kernel
  have late : transfer ⟨.up⟩ .preferLater history 3 6 = some .live := by decide +kernel
  simp only [emptyAt, TernaryResidual.rows, normalize16 p]
  exact ⟨transferOK early u,(transferOK late u).trans (liveLaw u)⟩

/-- 固定同一个初向，比较所有共同原始后缀。取早恰分五类，五个代表见 phaseReads。 -/
theorem exactEarlier (p : InitIncludePolicy) (x y : List RawBar) :
    (∀ u, emptyAt p .preferEarlier ((history ++ x) ++ u) = emptyAt p .preferEarlier ((history ++ y) ++ u)) ↔
    x.foldl next .one = y.foldl next .one := by
  simp only [List.append_assoc, (read16 p _).1, List.foldl_append]
  exact futureEq _ _

theorem phaseReads (p : InitIncludePolicy) (q : Q) (u : List RawBar) :
    emptyAt p .preferEarlier ((history ++ representatives q) ++ u) = out (u.foldl next q) := by
  rw [List.append_assoc, (read16 p _).1, List.foldl_append, realized]

-- 局部脚本成功后才重放；六步中的尾在本次未来固定，不要求不同未来共享同一尾。
def triple := (Anchor.anchor (base ⟨.up⟩ history)).take 3
def stages := (script .preferLater (stableBars ⟨.up⟩ history) triple 6).getD []

theorem sixRepairs (u : List RawBar) (quiet : out (u.foldl next .one) = true) :
    let bs := klineNormalize ⟨.up⟩ (history ++ u)
    ∃ x t, nativeSteps .preferLater bs (Anchor.anchor (stack oldPenRule bs)) 6 =
      some (stages.map (· ++ x :: t)) := by
  have cert : accept ⟨.up⟩ .preferEarlier history 3 6 .wait = true := by decide +kernel
  apply replayRegion (acceptOK cert).deep (show membersB triple (base ⟨.up⟩ history) = true by decide +kernel)
    (show script .preferLater (stableBars ⟨.up⟩ history) triple 6 = some stages by decide +kernel) u
  simpa only [stateAt,show encode (startAt ⟨.up⟩ history) = .one from by decide +kernel] using quiet

def lowSuffix (n : Nat) := Cycle.repeatWord [point 0,point 1] n

/-- 键的计数可达 2n；这一整族取晚时对所有原始未来都在同一个非空类。 -/
theorem quietCount (n : Nat) :
    out (stateAt ⟨.up⟩ history (lowSuffix n)) = true ∧
    (Graph.field (Graph.postOf ⟨.up⟩ history (lowSuffix n))).count = 2*n ∧
    ∀ z : List RawBar, emptyAt ⟨.up⟩ .preferLater ((history ++ lowSuffix n) ++ z) = false := by
  let s := fun n => Cycle.stream ⟨.up⟩ (history ++ lowSuffix n)
  have inv (k : Nat) : (s k).pending.map MergedBar.range = some (point 1) ∧
      (s k).doneRev.length = 39+2*k ∧ stateAt ⟨.up⟩ history (lowSuffix k) = .one := by
    induction k with
    | zero => decide +kernel
    | succ k ih =>
      have st : s (k+1) = ((s k).step (point 0)).step (point 1) := by
        simp only [s,lowSuffix,Cycle.repeatWord,Cycle.stream,List.foldl_append,List.foldl_cons,List.foldl_nil]
      obtain ⟨a,pa,ra⟩ := Option.map_eq_some_iff.mp ih.1
      have nc : ¬hasInclusion (point 1) (point 0) := by decide
      have cn : ¬hasInclusion (point 0) (point 1) := by decide
      have phase : stateAt ⟨.up⟩ history (lowSuffix (k+1)) = .one := by
        rw [show lowSuffix (k+1) = lowSuffix k ++ [point 0,point 1] from rfl,stateAt,List.foldl_append]
        change ([point 0,point 1] : List RawBar).foldl next (stateAt ⟨.up⟩ history (lowSuffix k)) = .one
        rw [ih.2.2]; rfl
      refine ⟨?_,?_,phase⟩
      · simp [st,ScanCore.KlineState.step,pa,ra,nc,cn,MergedBar.singleton]
      · simp [st,ScanCore.KlineState.step,pa,ra,nc,cn,MergedBar.singleton,ih.2.1]; omega
  obtain ⟨pend,len,q⟩ := inv n
  obtain ⟨a,pa,_⟩ := Option.map_eq_some_iff.mp pend
  have full : (norm ⟨.up⟩ (history ++ lowSuffix n)).length = 39+2*n+1 := by
    have view : (s n).read = norm ⟨.up⟩ (history ++ lowSuffix n) := Cycle.stream_read _ _
    rw [←view]; simp [ScanCore.KlineState.read,pa,len]
  refine ⟨by rw [q];rfl,?_,fun z => by rw [List.append_assoc];exact (read16 _ _).2⟩
  simp only [Graph.field,Graph.postOf,List.length_dropLast,List.length_drop,full,
    show (stableBars ⟨.up⟩ history).length=39 by decide +kernel]; omega

end ChanLab.Base.TernaryResidual.QuietPrefix
