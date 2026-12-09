module

public import Chan.Proofs.SegmentBasics

/-!
# FM-33（#2696）反例先行核验工位补充的内核见证

全部输入均为手给的具体笔表或点价列（由 `ChanTest.SegmentBasicsWitnesses` 的构造辅助生成），
只说明名字与文档串所称的具体实例，不推出一般陈述。
-/

@[expose] public section

namespace ChanTest.SegmentBasicsCex

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBridge Chan.Proofs.SegmentBasics ChanTest.SegmentBasicsWitnesses

/-- 手给的 7 笔共端链（顶点 `3, 3, 3, 2, 3, 2, 2, 2`，首笔向下，含零长笔），满足共端与双向几何。 -/
def zeroLenPens : List (Pen Int) := pensFromVertsInt .down [3, 3, 3, 2, 3, 2, 2, 2]

/-- 第 5b 项非主陈述的反例：在 `zeroLenPens` 上，配置 `⟨.anyThreePens, .eachTurningPoint⟩`
输出的末段已确认（`endedBy.isSome = true`），却没有后继段，故草稿
`fm33_segmentTrace_nonmain_confirmed_iff_has_successor` 的正向在末段下标处不成立。
主配置在同一输入上末段未确认。 -/
theorem cex_5b_nonmain_last_confirmed :
    zeroLenPens.IsChain penLinks ∧
    (∀ d', penGeometry d' zeroLenPens) ∧
    ((segmentTrace ⟨.anyThreePens, .eachTurningPoint⟩ zeroLenPens 0).getLast?.map
      (·.endedBy.isSome)) = some true ∧
    ((segmentTrace ⟨.anyThreePens, .extremeVertex⟩ zeroLenPens 0).getLast?.map
      (·.endedBy.isSome)) = some true ∧
    ((segmentTrace .main zeroLenPens 0).getLast?.map (·.endedBy.isSome)) ≠ some true := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · show zeroLenPens.IsChain (fun p q => p.stop.pivot = q.start.pivot)
    decide +kernel
  · intro d'
    unfold penGeometry penFits penNear penFar
    cases d' <;> decide +kernel

/-- 手给的有限格（价位 `0..7`）第二种情况未决顶点表：前段 `0 → 2 → 1 → 7`，
后侧 `7 → 3 → 7 → 1` 起每四笔重复 `5 → 3 → 7 → 1`。 -/
def latticeVerts (j : Nat) : List Int :=
  [0, 2, 1, 7, 3] ++ (List.replicate j [7, 1, 5, 3]).flatten ++ [7, 1]

/-- 有限格上第二种情况未决而第二特征标准栈不受 `2M - 1` 约束的实例（`j = 1, 4, 8`）：
全部笔端价落在 `[0, 7]`、分界有特征缺口、后侧无笔越过 `tip = 7`、四种配置 `segmentBreak` 均为 `none`，
第二特征标准栈长度依次为 3、9、17（`M = 7` 时 `2M - 1 = 13`）。栈内含底分型，首特征列始终未成转折。 -/
theorem cex_item3_lattice_pending_stack_grows :
    let ok (j n : Nat) :=
      let ps := pensFromVertsInt .up (latticeVerts j)
      let before := ps.take 3
      let after := ps.drop 3
      (ps.all fun p => decide ((0 : Int) ≤ p.range.lo ∧ p.range.hi ≤ 7)) &&
      (match (stdFeatureSeq .up (featureSeq .up before)).getLast?, after with
       | some l, f :: rest =>
         decide (hasFeatureGap l ⟨f.range, ⟨3, 3, Nat.le_refl _⟩⟩) &&
         rest.all (fun p => !advances .up f.start.pivot.extreme p.stop.pivot.extreme)
       | _, _ => false) &&
      allCfgs.all (fun cfg => segmentBreak cfg .up before after == none) &&
      ((fm33Case2SecondStack .up after).length == n)
    ok 1 3 = true ∧ ok 4 9 = true ∧ ok 8 17 = true := by
  decide +kernel

/-- 第 7 项序号与总数读数在 `k = 0` 处的平凡否证：在 `compactConfirmedRaw27`（无删撤）上，
`take 1` 时读数为 0 或 `none`，整列为 1 或 `some`，仅凭「读数起初不存在、计数只增」即违反延迟 0。 -/
theorem cex_item7_ordinal_and_count_artifacts :
    let m := mkMergedPtsInt compactConfirmedRaw27
    let rw := mkRawPtsInt compactConfirmedRaw27
    fm33MergedConfirmedCount .main oldPenRule .preferEarlier 0 (m.take (0 + 0 + 1)) 0 = 0 ∧
    fm33MergedConfirmedCount .main oldPenRule .preferEarlier 0 m 0 = 1 ∧
    (fm33MergedConfirmedNth .main oldPenRule .preferEarlier 0 (m.take (0 + 0 + 1)) 0).isNone = true ∧
    (fm33MergedConfirmedNth .main oldPenRule .preferEarlier 0 m 0).isSome = true ∧
    (fm33RawBaseSegAt ⟨.up⟩ oldPenRule 0 .main (rw.take (0 + 0 + 1)) 0).isNone = true ∧
    (fm33RawBaseSegAt ⟨.up⟩ oldPenRule 0 .main rw 0).isSome = true := by
  decide +kernel

/-- 手给的严格合法笔链：向上段 `0 → 2 → 1 → 4` 后，无缺口候选 `4 → 2` 在 `2 ↔ 4` 之间并列往返 `j` 轮，
最后 `4 → 1` 跌破 `base = 2` 才确认。 -/
def latencyVerts (j : Nat) : List Int := [0, 2, 1, 4] ++ (List.replicate j [2, 4]).flatten ++ [2, 4, 1]

/-- 以段终点笔下标为轴的已确认读数（建议追加的 `fm33PenConfirmedEndingAt`）在合法笔链上的确认等待：
终点下标为 3 的首段，在 `j = 0, 1, 3, 6` 时分别直到前缀长 6、8、12、18 才出现；累积确认时钟依次为 5、7、11、17。 -/
theorem cex_item7_end_indexed_latency :
    let readEnd (h : List (Pen Int)) := ((segmentTrace .main h 0).filter fun s =>
      s.endedBy.isSome && s.firstPen + 3 + s.more.length == 3).length
    let ok (j : Nat) :=
      let ps := pensFromVertsInt .up (latencyVerts j)
      (ps.all fun p => decide (p.range.lo < p.range.hi)) &&
      readEnd (ps.take (ps.length - 1)) == 0 && readEnd ps == 1 &&
      ((fm33ConfirmedWithClock ps 0).map Prod.snd == [ps.length - 1])
    ok 0 = true ∧ ok 1 = true ∧ ok 3 = true ∧ ok 6 = true := by
  decide +kernel

/-- 第 4a 项周期族的补充读数：同一 8 周期波上，同向起点差 4 的一对（`0` 与 `4`）在切点 15 相遇并此后重合，
差 2 或 6 的一对（`0` 与 `2`、`0` 与 `6`）从不相遇。 -/
theorem cex_item4a_other_start_pairs :
    let ps := pensFromVertsInt .up ((List.replicate 8 [0, 1, 0, 2, 1, 2]).flatten ++ [0])
    let cuts (st : Nat) := ((segmentTrace .main ps st).filter fun s => s.endedBy.isSome).map
      fun s => s.firstPen + 3 + s.more.length
    ((cuts 0).filter (· ≥ 15) == (cuts 4).filter (· ≥ 15)) &&
    (cuts 4).contains 15 && (cuts 0).contains 15 &&
    (cuts 0).all (fun c => !(cuts 2).contains c) &&
    (cuts 0).all (fun c => !(cuts 6).contains c) = true := by
  decide +kernel

end ChanTest.SegmentBasicsCex
