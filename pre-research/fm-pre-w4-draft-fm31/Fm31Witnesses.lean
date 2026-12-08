module

public import Fm31Stmts

namespace ChanTest.FractalBasicsWitnesses

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path Chan.Defs.Alt
open Chan.Proofs.FractalBasics

@[expose] public section

def low : Bar (Fin 2) := ⟨0, 0, by decide⟩
def high : Bar (Fin 2) := ⟨1, 1, by decide⟩
def mlow : MergedBar (Fin 2) := MergedBar.singleton low 0
def mhigh : MergedBar (Fin 2) := MergedBar.singleton high 1
def topHistory : History (MergedBar (Fin 2)) := [mlow, mhigh, mlow]

def p0 : Bar (Fin 3) := ⟨0, 0, by decide⟩
def p1 : Bar (Fin 3) := ⟨1, 1, by decide⟩
def p2 : Bar (Fin 3) := ⟨2, 2, by decide⟩

abbrev allThreeFree (a b c : Bar (Fin 3)) : Prop :=
  ¬ hasInclusion a b ∧ ¬ hasInclusion b c ∧ ¬ hasInclusion a c

/-- 两两无包含的定义域中，四种返回值均可出现。 -/
theorem fm31_four_shapes_pairwise_examples :
    (allThreeFree p0 p1 p2 ∧ classifyTriple p0 p1 p2 = some .rising) ∧
    (allThreeFree p2 p1 p0 ∧ classifyTriple p2 p1 p0 = some .falling) ∧
    (allThreeFree p0 p2 p1 ∧ classifyTriple p0 p2 p1 = some .top) ∧
    (allThreeFree p2 p0 p1 ∧ classifyTriple p2 p0 p1 = some .bottom) := by
  decide +kernel

/-- 相邻两对均无包含，首尾却可互相包含，仍可分类为顶。 -/
theorem fm31_adjacent_not_pairwise :
    ¬ hasInclusion low high ∧ ¬ hasInclusion high low ∧ hasInclusion low low ∧
      classifyTriple low high low = some .top := by
  decide +kernel

def looseTop : LocalFractal (Fin 2) :=
  ⟨19, mlow, ⟨high, ⟨7, 7, by decide⟩, 88, 91⟩, mlow, .top, by decide⟩

def looseBottom : LocalFractal (Fin 2) :=
  ⟨21, mhigh, ⟨low, ⟨9, 9, by decide⟩, 55, 57⟩, mhigh, .bottom, by decide⟩

/-- 元数据不要求来自扫描；合法顶、底的极值价格仍在包络的对应端点。 -/
theorem fm31_loose_fractal_extreme_examples :
    looseTop.middle.source.last < looseTop.extremeAt ∧
    looseTop.range.lo ≤ looseTop.extreme ∧ looseTop.extreme = looseTop.range.hi ∧
    looseBottom.middle.source.last < looseBottom.extremeAt ∧
    looseBottom.extreme = looseBottom.range.lo ∧ looseBottom.extreme ≤ looseBottom.range.hi := by
  decide +kernel

/-- 在合并下标 1，截到该处时三类中心读数都没有，补一根后同一个顶出现。 -/
theorem fm31_merged_center_zero_counterexample :
    1 + 0 < topHistory.length ∧
    fm31MergedHasCenterAt (topHistory.take (1 + 0 + 1)) 1 = false ∧
    fm31MergedHasCenterAt topHistory 1 = true ∧
    fm31MergedKindAt (topHistory.take (1 + 0 + 1)) 1 = none ∧
    fm31MergedKindAt topHistory 1 = some .top ∧
    fm31MergedExtremeAt (topHistory.take (1 + 0 + 1)) 1 = none ∧
    fm31MergedExtremeAt topHistory 1 = some 1 := by
  decide +kernel

/-- 任意 k 下，合并序列的前 k+1 根没有分型，追加高、低各一根才出现首个。 -/
def lateMerged (k : Nat) : History (MergedBar (Fin 2)) :=
  List.replicate (k + 1) mlow ++ [mhigh, mlow]

/-- 任意 k 下，首 k+2 根原始 K 线同价归并，后两根才形成顶。 -/
def lateRaw (k : Nat) : History (Bar (Fin 2)) :=
  List.replicate (k + 2) low ++ [high, low]

end

private def topAt (i : Nat) : LocalFractal (Fin 2) :=
  ⟨i, mlow, mhigh, mlow, .top, by decide⟩

private theorem scan_skip_equal (i : Nat) (tail : List (MergedBar (Fin 2))) :
    scanFractalsFrom i (mlow :: mlow :: tail) = scanFractalsFrom (i+1) (mlow :: tail) :=
  match tail with
  | [] => by rfl
  | _ :: _ => by rfl

private theorem scan_repeated_low (i n : Nat) :
    scanFractalsFrom i (List.replicate n mlow) = [] :=
  match n with
  | 0 => by rfl
  | 1 => by rfl
  | n + 2 => by
    simpa only [List.replicate_succ, scan_skip_equal] using scan_repeated_low (i+1) (n+1)
termination_by n

private theorem scan_late_merged (i n : Nat) :
    scanFractalsFrom i (List.replicate (n + 1) mlow ++ [mhigh, mlow]) = [topAt (i + n)] :=
  match n with
  | 0 => by rfl
  | n + 1 => by
    simpa only [List.replicate_succ, List.cons_append, scan_skip_equal,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using scan_late_merged (i+1) n

private theorem lateMerged_take (k : Nat) :
    (lateMerged k).take (0 + k + 1) = List.replicate (k + 1) mlow := by
  simp [lateMerged]

private theorem repeat_low_hasInclusion (a : MergedBar (Fin 2)) (ha : a.range = low) :
    hasInclusion a.range low := by
  simp [ha, low, Bar.contains]

private theorem merge_low_range (dir : Dir) (a : MergedBar (Fin 2)) (ha : a.range = low) (i : Nat) :
    (mergePair dir a (MergedBar.singleton low i)).range = low :=
  match dir with
  | .up => by simp [mergePair, ha, MergedBar.singleton, low]
  | .down => by simp [mergePair, ha, MergedBar.singleton, low]

private theorem loop_repeated_low (dir : Dir) (n i : Nat) (a : MergedBar (Fin 2))
    (ha : a.range = low) (tail : List (Bar (Fin 2))) :
    ∃ b : MergedBar (Fin 2), b.range = low ∧
      klineNormalize.loop i dir [] a (List.replicate n low ++ tail) =
        klineNormalize.loop (i+n) dir [] b tail :=
  match n with
  | 0 => ⟨a, ha, by simp⟩
  | n+1 =>
    match loop_repeated_low dir n (i+1) (mergePair dir a (MergedBar.singleton low i))
        (merge_low_range dir a ha i) tail with
    | ⟨b, hb, hloop⟩ => ⟨b, hb, by
        simpa [List.replicate_succ, klineNormalize.loop, repeat_low_hasInclusion a ha,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hloop⟩

private theorem normalize_repeated_low (p : InitIncludePolicy) (k : Nat) :
    ∃ b : MergedBar (Fin 2), b.range = low ∧
      klineNormalize p (List.replicate (k+1) low) = [b] :=
  match loop_repeated_low p.initial k 1 mlow rfl [] with
  | ⟨b, hb, hloop⟩ => ⟨b, hb, by
      simpa [mlow, List.replicate_succ, klineNormalize, klineNormalize.loop] using hloop⟩

private theorem normalize_late_raw (p : InitIncludePolicy) (k : Nat) :
    ∃ b : MergedBar (Fin 2), b.range = low ∧
      klineNormalize p (lateRaw k) =
        [b, MergedBar.singleton high (k+2), MergedBar.singleton low (k+3)] :=
  match loop_repeated_low p.initial (k+1) 1 mlow rfl [high, low] with
  | ⟨b, hb, hloop⟩ => ⟨b, hb, by
      simpa [lateRaw, mlow, List.replicate_succ, klineNormalize, klineNormalize.loop,
        hb, MergedBar.singleton, hasInclusion, Bar.contains, low, high,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hloop⟩

private theorem rawTakeCenter (k : Nat) :
    (lateRaw k).take (1+k+1) = List.replicate (k+2) low := by
  simp [lateRaw, Nat.add_comm, Nat.add_left_comm]

private theorem rawTakeOutput (k : Nat) :
    (lateRaw k).take (0+k+1) = List.replicate (k+1) low := by
  simp [lateRaw, List.take_append, List.take_replicate]

private def rawTop (b : MergedBar (Fin 2)) (hb : b.range = low) (k : Nat) :
    LocalFractal (Fin 2) :=
  ⟨0, b, MergedBar.singleton high (k+2), MergedBar.singleton low (k+3), .top,
    by simp [hb, MergedBar.singleton, classifyTriple, low, high]⟩

private theorem scan_raw_triple (b : MergedBar (Fin 2)) (hb : b.range = low) (k : Nat) :
    scanLocalFractals [b, MergedBar.singleton high (k+2), MergedBar.singleton low (k+3)] =
      [rawTop b hb k] :=
  match b with
  | ⟨range, _, _, _⟩ =>
    match range, hb with
    | _, rfl => by rfl

private theorem scan_normalized_late (p : InitIncludePolicy) (k : Nat) :
    ∃ b hb, scanLocalFractals (klineNormalize p (lateRaw k)) = [rawTop b hb k] :=
  match normalize_late_raw p k with
  | ⟨b, hb, hnorm⟩ => ⟨b, hb, by simpa only [hnorm] using scan_raw_triple b hb k⟩

private theorem scan_normalized_repeated (p : InitIncludePolicy) (k : Nat) :
    scanLocalFractals (klineNormalize p (List.replicate (k+1) low)) = [] :=
  match normalize_repeated_low p k with
  | ⟨_, _, hnorm⟩ => by simp [hnorm, scanLocalFractals, scanFractalsFrom]

public section

/-- 对每个 k，同一个合法合并历史在输出序号 0 处给出缺项与有项，总数也不同。 -/
theorem fm31_merged_output_count_counterexamples (k : Nat) :
    0 + k < (lateMerged k).length ∧
    (fm31MergedOutputAt ((lateMerged k).take (0 + k + 1)) 0).isSome = false ∧
    (fm31MergedOutputAt (lateMerged k) 0).isSome = true ∧
    fm31MergedCount ((lateMerged k).take (0 + k + 1)) 0 = 0 ∧
    fm31MergedCount (lateMerged k) 0 = 1 := by
  simp only [lateMerged_take]
  simp [fm31MergedOutputAt, fm31MergedCount, scanLocalFractals,
    scan_repeated_low, lateMerged, scan_late_merged, Nat.add_assoc]

/-- 对每个 k 和每种初始方向，原始前缀在中心 1 和输出序号 0 的五种读数都与全历史不同。 -/
theorem fm31_raw_counterexamples (p : InitIncludePolicy) (k : Nat) :
    1 + k < (lateRaw k).length ∧ 0 + k < (lateRaw k).length ∧
    fm31RawHasCenterAt p ((lateRaw k).take (1 + k + 1)) 1 = false ∧
    fm31RawHasCenterAt p (lateRaw k) 1 = true ∧
    fm31RawKindAt p ((lateRaw k).take (1 + k + 1)) 1 = none ∧
    fm31RawKindAt p (lateRaw k) 1 = some .top ∧
    fm31RawExtremeAt p ((lateRaw k).take (1 + k + 1)) 1 = none ∧
    fm31RawExtremeAt p (lateRaw k) 1 = some 1 ∧
    (fm31RawOutputAt p ((lateRaw k).take (0 + k + 1)) 0).isSome = false ∧
    (fm31RawOutputAt p (lateRaw k) 0).isSome = true ∧
    fm31RawCount p ((lateRaw k).take (0 + k + 1)) 0 = 0 ∧
    fm31RawCount p (lateRaw k) 0 = 1 :=
  match scan_normalized_late p k with
  | ⟨b, hb, hfull⟩ => by
      simp only [rawTakeCenter, rawTakeOutput]
      simp [fm31RawHasCenterAt, fm31RawKindAt,
        fm31RawExtremeAt, fm31RawOutputAt, fm31RawCount, fm31MergedHasCenterAt,
        fm31MergedCenterAt, fm31MergedKindAt, fm31MergedExtremeAt, fm31MergedOutputAt,
        fm31MergedCount, scan_normalized_repeated p (k+1), scan_normalized_repeated,
        hfull, rawTop, LocalFractal.center, LocalFractal.extreme, MergedBar.singleton,
        high]
      simp [lateRaw, Nat.add_comm, Nat.add_left_comm]

def rewriteRaw : History (Bar (Fin 3)) := [p0, p2, p0]
def rewriteRawNext : History (Bar (Fin 3)) := rewriteRaw ++ [⟨0, 1, by decide⟩]

/-- 归并中的末右根可改写：已出现的顶的种类和极值不变，但整个输出对象变了。 -/
theorem fm31_raw_output_rewrites_while_projections_stay :
    ∀ p ∈ ([⟨.up⟩, ⟨.down⟩] : List InitIncludePolicy),
      fm31RawKindAt p rewriteRaw 1 = some .top ∧
      fm31RawKindAt p rewriteRawNext 1 = some .top ∧
      fm31RawExtremeAt p rewriteRaw 1 = some 2 ∧
      fm31RawExtremeAt p rewriteRawNext 1 = some 2 ∧
      fm31RawOutputAt p rewriteRaw 0 ≠ fm31RawOutputAt p rewriteRawNext 0 := by
  decide +kernel

end

end ChanTest.FractalBasicsWitnesses
