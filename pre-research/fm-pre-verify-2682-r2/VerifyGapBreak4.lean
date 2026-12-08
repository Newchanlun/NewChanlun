import ChanTest.SameLevelNoCapWitnesses

open Chan.Defs.Alt ChanTest.SameLevelNoCapWitnesses

private structure SegView where
  dir : Dir
  lo : Nat
  hi : Nat
  entry : Nat
  exit : Nat
  zigStart : Nat
  zigEnd : Nat
  priceDir : Option Dir
  deriving DecidableEq

private def segView (s : Seg Nat) : SegView :=
  ⟨s.dir, s.range.lo, s.range.hi, s.entry, s.exit, s.zigStart, s.zigEnd, s.priceDir?⟩

private def checkSeg34 (s2 s3 : Seg Nat) : Prop :=
  s3.dir = .down ∧
  s3.priceDir? = some .down ∧
  s3.range.lo = 25 ∧ s3.range.hi = 35 ∧
  20 < s3.range.lo ∧
  s3.entry = 35 ∧ s3.exit = 25 ∧
  s3.zigStart = 35 ∧ s3.zigEnd = 25 ∧
  s2.exit = 20 ∧ s2.zigEnd = 20 ∧
  s2.exit < s3.entry ∧ s2.exit < s3.range.lo ∧
  s2.zigEnd < s3.zigStart ∧ s2.zigEnd ≠ s3.zigStart

private instance (s2 s3 : Seg Nat) : Decidable (checkSeg34 s2 s3) := by
  unfold checkSeg34
  infer_instance

theorem verify_gapBreak4Base_len_and_views :
    gapBreak4Base.items.length = 4 ∧
    gapBreak4Base.items.map segView =
      [ ⟨.up, 10, 20, 10, 20, 10, 20, some .up⟩,
        ⟨.down, 10, 20, 20, 10, 20, 10, some .down⟩,
        ⟨.up, 10, 20, 10, 20, 10, 20, some .up⟩,
        ⟨.down, 25, 35, 35, 25, 35, 25, some .down⟩ ] := by
  decide +kernel

theorem verify_gapBreak4Base_adjacent_and_nonjoined :
    (gapBreak4Base.items.zip gapBreak4Base.items.tail).map
      (fun p => (p.1.exit, p.2.entry, p.1.zigEnd, p.2.zigStart, p.1.zigEnd == p.2.zigStart)) =
      [ (20, 20, 20, 20, true),
        (10, 10, 10, 10, true),
        (20, 35, 20, 35, false) ] ∧
    ¬ (∀ p ∈ gapBreak4Base.items.zip gapBreak4Base.items.tail, p.1.zigEnd = p.2.zigStart) := by
  decide +kernel

theorem verify_gapBreak4Base_seg3_seg4_clauses :
    ∃ s2 ∈ gapBreak4Base.items[2]?, ∃ s3 ∈ gapBreak4Base.items[3]?, checkSeg34 s2 s3 := by
  decide +kernel

theorem verify_gapBreak4Base_first3_below_seg4 :
    (gapBreak4Base.items.take 3).all (fun s => s.range.lo == 10 && s.range.hi == 20) = true ∧
    (∀ s ∈ gapBreak4Base.items.take 3, ∀ s3 ∈ gapBreak4Base.items[3]?, s.range.hi < s3.range.lo) := by
  decide +kernel

#print axioms verify_gapBreak4Base_len_and_views
#print axioms verify_gapBreak4Base_adjacent_and_nonjoined
#print axioms verify_gapBreak4Base_seg3_seg4_clauses
#print axioms verify_gapBreak4Base_first3_below_seg4
