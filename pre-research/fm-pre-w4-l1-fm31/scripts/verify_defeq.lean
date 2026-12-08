import Chan.Proofs.FractalBasics

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path Chan.Proofs.FractalBasics

section VerifySignatures
variable {P : Type*} [LinearOrder P]

example : ∀ (a b c : Bar P) (kind : TripleKind),
    classifyTriple a b c = some kind ↔ tripleShape a b c kind :=
  fm31_classifyTriple_eq_some_iff_shape

example : ∀ (a b c : Bar P), ¬ hasInclusion a b → ¬ hasInclusion b c →
    ∃ kind, tripleShape a b c kind ∧
      ∀ other, tripleShape a b c other → other = kind :=
  fm31_classifyTriple_adjacent_unique_shape

example : ∀ (f : LocalFractal P),
    f.range.lo ≤ f.extreme ∧ f.extreme ≤ f.range.hi :=
  fm31_localFractal_extreme_in_range

example : DelayedCausal (fm31MergedHasCenterAt (P := P)) 1 :=
  fm31_merged_hasCenter_causal_one

example : DelayedCausal (fm31MergedKindAt (P := P)) 1 :=
  fm31_merged_kind_causal_one

example : DelayedCausal (fm31MergedExtremeAt (P := P)) 1 :=
  fm31_merged_extreme_causal_one

example : ∀ (xs ys : History (MergedBar P)) (j : Nat) (f : LocalFractal P),
    (scanLocalFractals xs)[j]? = some f →
    (scanLocalFractals (xs ++ ys))[j]? = some f :=
  fm31_merged_output_append

example : DelayedCausal (fm31MergedCountUpTo (P := P)) 1 :=
  fm31_merged_countUpTo_causal_one

example : ∀ (p : InitIncludePolicy),
    DelayedCausal (fm31RawSettledHasCenterAtEnd (P := P) p) 1 :=
  fm31_raw_settled_hasCenter_causal_one

example : ∀ (p : InitIncludePolicy),
    DelayedCausal (fm31RawSettledKindAtEnd (P := P) p) 1 :=
  fm31_raw_settled_kind_causal_one

example : ∀ (p : InitIncludePolicy),
    DelayedCausal (fm31RawSettledExtremeAtEnd (P := P) p) 1 :=
  fm31_raw_settled_extreme_causal_one

example [Nontrivial P] : ∀ (p : InitIncludePolicy) (k : Nat),
    ¬ DelayedCausal (fm31RawOutputAt (P := P) p) k :=
  fm31_raw_output_unbounded

example : ∀ (p : InitIncludePolicy),
    DelayedCausal (fm31RawSettledCountUpToEnd (P := P) p) 1 :=
  fm31_raw_settled_countUpToEnd_causal_one

example : DelayedCausal (fm31MergedCenterAt (P := P)) 1 :=
  fm31_merged_center_causal_one

example : ∀ (xs ys : History (MergedBar P)),
    scanLocalFractals xs <+: scanLocalFractals (xs ++ ys) :=
  fm31_merged_scan_append_prefix

example : ∀ (p : InitIncludePolicy),
    DelayedCausal (fm31RawSettledFractalAtRightEnd (P := P) p) 1 :=
  fm31_raw_settled_fractal_at_rightEnd_causal_one

example : ∀ (p : InitIncludePolicy) (xs ys : History (Bar P)),
    scanLocalFractals (klineNormalize p xs).dropLast <+:
      scanLocalFractals (klineNormalize p (xs ++ ys)).dropLast :=
  fm31_raw_settled_scan_append_prefix

example : ∀ (f : LocalFractal P),
    f.extreme = (match f.kind with | .top => f.range.hi | .bottom => f.range.lo) :=
  fm31_localFractal_extreme_eq_endpoint

end VerifySignatures
