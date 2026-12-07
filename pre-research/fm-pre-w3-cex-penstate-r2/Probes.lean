module

public import Chan.Defs.Base.Pen

public section

namespace Chan.Proofs.PenStateMachine

open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order

variable {P : Type _} [LinearOrder P]


-- transition_from_up_forming_normalized rfl
theorem transition_from_up_forming_normalized_rfl (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by
  rfl
  done

-- transition_from_up_forming_normalized decide
theorem transition_from_up_forming_normalized_decide (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by
  decide
  done

-- transition_from_up_forming_normalized simp
theorem transition_from_up_forming_normalized_simp (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by
  simp
  done

-- transition_from_up_forming_normalized omega
theorem transition_from_up_forming_normalized_omega (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by
  omega
  done

-- transition_from_up_forming_normalized grind
theorem transition_from_up_forming_normalized_grind (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by
  grind
  done

-- transition_from_up_forming_normalized aesop
theorem transition_from_up_forming_normalized_aesop (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by
  aesop
  done

-- transition_from_down_forming_normalized rfl
theorem transition_from_down_forming_normalized_rfl (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by
  rfl
  done

-- transition_from_down_forming_normalized decide
theorem transition_from_down_forming_normalized_decide (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by
  decide
  done

-- transition_from_down_forming_normalized simp
theorem transition_from_down_forming_normalized_simp (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by
  simp
  done

-- transition_from_down_forming_normalized omega
theorem transition_from_down_forming_normalized_omega (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by
  omega
  done

-- transition_from_down_forming_normalized grind
theorem transition_from_down_forming_normalized_grind (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by
  grind
  done

-- transition_from_down_forming_normalized aesop
theorem transition_from_down_forming_normalized_aesop (r : PenRule) (tie : PenTiePolicy)
    (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .forming⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by
  aesop
  done

-- transition_from_up_extending_not_down_forming_normalized rfl
theorem transition_from_up_extending_not_down_forming_normalized_rfl (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by
  rfl
  done

-- transition_from_up_extending_not_down_forming_normalized decide
theorem transition_from_up_extending_not_down_forming_normalized_decide (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by
  decide
  done

-- transition_from_up_extending_not_down_forming_normalized simp
theorem transition_from_up_extending_not_down_forming_normalized_simp (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by
  simp
  done

-- transition_from_up_extending_not_down_forming_normalized omega
theorem transition_from_up_extending_not_down_forming_normalized_omega (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by
  omega
  done

-- transition_from_up_extending_not_down_forming_normalized grind
theorem transition_from_up_extending_not_down_forming_normalized_grind (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by
  grind
  done

-- transition_from_up_extending_not_down_forming_normalized aesop
theorem transition_from_up_extending_not_down_forming_normalized_aesop (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.up, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.down, .forming⟩ := by
  aesop
  done

-- transition_from_down_extending_not_up_forming_normalized rfl
theorem transition_from_down_extending_not_up_forming_normalized_rfl (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by
  rfl
  done

-- transition_from_down_extending_not_up_forming_normalized decide
theorem transition_from_down_extending_not_up_forming_normalized_decide (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by
  decide
  done

-- transition_from_down_extending_not_up_forming_normalized simp
theorem transition_from_down_extending_not_up_forming_normalized_simp (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by
  simp
  done

-- transition_from_down_extending_not_up_forming_normalized omega
theorem transition_from_down_extending_not_up_forming_normalized_omega (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by
  omega
  done

-- transition_from_down_extending_not_up_forming_normalized grind
theorem transition_from_down_extending_not_up_forming_normalized_grind (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by
  grind
  done

-- transition_from_down_extending_not_up_forming_normalized aesop
theorem transition_from_down_extending_not_up_forming_normalized_aesop (r : PenRule)
    (tie : PenTiePolicy) (bars : List (MergedBar P)) (b : MergedBar P)
    (hnorm : ∃ (policy : InitIncludePolicy) (raw : List (Bar P)),
      klineNormalize policy raw = bars ++ [b])
    {t : PenOnlineState} (hs : penOnlineState r bars tie = some ⟨.down, .extending⟩)
    (ht : penOnlineState r (bars ++ [b]) tie = some t) : t ≠ ⟨.up, .forming⟩ := by
  aesop
  done

end Chan.Proofs.PenStateMachine
