from pathlib import Path
p=Path(__file__).with_name('Fm21Witnesses.lean')
s=p.read_text()
a=s.index('private theorem confirmation_omitted_interface')
b=s.index('/-- 在两层',a)
s=s[:a]+'''open Chan.Proofs.InterfaceLaws in
private theorem confirmation_omitted_interface : InterfaceLaws confirmationOmitted := by
  apply interfaceLaws_of_clauses
  · exact sameLevel_contracts 1 _ (sameLevel_contracts 0 _ nocap_contracts)
  · exact sameLevel_seeded 1 _ (sameLevel_seeded 0 _ nocap_seeded)
  · intro A B _ _ k xs f past i j
    obtain ⟨hr,hc⟩ := sameLevel_orderInvariant 1 _
      (sameLevel_orderInvariant 0 _ nocap_orderInvariant) k xs f past i j
    exact ⟨hr, by simp only [confirmationOmitted, hc]⟩
  · intro A _ k xs past i j
    obtain ⟨hr,hc⟩ := sameLevel_mirrorInvariant 1 _
      (sameLevel_mirrorInvariant 0 _ nocap_mirrorInvariant) k xs past i j
    exact ⟨hr, by simp only [confirmationOmitted, hc]⟩
  · intro A _ k xs ys past i j h pre
    change ((k != 0) && exactTriples.confirmed k xs past i j) = true at h
    obtain ⟨hk,hc⟩ := Bool.and_eq_true.mp h
    obtain ⟨ha,hb,hr,hb',hc'⟩ := sameLevel_stable 1 _
      (sameLevel_stable 0 _ nocap_stable) k xs ys past i j hc pre
    exact ⟨ha,hb,hr,hb',by simp [confirmationOmitted, hk, hc']⟩

'''+s[b:]
p.write_text(s)
