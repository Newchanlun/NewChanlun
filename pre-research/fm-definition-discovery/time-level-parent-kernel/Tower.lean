import Bridge
namespace KernelBridge
open Cross Reach Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower
private theorem raw_of_ascend {s v : Stage Q} {raw local_ : List Nat}
    (h : s.ascend .firstSegment raw = some (local_,v)) : v.raw=raw := by
  unfold Stage.ascend at h
  split at h
  · contradiction
  · let loc := raw.map (fun j => s.raw.idxOf j)
    let bs := (loc.zip loc.tail).mapM (fun p => BlockRule.coarsen s.items p.1 p.2 .firstSegment)
    change (bs.bind (fun blocks => some (loc,(⟨blocks,raw⟩ : Stage Q)))) = some (local_,v) at h
    cases hm : bs with
    | none => rw [hm] at h; contradiction
    | some blocks =>
      rw [hm] at h
      change some (loc, (⟨blocks,raw⟩ : Stage Q)) = some (local_, v) at h
      have eh := congrArg (fun x => x.2.raw) (Option.some.inj h)
      exact eh.symm

private theorem go (k fuel : Nat) (s : Stage Q) :
    confirmedCutsGo rule .firstSegment k s (fuel+1) =
      match next k s with
      | none => []
      | some (_,v) => v.raw :: confirmedCutsGo rule .firstSegment (k+1) v fuel := by
  unfold next
  conv_lhs => rw [confirmedCutsGo]
  cases c : confirmedRow rule k s.items with
  | nil => rfl
  | cons j js =>
    simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte]
    cases h : s.ascend .firstSegment ((0::j::js).map (fun idx => s.raw[idx]?.getD 0)) with
    | none => rfl
    | some p =>
      rcases p with ⟨loc,v⟩
      exact congrArg (· :: confirmedCutsGo rule .firstSegment (k+1) v fuel) (raw_of_ascend h).symm

/-- 从正式 confirmedCutsGo 直接读两行（均是底层边界）。
    不需要将研究包的回执当作塔运行的代理。 -/
theorem tower_fired {k : Nat} (hk : 2≤k) :
    ∃ base, alt? (tape k 8)=some base ∧
      confirmedCutsGo rule .firstSegment 0 (Stage.bottom base) 2 =
        [0::stops k 8,[0,90+10*k]] := by
  obtain ⟨a,s,g,ha,h0,_,_,h1,raw,_⟩ := issued k hk
  obtain ⟨b,bs,hb,_,hs,_,_⟩ := native_parents k 8
  rw [ha] at hb
  obtain rfl := Option.some.inj hb
  rw [h0] at hs
  have sr := congrArg (fun x => x.2.raw) (Option.some.inj hs)
  refine ⟨a,ha,?_⟩
  rw [go 0 1,h0]
  change s.raw :: confirmedCutsGo rule .firstSegment 1 s 1 = _
  rw [go 1 0,h1]
  change s.raw :: g.raw :: [] = _
  rw [sr,raw]

theorem tower_waiting {k t : Nat} (hk : 2≤k) (ht : t<8) :
    ∃ base, alt? (tape k t)=some base ∧
      confirmedCutsGo rule .firstSegment 0 (Stage.bottom base) 2 = [0::stops k t] := by
  obtain ⟨a,s,ha,h0,raw,_,row,_⟩ := two_levels hk ht.le
  have n : next 1 s = none := by simp [next,row,show t≠8 by omega]
  refine ⟨a,ha,?_⟩
  rw [go 0 1,h0]
  change s.raw :: confirmedCutsGo rule .firstSegment 1 s 1 = _
  rw [go 1 0,n]; exact congrArg (· :: []) raw

#print axioms tower_fired
#print axioms tower_waiting
end KernelBridge
