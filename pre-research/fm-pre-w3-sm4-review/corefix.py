from pathlib import Path
p=Path("formal_math/NewCore.lean");s=p.read_text()
start=s.index("theorem pass")
s=s[:start]+'''abbrev pointList (c : Nat) := (List.range (c+1)).reverse.find? (fun k => firstPointAt d j .up k || firstPointAt d j .down k)
theorem asOld (c) (hc : c ≤ d.steps.length) : pointList d j c = old3Anchor? .latestPoint d j c := by
  simp [pointList,old3Anchor?,Nat.not_lt.mpr hc]
theorem form (f : Fn P) (c) (hc : c ≤ d.steps.length) (hn : ¬ R.hit d j c) :
    rhythmAnchor? (.active f) d j c =
      (match R.live d j c with
       | none => old3Anchor? .latestPoint d j c
       | some a =>
         match f (zero d) j c with
         | some k => if decide (k ≤ c) && originActive d j k c then some k else some a
         | none => some a) := by
  rw [← asOld d j c hc]
  have h0 : d.reorigin? 0 = some (zero d) := by simp [Decomposition.reorigin?,zero,reset]
  simp only [rhythmAnchor?, Nat.not_lt.mpr hc,ite_false,Bool.or_eq_true,
    show ¬ R.hit d j c from hn,h0,Option.bind_some]
  rfl
'''+s[start:]
a=s.index('  change ((List.range');b=s.index('theorem self',a)
s=s[:a]+'''  rw [form d j f c hc hn,ha,hf]
  simp [ho,hv]
'''+s[b:]
a=s.index('      have h0',s.index('theorem choiceCases'));b=s.index('      cases h : R.live',a)
s=s[:a]+'''      rw [form d j f c hc hn]
'''+s[b:]
s=s.replace('left; simpa [h] using eq.symm','left; rfl').replace('left; simpa [h,v] using eq.symm','left; simp [v]').replace('by simpa [h,v,ok] using eq.symm','by simp [v,ok]').replace('left; simpa [h,v,ok] using eq.symm','left; simp [v,ok]')
a=s.index('      cases hl',s.index('theorem defaultEq'));b=s.index('  · simp [rhythmAnchor?',a)
s=s[:a]+'''      change rhythmAnchor? (.active _) d j c = _
      rw [form _ _ _ _ hc hn]
      cases R.live d j c <;> rfl
'''+s[b:]
p.write_text(s)
