from pathlib import Path
import re
p=Path('NEW4/ChanExplore/ComboStable.lean').read_text()
s=p[p.index('private theorem winner81_extract'):p.index('/-- 推论：端点坐标')]
replace={'edit_append_prefix':'edit1_append','edit_good':'edit1_good','sweep_dichotomy':'sweep1_dichotomy','sweep_good_ext':'sweep1_good_ext','sweep_bound':'sweep1_bound','sweep_start':'sweep1_start','reduceB':'reduceB1','sweep':'sweep1','edit':'edit1','winner81_extract':'d3_extract','walkB81_stable':'walkD3_stable','walkB81':'walkD3','traceB81':'traceD3','combo_stable':'d3_stable','combo_stable_append':'d3_stable_append'}
s=re.sub(r'\b(?:'+'|'.join(replace)+r')\b',lambda m:replace[m[0]],s)
s=s.replace('[walkD3,','[walkD3, walkBWith, winnerWith_combo,').replace('rw [walkD3, walkBWith, winnerWith_combo, hnowin]', 'rw [walkD3, walkBWith, winnerWith_combo, hnowin]')
head=p[:p.index('/-!')].replace('namespace FM33.Combo.Stable','namespace FM33.Audit4.D3Stable')
head='import ChanExplore.D3RawValid\nimport ChanExplore.ComboStable\n'+head
head+='''open FM33.Combo.Stable
open FM33.Combo.Variants
open FM33.Step4.D3
abbrev walkD3 := @walkBWith P _ breakPure81 reduceB1

private theorem sweep1_dichotomy (a : Pen P) (xs z : List (Pen P)) :
    sweep1 a (xs ++ z) = sweep1 a xs ∨
      let c := sweep1 a xs
      let rem := xs.drop c.extra
      rem = [] ∨ ∃ x y z', rem = [x] ∧ z = y :: z' ∧ c.head.range.contains y.range := by
  cases xs with
  | nil => exact Or.inr (Or.inl rfl)
  | cons x rs =>
    cases rs with
    | cons b bs => exact Or.inl rfl
    | nil =>
      cases z with
      | nil => exact Or.inl rfl
      | cons y zs =>
        by_cases h : a.range.contains y.range
        · exact Or.inr (Or.inr ⟨x,y,zs,rfl,rfl,h⟩)
        · exact Or.inl (by simp [sweep1,h])

private theorem sweep1_good_ext (d : Dir) (a : Pen P) (xs z : List (Pen P))
    (ch : (a :: (xs ++ z)).IsChain links) (hg : geometry d (a :: (xs ++ z))) :
    let c := sweep1 a xs
    (c.head :: (xs ++ z).drop c.extra).IsChain links ∧
    geometry d (c.head :: (xs ++ z).drop c.extra) := by
  cases xs with
  | nil => exact ⟨ch,hg⟩
  | cons x rs =>
    cases rs with
    | nil => exact ⟨ch,hg⟩
    | cons b bs => exact sweep1_good d a ((x :: b :: bs) ++ z) ch hg

'''
s=s.replace('simp [walkD3, walkBWith, winnerWith_combo, confirmedRows]', 'simp [walkD3, walkBWith, confirmedRows]')
Path('drafts/D3Stable.lean').write_text(head+s+'\n#print axioms d3_stable\n#print axioms d3_stable_append\nend FM33.Audit4.D3Stable\n')
