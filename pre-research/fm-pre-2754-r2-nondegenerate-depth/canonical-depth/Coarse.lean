import Cell
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center
namespace R2.CanonDeep
set_option linter.unusedSimpArgs false
private theorem segExt {a b:Seg ℚ} (d:a.dir=b.dir) (l:a.range.lo=b.range.lo)
    (u:a.range.hi=b.range.hi) (f:a.source.first=b.source.first)
    (t:a.source.last=b.source.last) (x:a.entry=b.entry) (y:a.exit=b.exit) : a=b := by
  rcases a with ⟨ad,⟨al,au,_⟩,⟨af,at₁,_⟩,ax,ay,_,_⟩
  rcases b with ⟨bd,⟨bl,bu,_⟩,⟨bf,bt,_⟩,bx,b_y,_,_⟩
  simp_all
theorem nine_exp (e:E) (k h:Nat) : nine e k h =
  [seg (sub e 0) k h, seg (sub e 1) (k+1) h,seg (sub e 2) (k+2) h,
   seg (sub e 3) (k+3) h, seg (sub e 4) (k+4) h,seg (sub e 5) (k+5) h,
   seg (sub e 6) (k+6) h, seg (sub e 7) (k+7) h,seg (sub e 8) (k+8) h] := by rfl
theorem coarsenCell {xs : List (Seg ℚ)} {i h:Nat} {e:E} (hne:e.1≠e.2)
    (hfit:9*i+9≤xs.length) (hs:xs.extract (9*i) (9*i+9)=nine e (9*i) h) :
    BlockRule.coarsen xs (9*i) (9*i+9) .firstSegment = some (seg e i (9*h)) := by
  unfold BlockRule.coarsen
  rw [ite_eq_left ⟨by omega,hfit⟩,hs,nine_exp]
  apply congrArg some
  apply segExt
  · change (if pt e 0 < pt e 4 then _ else _) = (if e.1 < e.2 then _ else _)
    rcases lt_or_gt_of_ne hne with he|he
    · simp only [up_lt he,ite_eq_left he]; rfl
    · simp only [dn_lt he,ite_eq_right (not_lt.mpr he.le)]; rfl
  · change (hullInterval _ _).lo = _
    simp only [hullInterval,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,seg,sub,tick]
    rcases lt_or_gt_of_ne hne with he|he
    · simp only [up_min he,min_eq_left he.le]; norm_num [min_def]
    · simp only [dn_min he,min_eq_right he.le]; norm_num [max_def]
  · change (hullInterval _ _).hi = _
    simp only [hullInterval,List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,seg,sub,tick]
    rcases lt_or_gt_of_ne hne with he|he
    · simp only [up_max he,max_eq_right he.le]; norm_num [max_def]
    · simp only [dn_max he,max_eq_left he.le]; norm_num [min_def]
  · simp only [seg, List.foldl_cons,List.foldl_nil, Span.join]
    simp (disch := omega) only [Nat.add_mul,Nat.one_mul,min_eq_left]
    ring
  · simp only [seg, List.foldl_cons,List.foldl_nil, Span.join]
    simp (disch := omega) only [Nat.add_mul,Nat.one_mul,max_eq_right]
    ring
  · exact pt0 e
  · exact pt10 e
end R2.CanonDeep
