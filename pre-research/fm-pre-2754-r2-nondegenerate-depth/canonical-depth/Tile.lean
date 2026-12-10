import Cell
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center
namespace R2.CanonDeep
set_option linter.unusedSimpArgs false
def leg (e:E) (k h t:Nat) := seg (sub e t) (k+t) h
abbrev triSeed (e:E) (k h t:Nat) : Prop :=
 (seedBounds (leg e k h t) (leg e k h (t+1)) (leg e k h (t+2))).1 ≤
 (seedBounds (leg e k h t) (leg e k h (t+1)) (leg e k h (t+2))).2
macro "geom" h:ident : tactic =>
  `(tactic| first
     | (simp only [up_lt $h, up_le $h, up_min $h, up_max $h] <;> norm_num)
     | (simp only [dn_lt $h, dn_le $h, dn_min $h, dn_max $h] <;> norm_num))
theorem seeded (e:E) (hne:e.1 ≠ e.2) (k h:Nat) :
    triSeed e k h 0 ∧ triSeed e k h 6 := by
  rcases lt_or_gt_of_ne hne with he | he <;>
    simp only [triSeed,seedBounds,leg,seg,sub,tick] <;> geom he
def z (e:E) (k h t:Nat) (hs : triSeed e k h t) : Center ℚ :=
  ⟨k+t,leg e k h t,leg e k h (t+1),leg e k h (t+2),[],hs,by simp⟩
def zA (e:E) (hne:e.1 ≠ e.2) (k h:Nat) := z e k h 0 (seeded e hne k h).1
def zB (e:E) (hne:e.1 ≠ e.2) (k h:Nat) := z e k h 6 (seeded e hne k h).2
theorem centersDir (e:E) (hne:e.1 ≠ e.2) (k h:Nat) :
   (if gapUp (zA e hne k h).zZone.hull (zB e hne k h).zZone.hull then some .uptrend
    else if gapDown (zA e hne k h).zZone.hull (zB e hne k h).zZone.hull then some .downtrend
    else none) = some (kind e) := by
  rcases lt_or_gt_of_ne hne with he | he <;>
    simp only [zA,zB,z,zZone,zSegs,cover,core,seedBounds,leg,seg,sub,tick,orient,
      gapUp,gapDown,kind,List.filter_cons,List.filter_nil,List.foldl_cons,List.foldl_nil]
  · simp only [up_lt he, up_le he, up_min he, up_max he, ite_eq_left he]
    norm_num; norm_num [up_lt he]
  · simp only [dn_lt he, dn_le he, dn_min he, dn_max he, ite_eq_right (not_lt.mpr he.le)]
    norm_num; norm_num [dn_lt he]

theorem extract_comp {α : Type} (xs:List α) (k r m n:Nat) (hr:r+m≤n) :
   (xs.extract k (k+n)).extract r (r+m) = xs.extract (k+r) (k+r+m) := by
  apply List.ext_getElem
  · simp [List.extract]; omega
  · intro i _ _; simp [List.extract,Nat.add_assoc]
theorem nineA (e:E) (hN:e.1≠e.2) (k h:Nat) :
    (nine e k h).extract 0 3 = (zA e hN k h).cover := by rfl
theorem nineB (e:E) (hN:e.1≠e.2) (k h:Nat) :
    (nine e k h).extract 6 9 = (zB e hN k h).cover := by rfl

theorem holeNoSeed {xs : List (Seg ℚ)} {k h:Nat} {e:E} (hne:e.1≠e.2)
    (hfit:k+9≤xs.length) (hs:xs.extract k (k+9)=nine e k h) : CanSeedCenter xs (k+3)=false := by
  have extractGet (t:Nat) (ht:t<9) : xs[k+t]? = some (leg e k h t) := by
    have hh:k+t<xs.length:=by omega
    rw [List.getElem?_eq_getElem hh]
    have hlen : t<(xs.extract k (k+9)).length := by simp [List.extract];omega
    have hh' := List.getElem_of_eq hs hlen
    simpa [List.extract,nine,leg] using congrArg some hh'
  unfold CanSeedCenter
  simp only [extractGet 3 (by decide), extractGet 4 (by decide),extractGet 5 (by decide)]
  change decide (triSeed e k h 3) = false
  rcases lt_or_gt_of_ne hne with he|he <;> simp only [triSeed,seedBounds,leg,seg,sub,tick] <;> geom he

theorem certifiedCell {xs : List (Seg ℚ)} {k h:Nat} {e:E} (hne:e.1≠e.2)
    (hfit:k+9≤xs.length) (hs:xs.extract k (k+9)=nine e k h) :
    ∃ b:Finished xs, b.first=k ∧ b.stop=k+9 ∧ classifyTrend b=some (kind e) := by
  have hA := congrArg (fun l : List (Seg ℚ) => l.extract 0 3) hs
  have hB := congrArg (fun l : List (Seg ℚ) => l.extract 6 9) hs
  change (xs.extract k (k+9)).extract 0 (0+3) = _ at hA
  change (xs.extract k (k+9)).extract 6 (6+3) = _ at hB
  rw [extract_comp _ _ _ _ _ (by decide)] at hA hB
  let a:=zA e hne k h
  let b:=zB e hne k h
  have ha : xs.extract k (k+3) = a.cover := hA.trans (nineA e hne k h)
  have hb : xs.extract (k+6) (k+9) = b.cover := hB.trans (nineB e hne k h)
  have ha0 : a.start=k := rfl
  have ha1 : a.stop=k+3 := rfl
  have hb0 : b.start=k+6 := rfl
  have hb1 : b.stop=k+9 := rfl
  let f : Finished xs := {
    first := k, stop := k+9, bounded := ⟨by omega,hfit⟩, centers := [a,b]
    inside := by
      intro c hc
      rcases (show c=a ∨ c=b by simpa using hc) with rfl|rfl <;> simp [ha0,ha1,hb0,hb1,ha,hb]
    ordered := by simp [ha1,hb0]
    accounted := by
      intro j _ lo hi hseed
      have hole := holeNoSeed hne hfit hs
      have hn : j ≠ k+3 := by intro eq; rw [eq,hole] at hseed; contradiction
      simp [ha0,ha1,hb0,hb1]
      omega }
  refine ⟨f,rfl,rfl,?_⟩
  simpa [classifyTrend,f,a,b] using centersDir e hne k h

end R2.CanonDeep
