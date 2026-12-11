module
public import NativeBarrier
namespace FinTrend
open FinClockFrame Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Signal Chan.Defs.Dynamics Chan.Defs.Center
open Chan.Proofs.CenterBasics
@[expose] public section
theorem spans_cross {h : List ℚ} {k : Nat} {x p : ℚ} (flat : FlatAfter h k x)
    (cross : CrossesBefore h k p) {f : DivFrame rule 0 h} (ok : frame? h = some f) :
    ∀ s ∈ f.stage.steps, inside p s.range := by
  obtain ⟨a,ha,ho⟩ := framePivot ok
  have hj := pivot_before flat ha
  have es := frameSteps ok
  rw [ho] at es
  let xs := h.take (a.extremeAt+1)
  change f.stage.steps = ChanLab.Tower.segsOfPts xs at es
  rw [es]
  intro s hs
  obtain ⟨⟨⟨u,v⟩,i⟩,hi,rfl⟩ := List.mem_map.mp hs
  have ix := List.mem_zipIdx_iff_getElem?.mp hi
  obtain ⟨hbound,iat⟩ := List.getElem?_eq_some_iff.mp ix
  change (xs.zip xs.tail)[i] = (u,v) at iat
  rw [List.getElem_zip,List.getElem_tail] at iat
  have hx : i+1 < xs.length := by simp [List.length_zip] at hbound; omega
  have hsize : xs.length ≤ a.extremeAt+1 := by simp [xs]
  have e1 : xs[i]? = some u := List.getElem?_eq_some_iff.mpr ⟨by omega,(Prod.mk.inj iat).1⟩
  have e2 : xs[i+1]? = some v := List.getElem?_eq_some_iff.mpr ⟨hx,(Prod.mk.inj iat).2⟩
  have e1' : h[i]? = some u := by simpa only [xs,List.getElem?_take,ite_eq_left (show i < a.extremeAt+1 by omega)] using e1
  have e2' : h[i+1]? = some v := by simpa only [xs,List.getElem?_take,ite_eq_left (show i+1 < a.extremeAt+1 by omega)] using e2
  exact cross i u v (by omega) e1' e2'

/-- 核心传递：不用臆测中枢数量。每个实账中枢的首段是 Z 段，故其教义外缘必含公共价。 -/
theorem centers_cross {d : Decomposition ℚ} {p : ℚ} (hs : ∀ s ∈ d.steps, inside p s.range) :
    ∀ z ∈ d.ledger.centers, inside p z.zZone.hull := by
  intro z hz
  have ex := (d.ledger.actual z hz).2
  have hmem : z.a ∈ d.steps.extract z.start z.stop := by rw [ex]; simp [cover]
  rw [List.extract_eq_take_drop] at hmem
  have h := hs z.a (List.mem_of_mem_drop (List.mem_of_mem_take hmem))
  have hull := zZone_hull_contains_zSegs z z.a (a_mem_zSegs z)
  exact ⟨hull.1.trans h.1,h.2.trans hull.2⟩

theorem cannotSeparate {p : ℚ} (zs : List (Center ℚ)) (hs : ∀ z ∈ zs, inside p z.zZone.hull) (side : Dir) :
    DivGeometry.trendSide side zs = false := by
  rcases zs with _ | ⟨z,_ | ⟨z',rest⟩⟩
  · rfl
  · rfl
  have a := hs z (by simp); have b := hs z' (by simp)
  cases side with
  | up =>
    have e : ¬ gapUp z.zZone.hull z'.zZone.hull := not_lt.mpr (b.1.trans a.2)
    simp [DivGeometry.trendSide,List.zip,e]
  | down =>
    have e : ¬ gapDown z.zZone.hull z'.zZone.hull := not_lt.mpr (a.1.trans b.2)
    simp [DivGeometry.trendSide,List.zip,e]

theorem noWindow {h : List ℚ} {k : Nat} {x p : ℚ} (flat : FlatAfter h k x)
    (cross : CrossesBefore h k p) {f : DivFrame rule 0 h} (ok : frame? h = some f)
    (since : Nat) (side : Dir) : DivGeometry.trendWindow? f since side = none := by
  have hc := centers_cross (spans_cross flat cross ok)
  have hScope : ∀ z ∈ DivGeometry.sameScope f.stage since h.length, inside p z.zZone.hull := by
    intro z hz
    unfold DivGeometry.sameScope at hz
    split at hz
    · simp at hz
    · exact hc z (List.mem_of_mem_filter hz)
  have stop := cannotSeparate _ hScope side
  simp [DivGeometry.trendWindow?,stop]

theorem noTrend {h : List ℚ} {k : Nat} {x p : ℚ} (flat : FlatAfter h k x)
    (cross : CrossesBefore h k p) (since : Nat) (side : Dir) (spec : ForceSpec)
    (mode : ForceCompareMode) : TrendDiv rule analysis 0 since h side spec mode = false := by
  unfold TrendDiv
  change (frame? h).any _ = false
  cases ok : frame? h with
  | none => rfl
  | some f => simp [noWindow flat cross ok since side]
end
end FinTrend
