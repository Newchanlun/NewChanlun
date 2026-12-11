import HeadExamples
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec Chan.Proofs.KlineBasics Chan.Proofs.PenInvariantsBase
open R2.Future R2.TernObs
namespace T3Local
abbrev E (pol : InitIncludePolicy) (h : List (Bar F)) (a b : Fr F) :=
  decide (ValidPenPair oldPenRule (norm pol h) a b)
def room (k : FractalKind) (b : Bar F) : Prop := if k = .top then 0<b.lo else b.hi<2
theorem shapeRoom (a : Fr F) : room a.kind a.middle.range := by
  have h:=a.shape
  cases ka:a.kind <;> rw [ka] at h <;> unfold classifyTriple at h <;>
    split at h <;> (repeat' split at h) <;> try contradiction
  · have ab : a.left.range.strictUp a.middle.range := by assumption
    exact (Fin.zero_le _).trans_lt ab.1
  · have ab : a.left.range.strictDown a.middle.range := by assumption
    have max₂ : a.left.range.hi ≤ (2:F) := by have := a.left.range.hi.isLt; change a.left.range.hi.val ≤ 2; omega
    exact ab.2.trans_le max₂

/-- 在已有合法前驱的帧上严格换优，三档价格迫使新端和旧前驱取全格两极；中心区间仍可相接。 -/
theorem geometry (y a x : Fr F)
    (g : Geo (mark y) (mark a)) (better : penPivots.betterExtreme x a=true) :
    Twin (mark x) (mark y) ∧ y.kind ≠ x.kind ∧
    (if y.kind=.bottom then y.middle.range.strictUp x.middle.range else x.middle.range.strictUp y.middle.range) := by
  have r₁:=shapeRoom y
  have r₂:=shapeRoom x
  have oy:=y.middle.range.ordered
  have ox:=x.middle.range.ordered
  have oa:=a.middle.range.ordered
  cases ky:y.kind <;> cases ka:a.kind <;> cases kx:x.kind <;>
    simp only [penPivots.betterExtreme,mark,Geo,dir,room,advances,Twin,top,bottom,LocalFractal.extreme,
      Bar.strictUp,ky,ka,kx] at * <;> simp_all <;>
    simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def, Fin.isValue] at * <;>
    (have := y.middle.range.hi.isLt; have := x.middle.range.hi.isLt; have := x.middle.range.lo.isLt;
     have := y.middle.range.lo.isLt; have := a.middle.range.hi.isLt; have := a.middle.range.lo.isLt;
     grind)

theorem replaceEdge (pol : InitIncludePolicy) (h : List (Bar F)) (y a x : Fr F)
    (my : y∈scanLocalFractals (norm pol h)) (mx : x∈scanLocalFractals (norm pol h))
    (ed : E pol h y a = true) (ax : a.first < x.first)
    (be : penPivots.betterExtreme x a=true) :
    E pol h y x = true ∧ Twin (mark x) (mark y) := by
  have e:=of_decide_eq_true ed
  obtain ⟨pair,kind,geom⟩:=geometry y a x (geo e) be
  refine ⟨decide_eq_true ?_,pair⟩
  have dt:=rawTime pol h y x my mx (by have:=e.2.1;omega)
  refine ⟨kind,by have:=e.2.1;omega,by
    have z:=e.2.2.1;unfold LocalFractal.center at *;omega,by change y.extremeAt+1+0≤x.extremeAt;omega,geom,by simp [oldPenRule],?_⟩
  apply List.all_eq_true.mpr
  intro v _
  rcases pair with ⟨l,r⟩|⟨l,r⟩ <;>
    have ep:=congrArg Prod.snd l <;> have eq:=congrArg Prod.snd r <;>
    simp only [mark,top,bottom] at ep eq <;> simp [ep,eq,Fin.le_def] <;>
    have := v.range.hi.isLt <;> omega
end T3Local
