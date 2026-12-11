import AllVotes
import Phase
namespace Multi.Permit
open Fast Logged Patch SectorTree Criterion
set_option maxRecDepth 32000
theorem endpoint {z : Tick → ℤ} {v : Tape} (hz : z ∈ sources) (h : ∀i,money (z i)=v i) : Domain v :=
  fromInt h (allOK hz).1 (allOK hz).2.1 (allOK hz).2.2
theorem case1Gate : Domain p₁ ∧ Domain q₁ :=
  ⟨endpoint (by simp [sources]) mixA,endpoint (by simp [sources]) mixB⟩
theorem corners (x y : ℤ) (hx : x=2540 ∨ x=2580) (hy : y=2540 ∨ y=2580) :
    Domain (boxTape (money x) (money y)) := by
  apply endpoint (z:=small x y) _ (patchEq halfEq x y)
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [sources]
def lerp (t : ℚ) (u v : Tape) := fun i => (1-t)*u i+t*v i
theorem closeLerp {u v : Tape} {t : ℚ} (ht : 0<t ∧ t<1) (hu : Domain u) (hv : Domain v) :
    Domain (lerp t u v) := by
  let w (i : Fin 2) := if i=0 then 1-t else t
  have p (i) : 0<w i := by unfold w; split <;> linarith [ht.1,ht.2]
  have raw := domainClosed (n:=1) w p (duo u v) (fun i => by unfold duo; split <;> assumption)
  have e : basket w (duo u v) = lerp t u v := by funext i; simp [w,basket,duo,Fin.sum_univ_two,lerp]
  rw [e] at raw; exact raw
theorem boxLerp (a b c d t : ℚ) :
    lerp t (boxTape a b) (boxTape c d) = boxTape ((1-t)*a+t*c) ((1-t)*b+t*d) := by
  funext i; by_cases e : i=180 <;> by_cases z : i=228 <;> simp [lerp,boxTape,quote,e,z]; ring
private theorem bounds (x : ℚ) (h : near x) :
    let t := 2*(x-127/4)
    (0<t ∧ t<1) ∧ (1-t)*(127/4)+t*(129/4)=x := by
  rcases h with ⟨hl,hu⟩; dsimp only; exact ⟨⟨by linarith,by linarith⟩,by ring⟩
theorem boxAdmitted {a b : ℚ} (ha : near a) (hb : near b) : Domain (boxTape a b) := by
  let t := fun x : ℚ => 2*(x-127/4)
  have c (x y : ℚ) (hx : x=127/4 ∨ x=129/4) (hy : y=127/4 ∨ y=129/4) : Domain (boxTape x y) := by
    have l : money 2540=127/4 := by decide +kernel
    have u : money 2580=129/4 := by decide +kernel
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first
      | exact l ▸ l ▸ corners 2540 2540 (Or.inl rfl) (Or.inl rfl)
      | simpa only [l,u] using corners 2540 2580 (Or.inl rfl) (Or.inr rfl)
      | simpa only [l,u] using corners 2580 2540 (Or.inr rfl) (Or.inl rfl)
      | simpa only [l,u] using corners 2580 2580 (Or.inr rfl) (Or.inr rfl)
  have row (x : ℚ) (hx : x=127/4 ∨ x=129/4) : Domain (boxTape x b) := by
    have r := closeLerp (bounds b hb).1 (c x _ hx (Or.inl rfl)) (c x _ hx (Or.inr rfl))
    rw [boxLerp, (bounds b hb).2,show (1-t b)*x+t b*x=x by ring] at r; exact r
  have r := closeLerp (bounds a ha).1 (row _ (Or.inl rfl)) (row _ (Or.inr rfl))
  rw [boxLerp,(bounds a ha).2,show (1-t a)*b+t a*b=b by ring] at r; exact r
theorem coneAdmitted {v : Tape} (h : Cone v) : Domain v := by
  obtain ⟨r,hr,a,b,ha,hb,rfl⟩ := h
  exact ((closedIffUnitScale _).mp domainClosed).2 _ hr _ (boxAdmitted ha hb)
end Multi.Permit
