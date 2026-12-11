import TowerCover
import GuardContract
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal
namespace RawCover
universe u
variable {P : Type u} [LinearOrder P]

theorem priceExtrema {ts : List (Tick P)} {a : Cell P} (h : Exact ts a) :
    IsLeast {p | Seen ts a.2 p} a.1.lo ∧ IsGreatest {p | Seen ts a.2 p} a.1.hi := by
  refine ⟨⟨h.lo, ?_⟩,⟨h.hi, ?_⟩⟩
  · rintro p ⟨t,ht,hspan,rfl⟩; exact (h.contains t ht hspan).1
  · rintro p ⟨t,ht,hspan,rfl⟩; exact (h.contains t ht hspan).2

theorem allLevelExtrema {r : BlockRule.{u}} {ts : List (Tick P)} (ht : Increasing ts)
    (t : LevelTower r .firstSegment (closedBase ts ht)) (k : Nat) (cert)
    {d : Decomposition P} (hx : Decomposition.ofTowerStage? t k cert = some d)
    {s : Seg P} (hs : s ∈ d.steps) :
    IsLeast {p | Seen ts s.source p} s.range.lo ∧
      IsGreatest {p | Seen ts s.source p} s.range.hi :=
  priceExtrema (extractedExact (sealed ts ht) t k cert hx hs)

/-- 至少一口触到或跌破价位的存在判据；关键是低点不仅是下界，且由带内真实报价取到。 -/
theorem containsLow_iff {ts : List (Tick P)} {a : Cell P} (h : Exact ts a) (cap : P) :
    a.1.lo ≤ cap ↔ ∃ q ∈ ts, Inside a.2 q.time ∧ q.price ≤ cap := by
  constructor
  · intro hl; obtain ⟨q,hm,hw,eq⟩ := h.lo
    exact ⟨q,hm,hw,eq ▸ hl⟩
  · rintro ⟨q,hm,hw,hl⟩; exact (h.contains q hm hw).1.trans hl

/-- 对未经稀疏抽样、用整条原价流建的正式 Fund 塔；整段严格在上当且仅当来源窗里的每笔都在上。 -/
theorem everyTickAbove {ts : List (Tick ℚ)} (ht : Increasing ts)
    (t : LocalCanonicalDecomp Fund7a.rule .firstSegment (closedBase ts ht)) {k : Nat}
    {d : Decomposition ℚ} (hx : Decomposition.ofTowerStage? t.val k (Fund7a.certify k) = some d)
    {s : Seg ℚ} (hs : s ∈ d.steps) {p : ℚ} :
    p < s.range.lo ↔ ∀ q ∈ ts, Inside s.source q.time → p < q.price := by
  have ex := extractedExact (sealed ts ht) t.val k _ hx hs
  constructor
  · intro h q hq hw; exact lt_of_lt_of_le h (ex.contains q hq hw).1
  · intro g; obtain ⟨x,hm,hi,e⟩ := ex.lo
    exact e ▸ g x hm hi

theorem tickRulesOut {ts : List (Tick ℚ)} (ht : Increasing ts)
    (t : LocalCanonicalDecomp Fund7a.rule .firstSegment (closedBase ts ht)) {k : Nat}
    {d : Decomposition ℚ} (hx : Decomposition.ofTowerStage? t.val k (Fund7a.certify k) = some d)
    {c : Nat} {z : Center ℚ} {back : Seg ℚ} (hz : d.recent d.origin c = some z)
    (hb : d.steps[c-1]? = some back) {q : Tick ℚ} (read : q ∈ ts)
    (within : Inside back.source q.time) (touched : q.price ≤ z.core.hi) :
    isThirdBuy d c = false := by
  have mb := List.getElem?_eq_some_iff.mp hb
  have hm : back ∈ d.steps := List.mem_iff_getElem.mpr ⟨c-1, mb.1, mb.2⟩
  cases hh : isThirdBuy d c with
  | false => rfl
  | true =>
    obtain ⟨_,hc, z', _, _, hr, _, _, _, _, _, shapeOK, _⟩ := (Fund7c.third_iff d c).mp hh
    rw [hz] at hr; cases hr
    obtain ⟨_,_,b,_,hb',_,_,_,above⟩ := shapeOK
    have idx : c-2+1 = c-1 := by omega
    rw [idx,hb] at hb'; cases hb'
    exact False.elim ((not_lt_of_ge touched) ((everyTickAbove ht t hx hm).mp above q read within))
#print axioms containsLow_iff
#print axioms allLevelExtrema
#print axioms everyTickAbove
#print axioms tickRulesOut
end RawCover
