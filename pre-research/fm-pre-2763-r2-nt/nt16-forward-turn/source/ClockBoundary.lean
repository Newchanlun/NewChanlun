import QuietFuture
namespace Forward
open Chan.Defs Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Limits Reversal

def SeenHigher (ps : List ℚ) (p : Fin ps.length) : Prop :=
  ∃ e : Fin ps.length, p.val < e.val ∧ ps[p.val] < ps[e.val]

theorem forcedPrice (ps : List ℚ) (p : Fin ps.length) :
    (∀ x, Compatible x ps → ∃ e, p.val < e ∧ x p.val < x e) ↔ SeenHigher ps p := by
  constructor
  · intro all
    let x := extendWith ps (fun _ => ps[p.val])
    have hc : Compatible x ps := fullCylinder _ _
    obtain ⟨e,hpe,hx⟩ := all x hc
    rw [seenValue hc p.val p.isLt] at hx
    by_cases he : e < ps.length
    · exact ⟨⟨e,he⟩,hpe,(seenValue hc e he) ▸ hx⟩
    · simp [x,extendWith,List.getElem?_eq_none (Nat.le_of_not_gt he)] at hx
  · rintro ⟨e,hp,he⟩ x hc
    exact ⟨e.val,hp,by rwa [seenValue hc p.val p.isLt,seenValue hc e.val e.isLt]⟩

/-- 柱集内允许任意有理报价；“现时或以后有一次实返账”的 SafeBuy
    等价于现在的一对异向块与已经见过的更高报价。 -/
theorem localCriterion (qs : List ℚ) (v : ℚ) (p : Fin (qs ++ [v]).length) :
    Safe (fun x m i => ∃ n ≥ qs.length+1, TurnAt (extract (prefixOf x n)) m i)
      (fun _ => True) (qs ++ [v]) p.val ↔
      (∃ m, TurnAt (extract (qs ++ [v])) m p.val) ∧ SeenHigher (qs ++ [v]) p := by
  constructor
  · intro safe
    constructor
    · apply (allEventuallyIffNow qs v (fun b => ∃ m, TurnAt b m p.val)).mp
      intro x hc
      obtain ⟨m,⟨n,hn,turn⟩,_⟩ := safe x hc trivial
      exact ⟨n,hn,m,turn⟩
    · apply (forcedPrice _ p).mp
      intro x hc
      obtain ⟨_,_,rise⟩ := safe x hc trivial
      exact rise
  · rintro ⟨⟨m,turn⟩,higher⟩ x hc _
    refine ⟨m,⟨(qs ++ [v]).length,by simp,?_⟩,(forcedPrice _ p).mpr higher x hc⟩
    rwa [show prefixOf x (qs ++ [v]).length = qs ++ [v] from hc]

theorem originClock (qs : List ℚ) (v : ℚ) (turn : InfPath ℚ → Nat → Nat → Prop) :
    ¬ Safe turn (fun _ => True) (qs ++ [v]) qs.length := by
  intro h
  have hp : qs.length < (qs ++ [v]).length := by simp
  have hseen := (forcedPrice _ ⟨qs.length,hp⟩).mp (fun x hx => by
    obtain ⟨_,_,rise⟩ := h x hx trivial; exact rise)
  obtain ⟨e,hp',_⟩ := hseen
  have he := e.isLt
  change qs.length < e.val at hp'
  simp at he; omega

theorem pastRead {x : InfPath ℚ} {ps : List ℚ} (h : Compatible x ps) {k : Nat} (hk : k ≤ ps.length) :
    prefixOf x k = ps.take k := by
  apply List.ext_getElem
  · simp [prefixOf,hk]
  · intro i hi he
    have hi' : i < k := by simpa [prefixOf] using hi
    simpa [prefixOf] using seenValue h i (lt_of_lt_of_le hi' hk)

/-- 把“曾经出现过”放在整个无限路径上量化，也不能靠各后市不同的
    未来时刻满足全称：保持末价的那一条迫使见证已在共同历史内。 -/
theorem pastCertificate (ps : List ℚ) (v : ℚ) (Q : AltSeq ℚ → Prop) :
    (∀ x, Compatible x (ps ++ [v]) → ∃ k, Q (extract (prefixOf x k))) ↔
      ∃ k ≤ (ps ++ [v]).length, Q (extract ((ps ++ [v]).take k)) := by
  constructor
  · intro h
    have adm : Compatible (stopped ps v) (ps ++ [v]) := fullCylinder _ _
    obtain ⟨k,yes⟩ := h _ adm
    by_cases hk : k ≤ (ps ++ [v]).length
    · exact ⟨k,hk,pastRead adm hk ▸ yes⟩
    · refine ⟨_,le_rfl,?_⟩
      simp only [List.take_length]
      exact stoppedBase ps v k (by simp at hk; omega) ▸ yes
  · rintro ⟨k,hk,yes⟩ x hx
    exact ⟨k,by rwa [pastRead hx hk]⟩

/-- 若“将来识别”要求第一次为真严格晚于当前（而非再读到相同事实），
    保持末价的延拓上不会发生。没有 Q 的持久性前提。 -/
theorem neverForceFirstAfter (ps : List ℚ) (v : ℚ) (Q : AltSeq ℚ → Prop) :
    ¬ (∀ x, Compatible x (ps ++ [v]) → ∃ n > ps.length+1,
      Q (extract (prefixOf x n)) ∧ ¬ Q (extract (ps ++ [v]))) := by
  intro h
  obtain ⟨n,hn,yes,no⟩ := h (stopped ps v) (fullCylinder _ _)
  exact no (stoppedBase ps v n hn.le ▸ yes)
#print axioms localCriterion
#print axioms pastCertificate
#print axioms originClock
#print axioms neverForceFirstAfter
end Forward
