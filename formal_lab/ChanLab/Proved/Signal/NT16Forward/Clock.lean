module

public import ChanLab.Proved.Signal.NT16Forward.Sealed
public import Chan.Defs.Limits.Liveness

/-! # 全相容后市的两个时钟：结构允许当下读出，高价只要求晚于点本身。 -/

@[expose] public section

namespace ChanLab.Signal.NT16Forward

open Chan.Defs Chan.Defs.Alt Chan.Defs.Limits

def Compatible (x : InfPath ℚ) (ps : List ℚ) := prefixOf x ps.length = ps

theorem seenValue {x : InfPath ℚ} {ps : List ℚ} (h : Compatible x ps) (i : Nat) (hi : i < ps.length) :
    x i = ps[i] := by
  have e := congrArg (fun qs : List ℚ => qs[i]?) h
  simpa [prefixOf,hi] using e

theorem grow (x : InfPath ℚ) {n k : Nat} (hn : n ≤ k) : prefixOf x n <+: prefixOf x k := by
  rw [← List.take_append_drop n (prefixOf x k)]
  apply List.IsPrefix.trans _ (List.prefix_append _ _)
  suffices eq : prefixOf x n = (prefixOf x k).take n by rw [eq]
  apply List.ext_getElem
  · simp [prefixOf,hn]
  · intro i hi hi'; simp [prefixOf]

/-- 对共享整个前缀且满足 H 的每条后市，分别见证结构和点后的严格高价。 -/

def Safe (turn : InfPath ℚ → Nat → Nat → Prop) (H : InfPath ℚ → Prop) (ps : List ℚ) (p : Nat) :=
  ∀ x, Compatible x ps → H x → ∃ m, turn x m p ∧ ∃ e, p < e ∧ x p < x e

def extendWith (ps : List ℚ) (tail : InfPath ℚ) : InfPath ℚ := fun i => ps[i]?.getD (tail i)

theorem fullCylinder (ps : List ℚ) (tail : InfPath ℚ) : Compatible (extendWith ps tail) ps := by
  apply List.ext_getElem
  · simp [prefixOf]
  · intro i hi hi'; simp [prefixOf,extendWith]

def stopped (ps : List ℚ) (v : ℚ) := extendWith (ps ++ [v]) (fun _ => v)

theorem stoppedBase (ps : List ℚ) (v : ℚ) (n : Nat) (hn : ps.length+1 ≤ n) :
    extract (prefixOf (stopped ps v) n) = extract (ps ++ [v]) := by
  have eq : prefixOf (stopped ps v) n = (ps ++ [v]) ++ List.replicate (n-(ps.length+1)) v := by
    apply List.ext_getElem
    · simp [prefixOf]; omega
    · intro i hi hj
      by_cases h : i < (ps ++ [v]).length
      · rw [List.getElem_append_left h]; simp [prefixOf,stopped,extendWith,List.getElem?_eq_getElem h]
      · rw [List.getElem_append_right (by omega)]; simp [prefixOf,stopped,extendWith,List.getElem?_eq_none (by omega : (ps ++ [v]).length ≤ i)]
  rw [eq,freeze]

/-- 不管读数检查多少层，在全后市上“将来某次能读到”若含当拍，等价于现在就能读到。
    条件：谓词只读已封基底，路径允许保持末笔价格。 -/

theorem allEventuallyIffNow (ps : List ℚ) (v : ℚ) (Q : AltSeq ℚ → Prop) :
    (∀ x, Compatible x (ps ++ [v]) → ∃ n ≥ ps.length+1, Q (extract (prefixOf x n))) ↔ Q (extract (ps ++ [v])) := by
  constructor
  · intro all
    obtain ⟨n,hn,ok⟩ := all (stopped ps v) (fullCylinder _ _)
    rwa [stoppedBase ps v n hn] at ok
  · intro now x hx
    refine ⟨(ps ++ [v]).length,by simp,?_⟩
    rwa [show prefixOf x (ps ++ [v]).length = ps ++ [v] from hx]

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

theorem twoClockCriterion (qs : List ℚ) (v : ℚ) (t : Fin (qs ++ [v]).length)
    (Q : AltSeq ℚ → Nat → Nat → Prop) :
    Safe (fun x m i => ∃ n ≥ qs.length+1, Q (extract (prefixOf x n)) m i)
      (fun _ => True) (qs ++ [v]) t.val ↔
      (∃ m, Q (extract (qs ++ [v])) m t.val) ∧ SeenHigher (qs ++ [v]) t := by
  constructor
  · intro h
    constructor
    · apply (allEventuallyIffNow qs v (fun b => ∃ m, Q b m t.val)).mp
      intro x hx
      obtain ⟨m,⟨n,hn,a⟩,_⟩ := h x hx trivial
      exact ⟨n,hn,m,a⟩
    · exact (forcedPrice _ t).mp fun x hx => (h x hx trivial).choose_spec.2
  · rintro ⟨⟨m,a⟩,hi⟩ x hx _
    refine ⟨m,⟨(qs ++ [v]).length,by simp,?_⟩,(forcedPrice _ t).mpr hi x hx⟩
    rwa [show prefixOf x (qs ++ [v]).length = qs ++ [v] from hx]

end ChanLab.Signal.NT16Forward
