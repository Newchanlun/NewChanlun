import Mathlib.Data.List.Chain
namespace R2.Interval
namespace DP
variable {A : Type _}
abbrev Entry (A : Type _) := A × List A
abbrev listOf (u : Entry A) := u.1 :: u.2

/-- 终点可达的有证路径。保存的尾不包含起点本身。 -/
inductive Path (vs : List A) (edge : A → A → Bool) (sink : A → Bool) : A → List A → Prop
  | last {v} : v ∈ vs → sink v = true → Path vs edge sink v []
  | next {u v rest} : u ∈ vs → edge u v = true → Path vs edge sink v rest →
    Path vs edge sink u (v::rest)

def extend (edge : A → A → Bool) (tab : List (Entry A)) (u : A) : Option (Entry A) :=
  (tab.find? fun v => edge u v.1).map fun v => (u,listOf v)

def one (edge : A → A → Bool) (sink : A → Bool) (tab : List (Entry A)) (u : A) : Option (Entry A) :=
  if sink u then some (u,[]) else extend edge tab u

def table (vs : List A) (edge : A → A → Bool) (sink : A → Bool) : Nat → List (Entry A)
  | 0 => []
  | n+1 =>
    let prev := table vs edge sink n
    vs.filterMap (one edge sink prev)

theorem extend_sound {e : A → A → Bool} {t : List (Entry A)} {u : A} {v : Entry A}
    (h : extend e t u = some v) :
    ∃ s ∈ t, e u s.1 = true ∧ v = (u,listOf s) := by
  unfold extend at h
  cases hf : t.find? (fun v => e u v.1) with
  | none => simp [hf] at h
  | some s =>
    simp [hf] at h
    exact ⟨s,List.mem_of_find?_eq_some hf,List.find?_some (p := fun v : Entry A => e u v.1) hf,h.symm⟩

theorem extend_complete {e : A → A → Bool} {t : List (Entry A)} {u : A} {s : Entry A}
    (hm : s ∈ t) (ok : e u s.1 = true) : ∃ tail, extend e t u = some (u,tail) := by
  unfold extend
  cases h : t.find? (fun v => e u v.1) with
  | none => exact False.elim ((List.find?_eq_none.mp h s hm) ok)
  | some v => exact ⟨_,rfl⟩

theorem sound (vs : List A) (e : A → A → Bool) (t : A → Bool) (n : Nat)
    (v : Entry A) (h : v ∈ table vs e t n) : Path vs e t v.1 v.2 := by
  induction n generalizing v with
  | zero => simp [table] at h
  | succ n ih =>
    obtain ⟨u,hu,hh⟩ := List.mem_filterMap.mp h
    unfold one at hh
    split at hh
    · rename_i ht
      obtain rfl := Option.some.inj hh
      exact .last hu ht
    · obtain ⟨s,hs,he,rfl⟩ := extend_sound hh
      exact .next hu he (ih s hs)

theorem complete (vs : List A) (e : A → A → Bool) (t : A → Bool) (n : Nat)
    {u : A} {tail : List A} (route : Path vs e t u tail) (len : tail.length < n) :
    ∃ ys, (u,ys) ∈ table vs e t n := by
  induction n generalizing u tail with
  | zero => omega
  | succ n ih =>
    cases route with
    | last hu ht =>
      exact ⟨[],List.mem_filterMap.mpr ⟨u,hu,by simp [one,ht]⟩⟩
    | @next _ v rest hu he route =>
      by_cases ht : t u = true
      · exact ⟨[],List.mem_filterMap.mpr ⟨u,hu,by simp [one,ht]⟩⟩
      · obtain ⟨ys,hys⟩ := ih route (by simp at len; omega)
        obtain ⟨rs,hrs⟩ := extend_complete (s := (v,ys)) hys he
        exact ⟨rs,List.mem_filterMap.mpr ⟨u,hu,by simpa [one,ht] using hrs⟩⟩

def initEntry (many : Bool) (vs : List A) (e : A → A → Bool) (t : A → Bool) (n : Nat) :
    List (Entry A) :=
  if many then
    let prev := table vs e t n
    vs.filterMap (extend e prev)
  else vs.filterMap fun u => if t u then some (u,[]) else none

def answer (many : Bool) (vs : List A) (e : A → A → Bool) (src t : A → Bool) (n : Nat) :=
  (initEntry many vs e t n).find? fun w => src w.1

abbrev Good (many : Bool) (vs : List A) (e : A → A → Bool) (src t : A → Bool)
    (z : A) (tail : List A) := src z = true ∧ Path vs e t z tail ∧ (!tail.isEmpty) = many

theorem answer_sound {m : Bool} {vs : List A} {e : A → A → Bool} {s t : A → Bool} {n : Nat}
    {w : Entry A} (h : answer m vs e s t n = some w) : Good m vs e s t w.1 w.2 := by
  have src := List.find?_some (p := fun u : Entry A => s u.1) h
  have mem := List.mem_of_find?_eq_some h
  refine ⟨src,?_⟩
  cases m with
  | true =>
    obtain ⟨u,hu,he⟩ := List.mem_filterMap.mp mem
    obtain ⟨v,hv,ok,rfl⟩ := extend_sound he
    exact ⟨.next hu ok (sound vs e t n v hv),rfl⟩
  | false =>
    obtain ⟨u,hu,he⟩ := List.mem_filterMap.mp mem
    split at he
    · rename_i ht; obtain rfl := Option.some.inj he; exact ⟨.last hu ht,rfl⟩
    · contradiction

theorem answer_complete {m : Bool} {vs : List A} {e : A → A → Bool} {s t : A → Bool} {n : Nat}
    {u : A} {tail : List A} (h : Good m vs e s t u tail) (len : tail.length ≤ n) :
    (answer m vs e s t n).isSome = true := by
  obtain ⟨hs,route,hm⟩ := h
  have existsEntry : ∃ ys, (u,ys) ∈ initEntry m vs e t n := by
    cases route with
    | last hu ht =>
      obtain rfl : false = m := hm
      exact ⟨[],List.mem_filterMap.mpr ⟨u,hu,by simp [ht]⟩⟩
    | @next _ v rest hu edge route =>
      obtain rfl : true = m := hm
      obtain ⟨ys,hy⟩ := complete vs e t n route (by simp at len; omega)
      obtain ⟨rs,hr⟩ := extend_complete (s := (v,ys)) hy edge
      exact ⟨rs,List.mem_filterMap.mpr ⟨u,hu,hr⟩⟩
  obtain ⟨ys,hy⟩ := existsEntry
  unfold answer
  cases hf : (initEntry m vs e t n).find? (fun w => s w.1) with
  | none => exact False.elim ((List.find?_eq_none.mp hf (u,ys) hy) hs)
  | some _ => rfl
/-- 每轮至多为每个输入顶点保留一项，而非列出全部路径。 -/
theorem tableSize (vs : List A) (e : A → A → Bool) (t : A → Bool) (n : Nat) :
    (table vs e t n).length ≤ vs.length := by
  cases n with
  | zero => simp [table]
  | succ n => exact List.length_filterMap_le _ _

end DP
end R2.Interval
