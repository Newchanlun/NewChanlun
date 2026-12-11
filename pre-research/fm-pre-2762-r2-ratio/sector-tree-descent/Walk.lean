import Descent
namespace SectorTree.Tree
variable {I N F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [DecidableEq I] (s : PassSpec I)
def bit (v : Tape I F) := decide (0 ≤ s.delta v)
def firstMatching {n} (w : Fin (n+1) → F) (hw : ∀ i,0<w i) (f : Fin (n+1) → Tape I F) :
    {i // bit s (f i) = bit s (basket w f)} := by
  let b := fun i => bit s (f i) == bit s (basket w f)
  have ex : ∃ j ∈ List.finRange (n+1), b j = true := by
    obtain ⟨i,hi⟩ := matchingChild s hw f
    exact ⟨i,List.mem_finRange i,by simp [b,bit,hi]⟩
  exact match h : (List.finRange (n+1)).find? b with
    | none => False.elim (by obtain ⟨i,hm,hb⟩ := ex; exact List.find?_eq_none.mp h i hm hb)
    | some k => ⟨k,beq_iff_eq.mp (show b k = true from List.find?_some h)⟩
def walk (v : N → Tape I F) : Tree N F → List Nat × N
  | .leaf a => ([],a)
  | .node w h kids =>
    let i := (firstMatching s w h (fun j => quote v (kids j))).val
    let r := walk v (kids i)
    (i.val :: r.1,r.2)

def follows (G : Tree N F → Prop) : Tree N F → List Nat × N → Prop
  | t@(.leaf a), (path,name) => path=[] ∧ a=name ∧ G t
  | t@(.node _ _ kids), (path,name) => G t ∧ ∃ i rest, path=i.val::rest ∧ follows G (kids i) (rest,name)

/-- The recorded child indices and stock returned by the search all visit the same native signature. -/
theorem walk_sound (v : N → Tape I F) (t : Tree N F) (ha : t.All (fun a => s.Accept (v a))) :
    follows (fun u => s.native (quote v u) = s.native (quote v t)) t (walk s v t) := by
  induction t with
  | leaf a => exact ⟨rfl,rfl,rfl⟩
  | node w hw kids ih =>
    let f := fun i => quote v (kids i)
    let ch := firstMatching s w hw f
    let i := ch.val
    have h1 : s.Accept (f i) := lifted s v _ (ha i)
    have h2 : s.Accept (basket w f) := lifted s v (.node w hw kids) ha
    have bb : bit s (f i) = bit s (basket w f) := ch.property
    have eq : s.native (f i) = s.native (basket w f) := by
      rw [s.authentic h1,s.authentic h2]
      have e := decide_eq_decide.mp bb
      simp only [PassSpec.pick,e]
    refine ⟨rfl,i,(walk s v (kids i)).1,rfl,?_⟩
    change follows (fun u => s.native (quote v u) = s.native (basket w f)) (kids i) (walk s v (kids i))
    rw [← eq]
    exact ih i (ha i)
end SectorTree.Tree
