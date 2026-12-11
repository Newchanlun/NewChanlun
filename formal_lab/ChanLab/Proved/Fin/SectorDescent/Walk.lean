module

public import ChanLab.Proved.Fin.SectorDescent.Tree

/-! 取首个同侧孩子，返回索引串和股票名；follows 同时约束这两者与每个中间节点。 -/

@[expose] public section

namespace ChanLab.Fin.SectorDescent.Tree
variable {N F : Type} {m : Nat} [Field F] [LinearOrder F] [IsStrictOrderedRing F] (s : PassSpec m)
def bit (v : Tape (Fin m) F) := decide (0 ≤ s.delta v)
def firstMatching {n : Nat} (w : Fin (n+1) → F) (hw : ∀ i,0<w i) (f : Fin (n+1) → Tape (Fin m) F) :
    {i // bit s (f i) = bit s (basket w f)} := by
  let b := fun i => bit s (f i) == bit s (basket w f)
  have ex : ∃ j ∈ List.finRange (n+1), b j = true := by
    obtain ⟨i,hi⟩ := matchingChild s hw f
    exact ⟨i,List.mem_finRange i,by simp [b,bit,hi]⟩
  exact match h : (List.finRange (n+1)).find? b with
    | none => False.elim (by obtain ⟨i,hm,hb⟩ := ex; exact List.find?_eq_none.mp h i hm hb)
    | some k => ⟨k,beq_iff_eq.mp (show b k = true from List.find?_some h)⟩
def walk (v : N → Tape (Fin m) F) : Tree N F → List Nat × N
  | .leaf a => ([],a)
  | .node w h kids =>
    let i := (firstMatching s w h (fun j => quote v (kids j))).val
    let r := walk v (kids i)
    (i.val :: r.1,r.2)

def follows (G : Tree N F → Prop) : Tree N F → List Nat × N → Prop
  | t@(.leaf a), (path,name) => path=[] ∧ a=name ∧ G t
  | t@(.node _ _ kids), (path,name) => G t ∧ ∃ i rest, path=i.val::rest ∧ follows G (kids i) (rest,name)

/-- 同侧是逐层结论，不要求两份目标签名不同；等号落闭侧。 -/
theorem walk_side (v : N → Tape (Fin m) F) (t : Tree N F) :
    follows (fun u => bit s (quote v u) = bit s (quote v t)) t (walk s v t) := by
  induction t with
  | leaf a => exact ⟨rfl,rfl,rfl⟩
  | node w hw kids ih =>
    let f := fun i => quote v (kids i)
    let j := firstMatching s w hw f
    refine ⟨rfl,j.val,(walk s v (kids j.val)).1,rfl,?_⟩
    change follows (fun u => bit s (quote v u) = bit s (basket w f)) (kids j.val) _
    exact (congrArg (fun b => follows (fun u => bit s (quote v u) = b) (kids j.val) (walk s v (kids j.val))) j.property).mp (ih j.val)

theorem walk_sound (v : N → Tape (Fin m) F) (t : Tree N F) (ha : t.All (fun a => s.Accept (v a))) :
    follows (fun u => s.nativeSig (quote v u) = s.nativeSig (quote v t)) t (walk s v t) := by
  induction t with
  | leaf a => exact ⟨rfl,rfl,rfl⟩
  | node w hw kids ih =>
    let f := fun i => quote v (kids i)
    let ch := firstMatching s w hw f
    let i := ch.val
    have h1 : s.Accept (f i) := lifted s v _ (ha i)
    have h2 : s.Accept (basket w f) := lifted s v (.node w hw kids) ha
    have bb : bit s (f i) = bit s (basket w f) := ch.property
    have eq : s.nativeSig (f i) = s.nativeSig (basket w f) := by
      rw [s.authentic h1,s.authentic h2]
      have e := decide_eq_decide.mp bb
      simp only [PassSpec.pick,e]
    refine ⟨rfl,i,(walk s v (kids i)).1,rfl,?_⟩
    change follows (fun u => s.nativeSig (quote v u) = s.nativeSig (basket w f)) (kids i) (walk s v (kids i))
    rw [← eq]
    exact ih i (ha i)
/-- 沿原索引串更换读出；只需各已验节点的局部读出关系，不重选股票或路径。 -/
theorem followsMap {G H : Tree N F → Prop} (t : Tree N F) (p : List Nat × N)
    (convert : t.EveryNode (fun u => G u → H u)) (h : follows G t p) : follows H t p := by
  induction t generalizing p with
  | leaf a => exact ⟨h.1,h.2.1,convert h.2.2⟩
  | node _ _ _ ih =>
    obtain ⟨h,i,r,e,sub⟩ := h
    exact ⟨convert.1 h,i,r,e,ih i _ (convert.2 i) sub⟩

/-- 成员叶过票就够：沿 walk 真正返回的路径消费任意与已验纯签名相符的读数。 -/
theorem walk_readout {A : Type} (v : N → Tape (Fin m) F) (t : Tree N F)
    (ha : t.All (fun a => s.Accept (v a))) (read : Tape (Fin m) F → A)
    (view : ChanLab.Base.SegmentCut.Signature → A) (ok : ∀ u, s.Accept u → read u = view (s.nativeSig u)) :
    follows (fun u => read (quote v u) = read (quote v t)) t (walk s v t) := by
  apply followsMap t _ _ (walk_sound s v t ha)
  have root := ok _ (lifted s v t ha)
  suffices aux : ∀ u : Tree N F, u.All (fun a => s.Accept (v a)) →
      u.EveryNode (fun b => s.nativeSig (quote v b) = s.nativeSig (quote v t) → read (quote v b) = read (quote v t)) from aux t ha
  intro u
  induction u with
  | leaf a => exact fun hx h => (ok _ hx).trans ((congrArg view h).trans root.symm)
  | node w hw k ih =>
    intro hx
    exact ⟨fun h => (ok _ (lifted s v _ hx)).trans ((congrArg view h).trans root.symm),
      fun i => ih i (hx i)⟩

end ChanLab.Fin.SectorDescent.Tree
