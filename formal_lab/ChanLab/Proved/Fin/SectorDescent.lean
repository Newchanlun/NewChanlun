module

public import ChanLab.Proved.Fin.SectorDescent.Books

/-! 从叶回执得到任一层的验票与实际索引路径；固定权重的成分树深度不是走势级别。 -/

@[expose] public section

namespace ChanLab.Fin.SectorDescent.Tree
variable {N F : Type} {m : Nat} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def checkLeaves (p : N → Bool) : Tree N F → Bool
  | .leaf a => p a
  | .node _ _ ks => (List.finRange _).all fun i => checkLeaves p (ks i)

theorem checkLeaves_iff (p : N → Bool) (t : Tree N F) : checkLeaves p t = true ↔ t.All (fun a => p a = true) := by
  induction t with
  | leaf => rfl
  | node _ _ kids ih =>
    simp only [checkLeaves,All,List.all_eq_true,List.mem_finRange,forall_const,ih]

/-- 唯一需要逐一验的是成员叶；不合共同票返回 none。 -/
def walk? (s : PassSpec m) (v : N → Tape (Fin m) F) (t : Tree N F) : Option (List Nat × N) :=
  if checkLeaves (fun a => decide (s.Accept (v a))) t then some (walk s v t) else none

theorem walk?_sound (s : PassSpec m) (v : N → Tape (Fin m) F) (t : Tree N F) {p : List Nat × N}
    (h : walk? s v t = some p) :
    follows (fun u => s.nativeSig (quote v u) = s.nativeSig (quote v t)) t p := by
  unfold walk? at h
  split at h
  · rename_i hl
    cases h
    apply walk_sound
    have hleaves := (checkLeaves_iff _ t).mp hl
    simpa only [decide_eq_true_eq] using hleaves
  · contradiction
end ChanLab.Fin.SectorDescent.Tree
