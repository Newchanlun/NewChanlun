import Layout
namespace KernelBridge
open Cross Causal Reach Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level ChanLab.Tower
def warm : Group := ⟨draw 0 false 8 warm9.tail,0,6,(4,8)⟩
def jump : Group := ⟨draw 9 true 4 leap9,0,8,(3,17)⟩
def stair (n : Nat) (q : Q) : Group := ⟨draw n false q (step10 q),1,q+4,(q-1,q+5)⟩
def flat (n : Nat) (q : Q) (down : Bool) : Group :=
  ⟨draw n (!down) q (flat9 q down),0,q,(q-1,q+1)⟩

private theorem every_warm : ∀ v ∈ warm.leaves, v.range.lo ≤ warm.pivot ∧ warm.pivot ≤ v.range.hi := by
  decide +kernel
theorem warm_ok : Fits warm := by
  exact ⟨Or.inl rfl,rfl,by decide, every_warm,by decide +kernel⟩
theorem jump_ok : Fits jump := by
  exact ⟨Or.inl rfl,rfl,by decide,by decide +kernel,by decide +kernel⟩

private theorem mn (q a b : Q) : min (q+a) (q+b) = q+min a b := by
  by_cases h : a≤b <;> simp [min_def,h]
private theorem mx (q a b : Q) : max (q+a) (q+b) = q+max a b := by
  by_cases h : a≤b <;> simp [max_def,h]
private theorem mnL (q a : Q) : min q (q+a) = q+min 0 a := by simpa using mn q 0 a
private theorem mnR (q a : Q) : min (q+a) q = q+min a 0 := by simpa using mn q a 0
private theorem mxL (q a : Q) : max q (q+a) = q+max 0 a := by simpa using mx q 0 a
private theorem mxR (q a : Q) : max (q+a) q = q+max a 0 := by simpa using mx q a 0

set_option linter.unusedSimpArgs false
macro "wave" : tactic =>
  `(tactic| (simp [stair,flat,step10,flat9,draw,seg,Seg.ofBounds,envelope,hullInterval,
        good,rising,finish,sub_eq_add_neg, mn,mx,mnL,mnR,mxL,mxR] <;>
      norm_num [mn,mx,mnL,mnR,mxL,mxR,min_def,max_def] <;>
      (repeat' apply And.intro) <;> linarith))

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
theorem stair_ok (n : Nat) (q : Q) : Fits (stair n q) := by
  refine ⟨Or.inr rfl,rfl,?_,?_,?_⟩
  · intros; wave
  · simp only [stair,step10,draw,List.drop_succ_cons,List.drop_zero]
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> wave
  · wave

theorem flat_ok (n : Nat) (q : Q) (down : Bool) : Fits (flat n q down) := by
  cases down <;> refine ⟨Or.inl rfl,rfl,(by intro e; cases e),?_,?_⟩
  all_goals first | (intro v hv
                     simp [flat,flat9,draw] at hv
                     rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> wave) | wave

theorem stair_move (n : Nat) (q : Q) {t xs} (ht : Held t xs n false q) :
    Held (feed t (step10 q)) (xs++(stair n q).leaves) (n+10) false (q+4) := by
  apply follow ht (qs := step10 q)
  wave

theorem flat_move (n : Nat) (q : Q) (down : Bool) {t xs} (ht : Held t xs n (!down) q) :
    Held (feed t (flat9 q down)) (xs++(flat n q down).leaves) (n+9) down q := by
  cases down <;> apply follow ht <;> wave

def boot := feed initial ((warm9++leap9).drop 4)
theorem boot_held : Held boot (warm.leaves++jump.leaves) 18 false 16 := by
  constructor <;> decide +kernel
end KernelBridge
