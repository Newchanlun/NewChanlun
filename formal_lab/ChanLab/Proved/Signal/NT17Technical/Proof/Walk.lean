module
public import ChanLab.Proved.Signal.NT17Technical.Tape
@[expose] public section
namespace ChanLab.Signal.NT17Technical.Proof
open Chan.Defs Chan.Defs.Base
theorem firstPrefix {l r : List (Pen ℚ)} {out : Nat × SegTermKind × Nat × Pen ℚ × Nat}
    (h : l.inits.findSome? atTimeMain = some out) :
    (l ++ r).inits.findSome? atTimeMain = some out := by
  rw [List.inits_append,List.findSome?_append,h]; rfl
/-- 把一次成功的正式游走投回原笔坐标。两处编辑计数均为零，故复合坐标恰好前进三笔。 -/
theorem walk_step (orig rest after : List (Pen ℚ)) (off fuel k : Nat) (head : Pen ℚ) (g : Segment ℚ)
    (h : rest.inits.findSome? atTimeMain = some (3,.noGap,k,head,0))
    (edit : editConfirmOnce k (head :: rest.drop 4) = (after,0))
    (out : segmentOfPens off (some .noGap) ((orig.drop off).take 3) = some g) :
    segmentTrace.walkMain orig (off + ·) rest (fuel+1) =
      g :: segmentTrace.walkMain orig ((off+3) + ·) after fuel := by
  rw [segmentTrace.walkMain.eq_2,h]
  simp only [↓reduceIte,Nat.sub_zero,List.drop_zero,edit,Nat.add_zero,Nat.add_sub_cancel_left,out,ite_self]
  simp only [Nat.add_assoc]
end ChanLab.Signal.NT17Technical.Proof
