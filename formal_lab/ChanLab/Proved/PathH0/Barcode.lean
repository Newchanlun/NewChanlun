module

public import ChanLab.Proved.PathH0.Recover
public import ChanLab.Proved.PathH0.Components
public import ChanLab.Proved.PathH0.Lifetime

/-! 路径条码的公开入口。两个分离见证分别检验穿越次序和端部修正。 -/

@[expose] public section

open ChanLab.PathH0

namespace ChanLab.PathH0.Check

def side := gap (l := 1) (h := 5) (by decide) true true
def a := [2,0,6,1,5,2,4]
def b := [2,0,6,2,5,1,4]
def locations (w : List Nat) (x : Nat) := (w.zipIdx.filter fun p => p.1 == x).map Prod.snd

/-- 两条路径具有相同端点、首步、全局极值位置及有限条，跨隙字却不同。 -/
theorem collision :
    a.head? = b.head? ∧ a.getLast? = b.getLast? ∧ a.take 2 = b.take 2 ∧
    locations a 0 = [1] ∧ locations b 0 = [1] ∧ locations a 6 = [2] ∧ locations b 6 = [2] ∧
    (Tree.build 2 a.tail).bars = [(1,6),(2,5)] ∧
    (Tree.build 2 b.tail).bars = [(1,6),(2,5)] ∧
    side.word a = [true,false,true,false] ∧ side.word b = [true,false,true] := by
  decide +kernel

/-- HLH 没有完整 LHL，两个方向却各发生一次穿越。 -/
theorem lowOnly :
    let x := [3,0,3]
    let w := (gap (l := 1) (h := 2) (by decide) true true).word x
    (Tree.build 3 [0,3]).bars = [] ∧ w = [false,true,false] ∧
    Word.lhl w = 0 ∧ min (Word.pairs true w) (Word.pairs false w) = 1 := by
  decide +kernel

end ChanLab.PathH0.Check
