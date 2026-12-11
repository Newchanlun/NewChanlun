import ChanLab.Proved.Base.TernaryResidual

open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
open ChanLab.Base.TernaryResidual

namespace TernaryControls

example (i j : Nat) : (∀ z : List RawBar,
    (rows ⟨.up⟩ .preferEarlier (period i ++ z)).isEmpty =
    (rows ⟨.up⟩ .preferEarlier (period j ++ z)).isEmpty) ↔ min i 11 = min j 11 :=
  periods_iff i j

example (n : Nat) : ¬RightEq (period 10 ++ [upperInterval]) (period n) := mixed_outside n

def marks (w : List RawBar) := (rows ⟨.up⟩ .preferEarlier w).map fun s => (s.a.dir,s.endedBy.isSome)
example : [period 10,period 11,period 10++[upperInterval,point 0],period 11++[upperInterval,point 0]].map marks =
    [[(.down,false)],[(.down,false)],[],[(.down,false)]] := by decide +kernel

def endpoints (xs : List RawBar) := (penPivots oldPenRule (klineNormalize ⟨.up⟩ xs) .preferEarlier).map
  fun x => (x.center,x.extreme)
example : endpoints (period 10++[upperInterval,point 0]) = [(1,1),(6,0),(19,2)] ∧
    endpoints (period 11++[upperInterval,point 0]) = [(1,1),(6,0),(11,1),(16,0),(21,2)] := by
  decide +kernel

-- 已封时钟先去掉待定合并棒；在这一步之前，预览的下降不能签发永久非空证书。
def falls (w : List RawBar) (sealedOnly : Bool) :=
  let ks := klineNormalize ⟨.up⟩ w
  let ds := scanLocalFractals (if sealedOnly then ks.dropLast else ks)
  let step := penPivots.stepPivots (fun a b => decide (ValidPenPair oldPenRule ks a b))
  (ds.zipIdx.map fun (x,i) =>
    let s := (ds.take i).foldl step []
    (x.center,s.length,(step s x).length)).filter fun (_,before,after) => after < before

def preview : List RawBar := (List.replicate 11 [point 1,point 0]).flatten ++ [point 2,point 0]
example : falls preview false = [(22,5,4)] ∧ falls preview true = [] ∧
    falls (preview ++ [point 1]) true = [(22,5,4)] := by decide +kernel

example (tie : PenTiePolicy) (z : List RawBar) :
    emptyAt ⟨.up⟩ tie ((preview ++ [point 1]) ++ z) = false := by
  apply sealed_nonempty
  apply sealedStep_sound _ _ 21 22 5 4 _ (by decide) (by decide)
  decide +kernel

def shallow : List RawBar := (List.replicate 8 [point 0,point 1]).flatten ++ [point 0,point 2,point 0,point 1]
example : falls shallow true = [(17,4,3)] ∧ observe shallow = true := by decide +kernel

-- 单步探查至多三帧；并不把实际栈裁成三帧。
example :
    let s := Fold.stack oldPenRule (klineNormalize ⟨.up⟩ (period 24))
    (s.length,s.head?.map fun c => c.first.2.length) = (10,some 9) := by decide +kernel

end TernaryControls
