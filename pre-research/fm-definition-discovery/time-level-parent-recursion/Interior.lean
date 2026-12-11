import Native
namespace Reach
open Cross Chan.Defs.Level ChanLab.Tower

/-- 先发出两个真正的祖块：[0,9)、[9,18)。切点 18 对应源拍 162。
    这 162 片后又回到 8，下一片严格向下，可以原样连接阶梯的第一个点。 -/
def prelude : List Q := (List.range 162).map (fun i => if i%2=0 then 8 else 4)
def interior (k t : Nat) := readTape (feed initial ((prelude ++ quotes k t).drop 4))

def firstTwo : List Block :=
  [⟨0,9,false,0,81,4,8,8,4⟩,⟨9,18,true,81,162,4,8,4,8⟩]

def insideOK (t : Nat) : Bool :=
  (interior 10 t).any fun r =>
    r.lowerOK && r.realSeams &&
    r.parentCuts == 0 :: ((List.range 18).map (fun h => 9*(h+1)) ++ (stops 10 t).map (162+·)) &&
    r.second == (if t=8 then [9,18,38] else [9,18]) &&
    r.upperRaw == (if t=8 then [0,81,162,352] else [0,81,162]) &&
    r.upper == (if t=8 then firstTwo ++ [⟨18,38,false,162,352,3,57,8,56⟩] else firstTwo)
#guard insideOK 7 && insideOK 8
#eval [7,8].map fun t => (interior 10 t).map fun (r : Receipt) => (r.lowerLen,r.parents.length,r.second,r.upperRaw)
end Reach
