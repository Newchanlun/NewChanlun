import DirectionalChain
import DirectionalPriority
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower ChanLab.Signal
open R2.Directional
namespace R2.Feedback
variable {P : Type _} [LinearOrder P]

/-- 补切和原块尾同样作为下次升层的本层切点；不是上一层标签。 -/
def ends (ms : List (Option Marked)) := ms.flatMap fun o =>
    o.toList.flatMap fun m => m.parts.map Part.stop

def localEnds (pol : CenterPolicy) (k : Nat) (s : Stage P) := ends (rowRead pol s.items k)

def project (s : Stage P) (cuts : List Nat) := cuts.map fun i => s.raw[i]?.getD 0

/-- 只有确认前缀参加升层；空行只有起点，正式 ascend 返回 none。 -/
def feed (pol : CenterPolicy) (k : Nat) (s : Stage P) :=
  (s.ascend .firstSegment (project s (0 :: localEnds pol k s))).map Prod.snd

/-- d=0 为原阶段；需要的任何一级尚空时不凭空造阶段。 -/
def travel (pol : CenterPolicy) (k : Nat) (s : Stage P) : Nat → Option (Stage P)
  | 0 => some s
  | d+1 => (feed pol k s).bind fun t => travel pol (k+1) t d

theorem empty_halts (pol : CenterPolicy) (k : Nat) (s : Stage P)
    (e : confirmedRow (carryNineRule CarryNineParams.default) k s.items = []) : feed pol k s = none := by
  simp [feed,project,localEnds,ends,rowRead,e,readPairs,Stage.ascend]

theorem flat_skips (xs : List (Seg P)) (a b : Nat) (q : Seg P)
    (eq : BlockRule.coarsen xs a b .firstSegment = some q) (flat : q.entry=q.exit) :
    sameTrend xs a b = none := by
  simp [sameTrend,target,eq,Seg.priceDir?,flat]

end R2.Feedback
