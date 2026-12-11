module
public import ChanLab.Proved.Signal.NT17Reversal.Tape

@[expose] public section
namespace Technical
open Chan.Defs Chan.Defs.Order Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level
open ChanLab.Signal.NT17Reversal (history)
-- 与 #2784 Xidx.Tape 的点 K、插值、笔入口逐式相同。
def point (p : ℚ) : Bar ℚ := ⟨p,p,le_rfl⟩
def line (a b : ℚ) (n : Nat) := (List.range n).map fun i => a+(b-a)*i/n
def pens (p : List ℚ) := parsePens oldPenRule (klineNormalize ⟨.up⟩ (p.map point))
/-- 定尺三笔到达下一控制价，两个内部转折仅离终点 2/16、3/16。 -/
def leg (a b : ℚ) : List ℚ :=
  let δ : ℚ := if a < b then 1/16 else -1/16
  let x := b-2*δ
  let y := b-3*δ
  line a x 4 ++ line x y 4 ++ line y b 4

def quotes : List ℚ :=
  [39] ++ line 39 40 3 ++ (history.zip history.tail).flatMap (fun (a,b) => leg a b) ++
  [32,32-1/16]
def norm (p : List ℚ) := klineNormalize ⟨.up⟩ (p.map point)
def trace (p : List ℚ) := segmentTrace .main (pens p) 0
def closedCount (p : List ℚ) := ((trace p).takeWhile (·.endedBy.isSome)).length
def closed (p : List ℚ) : AltSeq ℚ :=
  let full := ((segmentBase ⟨.up⟩ oldPenRule 0 .main).build (p.map point)).seq
  let n := closedCount p
  ⟨full.items.take n, full.alternating.prefix (List.take_prefix _ _)⟩
def spanRead (s : Seg ℚ) := (s.source.first,s.source.last,s.entry,s.exit,s.range.lo,s.range.hi)
end Technical
