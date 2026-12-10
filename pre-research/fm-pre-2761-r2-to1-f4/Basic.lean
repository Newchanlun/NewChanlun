import ChanLab.Proved.Option.RatioStructIso
import ChanLab.Proved.Signal.OptionCounterexampleCases

namespace FinF4
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Option.Ratio ChanLab.Tower ChanLab.Signal
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

def Sa : List ℚ := [10,11,201/20,13,12]
def Oa : List ℚ := [3/2,12/5,27/20,21/5,31/10]
def Sb : List ℚ := [100,120,101,140,130]
def Ob : List ℚ := [15,34,14,52,41]
def Va (t : Nat) (s : ℚ) : ℚ := max (s-9) 0 + (5-(t:ℚ))/10
def Vb (t : Nat) (s : ℚ) : ℚ := s-90+5-(t:ℚ)
abbrev segs := segsOfPts (P:=ℚ)
def prices (f : Nat → ℚ → ℚ) (ss : List ℚ) := ss.zipIdx.map fun (s,t) => f t s
theorem pricingA : prices Va Sa = Oa := by decide +kernel
theorem pricingB : prices Vb Sb = Ob := by decide +kernel
theorem strictA : Sa.Nodup ∧ Oa.Nodup ∧ Sa[0] < Sa[2] ∧ Oa[2] < Oa[0] := by decide +kernel
theorem strictB : Sb.Nodup ∧ Ob.Nodup ∧ Sb[0] < Sb[2] ∧ Ob[2] < Ob[0] := by decide +kernel

def proj (v : List ℚ) := (walkRow RRule.{0} 0 (segs v) [] 0,
  (greedyCenters .maxExt (segs v) 0 3).map (fun z => (z.start,z.stop)))
theorem cutsAndCenters :
    proj Sa = ([3], [(0,3)]) ∧ proj Oa = ([3], [(0,3)]) ∧
    proj Sb = ([3], [(0,3)]) ∧ proj Ob = ([3], [(0,3)]) := by decide +kernel

private theorem notSameAt02 {xs ys : List (Seg ℚ)} {a b c d : Seg ℚ}
    (ha : xs[0]? = some a) (hb : xs[1]? = some b)
    (hc : ys[0]? = some c) (hd : ys[1]? = some d)
    (h : segEnd a 2 ≤ segEnd b 3) (h' : ¬segEnd c 2 ≤ segEnd d 3) :
    ¬ SameSegOrderType xs ys := by
  intro hyp
  exact h' ((hyp.2.2 0 1 a b c d ha hb hc hd 2 3).mp h)
theorem notSamea : ¬ SameSegOrderType (segs Sa) (segs Oa) :=
  notSameAt02 (a:=(segs Sa)[0]) (b:=(segs Sa)[1]) (c:=(segs Oa)[0]) (d:=(segs Oa)[1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
theorem notSameb : ¬ SameSegOrderType (segs Sb) (segs Ob) :=
  notSameAt02 (a:=(segs Sb)[0]) (b:=(segs Sb)[1]) (c:=(segs Ob)[0]) (d:=(segs Ob)[1])
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
end FinF4
