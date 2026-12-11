module
public import Chan.Audit.Separation.Fm82SecondBuy
public import Chan.Defs.Base.Instance
public import Chan.Defs.Level.Canonical
public import Mathlib.Data.Rat.Defs

@[expose] public section
namespace CutBridge
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Base Chan.Defs.Level Chan.Defs.Signal
open Chan.Audit.Separation.Fm82SecondBuy (bottomPrices sampleRule amplitude)

inductive World where | touch | gap | wide
  deriving DecidableEq, Repr
inductive Route where | split | join
  deriving DecidableEq, Repr

/-- 后八段原样复用 FM82；前八段的最后一枢只在校准臂上方分离。 -/
def vertices (w : World) : List ℚ :=
  ([45,50,46,52] : List ℚ) ++ (match w with
    | .touch => ([30,32,28,31] : List ℚ)
    | .gap => [32,34,30,33]
    | .wide => [32,34,30,33,15,27,29/2,28]) ++ bottomPrices
def lastMark : World → Nat | .wide => 20 | _ => 16
/-- 同一九摆形状，分别按入口和出口线性变价；上下镜像，各层沿用同一规则。 -/
def routeLeg (a b : ℚ) : List ℚ :=
  ([3,1,4,2,7,5,8,6,10] : List ℚ).map fun v => a + (b-a)*v/10
def quotes (w : World) : List ℚ :=
  let xs := vertices w
  [45] ++ (xs.zip xs.tail).flatMap (fun (a,b) => routeLeg a b) ++ [15]

def buildBase (ps : List ℚ) : AltSeq ℚ :=
  let bars : List (Bar ℚ) := ps.map fun p => ⟨p,p,le_rfl⟩
  let seq := ((klineOverlapBase ⟨.up⟩).build bars).seq
  ⟨seq.items.dropLast,seq.alternating.prefix (List.dropLast_prefix _)⟩

def base (w : World) := buildBase (quotes w)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
def lowerMarks (w : World) := (List.range (lastMark w+1)).map (9*·)
def marks (w : World) : Route → List Nat | .split => [0,8,lastMark w] | .join => [0,lastMark w]
def upperRaw (w : World) (r : Route) := (marks w r).map (9*·)

def tower (w : World) (r : Route) : LevelTower sampleRule .firstSegment (base w) :=
  ⟨⟨[⟨lowerMarks w,by cases w <;> decide +kernel,by cases w <;> decide +kernel,by cases w <;> decide +kernel⟩,
      ⟨upperRaw w r,by cases w <;> cases r <;> decide +kernel,by cases w <;> cases r <;> decide +kernel,by cases w <;> cases r <;> decide +kernel⟩],
      by cases w <;> cases r <;> decide +kernel⟩,by cases w <;> cases r <;> decide +kernel,
      by cases w <;> cases r <;> decide +kernel⟩

def fieldSeg (a b : ℚ) (i : Nat) : Seg ℚ :=
  ⟨if a < b then .up else .down, ⟨min a b,max a b,(min_le_left _ _).trans (le_max_left _ _)⟩,
  ⟨9*i,9*(i+1),by omega⟩,a,b,⟨min_le_left _ _,le_max_left _ _⟩,⟨min_le_right _ _,le_max_right _ _⟩⟩
def steps (w : World) := ((vertices w).zip (vertices w).tail).zipIdx.map fun ((a,b),i) => fieldSeg a b i

def stageShape (w : World) (r : Route) : Bool :=
  (tower w r).stages?.any fun (lv,_) =>
    lv[1]?.any fun (s,cuts) => decide (s.items = steps w ∧ cuts = marks w r ∧ s.raw = lowerMarks w)
def endsOK (xs : List (Seg ℚ)) (k : Nat) (cs : List Nat) : Bool :=
  ((cs.zip cs.tail).zipIdx).all fun ((i,j),n) =>
    sampleRule.confirmed k (xs.take j) (cs.take n).reverse i j &&
    sampleRule.confirmed k xs (cs.take n).reverse i j

theorem market (w : World) (r : Route) :
    (quotes w).length = 9 * lastMark w + 2 ∧ (quotes w).all (0 < ·) = true ∧
    (base w).items.length = 9 * lastMark w ∧ ValidDecomp (tower w r) = true ∧ stageShape w r = true ∧
    endsOK (base w).items 0 (lowerMarks w) = true ∧ endsOK (steps w) 1 (marks w r) = true ∧
    (∀ p ∈ (base w).items.zipIdx, p.1.source.first = p.2 ∧ p.1.source.last = p.2+1 ∧
      (quotes w)[p.2]? = some p.1.entry ∧ (quotes w)[p.2+1]? = some p.1.exit) := by
  cases w <;> cases r <;> decide +kernel

theorem clock (w : World) :
    let n := 9 * lastMark w
    ((buildBase ((quotes w).take (n+1))).items.length,(base w).items.length) = (n-1,n) ∧
    (quotes w)[n]? = some 14 ∧ (quotes w)[n+1]? = some 15 ∧
    (∀ t : Fin (n+1), (buildBase ((quotes w).take (t.val+1))).items.length < n) ∧
    (buildBase ((quotes w).take 73)).items.length = 71 ∧
    (buildBase ((quotes w).take 74)).items = (base w).items.take 72 ∧
    (∀ t : Fin 73, (buildBase ((quotes w).take (t.val+1))).items.length < 72) := by
  cases w <;> decide +kernel
end CutBridge
