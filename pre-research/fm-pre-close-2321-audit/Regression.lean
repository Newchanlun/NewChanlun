import Chan.Defs.Base.Instance
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
namespace Regression
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
def bars (rows : List (Int × Int)) : List (Bar Int) :=
  rows.map fun (lo, hi) => ⟨lo, max lo hi, le_max_left _ _⟩

def abars (xs : List (Bar Int)) : List (MergedBar Int) :=
  xs.zipIdx.map fun (b, i) => MergedBar.singleton b i

def dual {P : Type _} [LinearOrder P] (b : Bar P) : Bar (OrderDual P) :=
  ⟨OrderDual.toDual b.hi, OrderDual.toDual b.lo, b.ordered⟩

def view {P : Type _} [LinearOrder P] (s : Seg P) : Dir × P × P × Nat × Nat :=
  (s.dir, s.range.lo, s.range.hi, s.source.first, s.source.last)

def aview (p : Pen Int) : Dir × Int × Int × Nat × Nat :=
  (p.dir, p.range.lo, p.range.hi, p.source.first, p.source.last)

def w1 := bars [(10,20),(12,18),(11,19)]
def point (x : Int) : Bar Int := ⟨x, x, le_refl _⟩

def equalTriple := (bars [(0,10)])[0]'(by decide)
def w2b := bars [(0,5),(2,10),(3,8)]
def w3 := bars [(2,12),(0,10),(3,13),(1,11)]
def w3a := scanLocalFractals (abars w3)
def w3f₁ := w3a[0]'(by decide)
def w3f₂ := w3a[1]'(by decide)
def w4 := bars [(2,5),(0,3),(1,6),(7,10),(9,13),(8,12)]
def w5a := bars [(12,22),(10,20),(11,21),(4,14),(8,18),(14,24),(12,22)]
def w5aa := scanLocalFractals (abars w5a)
def w5b := bars [(12,22),(10,20),(12,22),(11,23),(8,28),(10,30),(8,28)]
def w5ba {P : Type _} [LinearOrder P] (bs : List (Bar P)) :=
  scanLocalFractals (bs.zipIdx.map fun (b, i) => MergedBar.singleton b i)
def w6a := bars [(0,5),(2,10),(1,8)]
def w6b := bars [(4,6),(0,2),(3,5),(6,8),(9,11),(12,14),(10,12),(8,10),(6,8),(4,6),
  (8,10),(12,14),(16,18),(20,22),(18,20)]
def w6ba := scanLocalFractals (abars w6b)
instance {α : Type _} [DecidableEq α] (xs ys : List α) : Decidable (xs.Sublist ys) :=
  decidable_of_iff (xs.isSublist ys) List.isSublist_iff_sublist
def w7a := bars [(2,12),(0,10),(1,11),(2,12),(1,11),(0,10),(1,11),(2,12),(3,13),(4,14),(3,13)]
def w7b := bars [(18,19),(19,20),(16,18),(14,16),(12,14),(10,12),(15,18),(23,25),(20,22),
  (17,19),(14,16),(12,13),(14,15)]
def w7c := bars [(2,4),(0,2),(8,10),(13,15),(11,13),(9,11),(7,9),(5,7),(9,11),(12,14),
  (15,17),(18,20),(16,18)]
def w7ca := scanLocalFractals (abars w7c)
def w8a := bars [(0,10),(2,12)]
def w8b := bars [(2,12),(0,10),(3,13),(1,11),(4,14),(6,16)]
def singletonSpan (i : Nat) : Span := ⟨i,i,Nat.le_refl _⟩

def w10 :=
  ((bars [(10,20),(5,15),(12,14)]).zipIdx).map fun (r,i) => (r, singletonSpan (2*i+1))

def w10a := stdFeatureSeq .up (w10.map fun (r,s) => ⟨r,s⟩)
def pivotCandles (start : Dir) (value : Int) : List (Bar Int) :=
  let wing := point (if start = .up then value + 1 else value - 1)
  [wing, point value, wing]

def aPens (prices : List Int) : List (Pen Int) :=
  let fs := (prices.zipIdx).flatMap fun (x,i) =>
    let bs := (pivotCandles (if i % 2 = 0 then .up else .down) x).zipIdx (4*i)
    scanFractalsFrom (4*i) (bs.map fun (b,j) => MergedBar.singleton b j)
  match fs with
  | [] => []
  | f :: rest => connectPivots ⟨f,none,by simp⟩ rest

def w9 : List Int := [0,10,5,20,10,18,12]
def w11 : List Int := [10,20,0,10]
def w12a : List Int := [10,20,5,15,2]
def w12b : List Int := [0,15,10,30,20,30,19,25,21,28]
def w12c : List Int := [0,20,10,15,5,14,12,18,10,13,8]
def w13 := ([11,10,12,14,17,20,16,12,8,5,7,9,12,15,12,9,5,2,3] : List Int).map point
def w14 := bars [(10,20),(12,18),(11,19),(12,20),(11,19),(12,20)]
def w15 := bars [(10,20),(10,25),(10,18)]
def w16aa : List (Tick Int) := [⟨0,10⟩,⟨1,10⟩,⟨2,15⟩]
def w16ab : List (Tick Int) := [⟨0,10⟩,⟨1,15⟩,⟨2,15⟩,⟨3,12⟩]
def segs (cfg : SegRuleConfig) (xs : List Int) := (parseSegments cfg (aPens xs) 0).items.map view

theorem w1_ok : (klineNormalize ⟨.up⟩ w1).length = 2 ∧ (klineNormalize ⟨.down⟩ w1).length = 2 := by decide
theorem w2_ok : classifyTriple equalTriple equalTriple equalTriple = none ∧
    classifyTriple (dual equalTriple) (dual equalTriple) (dual equalTriple) = none ∧
    classifyTriple w2b[0] w2b[1] w2b[2] = none := by decide
theorem w3_ok : ¬ (w3f₁.kind ≠ w3f₂.kind ∧ w3f₁.first + 3 ≤ w3f₂.first) := by decide
theorem w3_empty : IsEmpty {r : RetainedFractal Int // r.pivot = w3f₂ ∧ r.previous = some w3f₁} := by
  constructor
  rintro ⟨r,h,v⟩
  exact w3_ok (h ▸ r.separated w3f₁ (by simp [v]))
theorem w4_ok : (parsePens disjointFractalPenRule (abars w4)).length = 0 ∧
    (parsePens (disjointFractalPenRule ⟨3,0,false⟩) (abars w4)).length = 1 := by decide
theorem w5_ok : ¬ ValidPenPair oldPenRule (abars w5a) w5aa[0] w5aa[3] ∧
    ¬ ValidPenPair oldPenRule [] (w5ba w5b)[0] (w5ba w5b)[1] ∧
    ¬ ValidPenPair oldPenRule [] (w5ba (w5b.map dual))[0] (w5ba (w5b.map dual))[1] := by decide
theorem w6_ok : ¬ ValidPenDecomp oldPenRule (abars w6a) [] ∧
    ¬ ValidPenDecomp oldPenRule (abars w6b) [w6ba[0],w6ba[3]] := by decide
theorem w7a_ok : (parsePens oldPenRule (abars w7a)).map aview = [(.up,0,14,1,9)] ∧
    (parsePens oldPenRule (abars w7a) .preferLater).map aview = [(.up,0,14,5,9)] := by decide
theorem w7b_ok : (parsePens oldPenRule (abars w7b)).map aview = [(.down,12,25,7,11)] := by decide
theorem w7c_ok : ValidPenDecomp oldPenRule (abars w7c) [w7ca[0],w7ca[3]] ∧
    ValidPenDecomp oldPenRule (abars w7c) [w7ca[1],w7ca[2],w7ca[3]] ∧
    (parsePens oldPenRule (abars w7c)).map aview = [(.up,0,20,1,11)] := by exact ⟨by decide,by decide,by rfl⟩
theorem w8_ok : penOnlineState oldPenRule (abars w8a) = none ∧
    penOnlineState oldPenRule (abars w8b) = some ⟨.up,.extending⟩ := by decide
theorem w10_ok : w10a = [⟨(bars [(12,20)])[0], ⟨1,5,by decide⟩⟩] := by decide
theorem w9_11_12_ok : segs .main w9 = [(.up,0,20,1,21)] ∧
    segs ⟨.anyThreePens,.eachTurningPoint⟩ w9 = [(.up,0,20,1,13),(.down,10,20,13,25)] ∧
    segs ⟨.thirdPenBreaksFirst,.extremeVertex⟩ w12c = [(.up,0,20,1,37)] ∧
    (segmentOfPens 0 none (aPens w11)).isSome = false ∧
    segs .main w12a = [(.up,5,20,1,13)] ∧ segs .main w12b = [(.up,0,30,1,37)] ∧
    segs .main w12c = [(.up,0,20,1,37)] := by exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem w13_ok : ((segmentBase (P := Int) ⟨.up⟩).build w13).seq.items.map view =
    [(.up,5,20,1,13)] := by decide
theorem w14_15_ok : ((fractalDirectBase (P := Int) ⟨.up⟩).build w14).seq.items.length = 2 ∧
    ((fractalDirectBase (P := Int) ⟨.down⟩).build w14).seq.items.length = 1 ∧
    ((klineOverlapBase (P := Int) ⟨.up⟩).build w15).seq.items = [] ∧
    ((klineOverlapBase (P := Int) ⟨.down⟩).build w15).seq.items = [] := by decide
theorem w16_ok : ((tickBase (P := Int)).build ⟨w16aa,by decide⟩).seq.items.map view = [(.up,10,15,0,2)] ∧
    ((tickBase (P := Int)).build ⟨w16ab,by decide⟩).seq.items.map view =
      [(.up,10,15,0,2),(.down,12,15,2,3)] := by decide
end Regression
