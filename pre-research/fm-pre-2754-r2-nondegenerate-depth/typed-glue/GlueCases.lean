import TypedGlue
import Chan.Proofs.CanonicalTowerExistence
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower
namespace R2.TypedGlue.Cases
set_option maxRecDepth 16000

-- 第 10 号价位只升 1，其余完全相同。原段、价格来源均使用主线构造。
def market (v : Bool) := prices [12,10,12,10,12,10,12,10,12,10,if v then 17 else 16,11,15,
  12,20,18,22,17,20,17,20,17,20,17,20,17,20]
def saw := prices [2,0,2,0,4,1,5,3,5,3]
def strictPath (xs : List (Seg Nat)) : Bool :=
  xs.all (fun s => decide (s.entry ≠ s.exit ∧ s.entry = s.zigStart ∧ s.exit = s.zigEnd)) &&
  (xs.zip xs.tail).all (fun z => decide (z.1.dir ≠ z.2.dir ∧ z.1.exit = z.2.entry))
theorem paths : strictPath (market false) ∧ strictPath (market true) ∧ strictPath saw := by decide +kernel

-- 所有案例用有限原窗查回实际的 Center，再履行 Finished 的三个账证义务。
def cert (xs : List (Seg Nat)) (i j : Nat) (wins : List (Nat × Nat)) : Option (Finished xs) := do
  let cs ← wins.mapM (fun (s,t) => Center.window? xs s t)
  if h : i < j ∧ j ≤ xs.length then
    if inside : ∀ z ∈ cs, i ≤ z.start ∧ z.stop ≤ j ∧ xs.extract z.start z.stop = z.cover then
      if ord : cs.Pairwise (fun a b => a.stop ≤ b.start) then
        if acc : ∀ k ∈ List.range j, i ≤ k → k+3 ≤ j → CanSeedCenter xs k = true → Had cs k = true then
          return ⟨i,j,h,cs,inside,ord,acc⟩
  none

structure Snapshot where
  leftKind : Option TrendKind
  rightKind : Option TrendKind
  slotTwo : Bool
  slotOne : Bool
  parent : Option (Option TrendKind)
  deriving DecidableEq

def shot (xs : List (Seg Nat)) (s c t : Nat) (aa bb : List (Nat × Nat)) : Option Snapshot := do
  let l ← cert xs s c aa
  let r ← cert xs c t bb
  return ⟨classifyTrend l,classifyTrend r,slot l r (c-2),slot l r (c-1),(glue? l r).map classifyTrend⟩

theorem nondegenerate :
    shot (market false) 9 14 17 [(9,12)] [(14,17)] =
      some ⟨some .consolidation,some .consolidation,true,true,some (some .uptrend)⟩ ∧
    shot (market true) 9 14 17 [(9,12)] [(14,17)] =
      some ⟨some .consolidation,some .consolidation,true,true,some none⟩ := by decide +kernel

def twoBorders (v : Bool) := do
  let x ← Center.window? (market v) 9 12
  let y ← Center.window? (market v) 14 17
  return (x.zZone.hull.lo,x.zZone.hull.hi,y.zZone.hull.lo,y.zZone.hull.hi)
theorem gapOnly : twoBorders false = some (10,16,17,22) ∧
    twoBorders true = some (10,17,17,22) := by decide +kernel

theorem bothSlotsEssential :
    shot saw 0 5 9 [(0,3)] [(6,9)] =
      some ⟨some .consolidation,some .consolidation,false,true,none⟩ ∧
    shot saw 0 4 9 [(0,3)] [(6,9)] =
      some ⟨some .consolidation,some .consolidation,true,false,none⟩ ∧
    (cert saw 0 9 [(0,4),(6,9)]).map classifyTrend = some (some .uptrend) := by decide +kernel

-- 在最小障碍中，边缘严格且缓存分类给上涨；仍必须先检查三段照账。
def apparent := do
  let x ← Center.window? saw 0 3
  let y ← Center.window? saw 6 9
  return (x.zZone.hull.hi,y.zZone.hull.lo,cachedKind .consolidation .consolidation x y)
theorem orderInsufficient : apparent = some (2,3,some .uptrend) ∧
    CanSeedCenter saw 3 = true := by decide +kernel

def splits (v : Bool) := do
  let p ← cert (market v) 9 17 [(9,12),(14,17)]
  return (List.range 18).filter fun c => (split? p c 1).isSome

theorem splittable : splits false = some [12,13,14] ∧ splits true = some [12,13,14] := by decide +kernel

#print axioms paths
#print axioms nondegenerate
#print axioms gapOnly
#print axioms orderInsufficient
#print axioms bothSlotsEssential
#print axioms splittable

end R2.TypedGlue.Cases
