module
public import ClockFrame

namespace SessionRead
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
open ChanLab.Signal
@[expose] public section
/-- 每个交易日两次观察：开盘及收盘；日内段的来源为实际原拍 [2i,2i+1]。 -/
def leg (h : List ℚ) (i : Nat) : Option (Seg ℚ) := do
  let a ← h[2*i]?
  let b ← h[2*i+1]?
  return Seg.ofBounds (if a<b then .up else .down)
    ⟨min a b,max a b,(min_le_left ..).trans (le_max_left ..)⟩ ⟨2*i,2*i+1,by omega⟩ a b
    ⟨min_le_left ..,le_max_left ..⟩ ⟨min_le_right ..,le_max_right ..⟩

/-- 有下一日开盘后才登记上一日，余下为当日正在观察的段。 -/
def completed (h : List ℚ) := (List.range ((h.length-1)/2)).filterMap (leg h)
def opened (h : List ℚ) := 2*((h.length-1)/2)
def standard := CarryNineParams.default
def entry : CarryNineParams := {standard with entry := .requireEntry}
def rule (p : CarryNineParams) := carryNineRule p
inductive Clock where | canonical | confirmed deriving DecidableEq, Repr
def fromSegs (p : CarryNineParams) (clock : Clock) (xs : List (Seg ℚ)) : Option (Decomposition ℚ) :=
  match clock with
  | .canonical => decompAtDepth0? .maxExt (rule p) 0 xs
  | .confirmed =>
    let ms := 0 :: ChanLab.Tower.confirmedRow (rule p) 0 xs
    match certifyStage .maxExt (rule p) 0 0 xs ms with
    | none => none
    | some l => some ⟨0,rule p,xs,ms,l,fun i => xs[i]?.map Seg.dir,fun _ _ => rfl⟩

def stage? (p : CarryNineParams) (h : List ℚ) (clock : Clock := .canonical) := fromSegs p clock (completed h)

theorem stageTag {p : CarryNineParams} {h : List ℚ} {d : Decomposition ℚ} {clock : Clock} (he : stage? p h clock = some d) :
    d.rule = rule p ∧ d.depth = 0 := by
  cases clock <;> simp only [stage?,fromSegs] at he
  · unfold decompAtDepth0? at he; dsimp only at he
    split at he
    · contradiction
    · cases Option.some.inj he; exact ⟨rfl,rfl⟩
  · split at he
    · contradiction
    · cases Option.some.inj he; exact ⟨rfl,rfl⟩

def frame? (p : CarryNineParams) (h : List ℚ) (clock : Clock := .canonical) : Option (DivFrame (rule p) 0 h) :=
  if (completed h).IsChain (fun a b => a.dir ≠ b.dir) ∧
      (completed h).all (fun s => s.priceDir? == some s.dir) then
    match he : stage? p h clock with
    | none => none
    | some d =>
      if obs : ∀ (i : Fin d.steps.length), let s := d.steps[i.val]
        s.source.last < h.length ∧ DivGeometry.bounds? h s.source = some (s.range.lo,s.range.hi) ∧
        h[s.source.first]? = some (d.ledger.price i).entry ∧ h[s.source.last]? = some (d.ledger.price i).exit then
        if ch : d.steps.Pairwise (fun a b => a.source.last ≤ b.source.first) then
          if hb : opened h < h.length ∧ FinClockFrame.endOK d.steps.getLast? (opened h) then
            some ⟨d,(stageTag he).1,(stageTag he).2,obs,ch,some (opened h),
              fun _ eq => by cases Option.some.inj eq; exact hb⟩
          else none
        else none
      else none
  else none

def analysis (p : CarryNineParams) (clock : Clock := .canonical) : DivAnalysis (rule p)
  | 0,h => frame? p h clock
  | _+1,_ => none

structure Zone where
  a : Nat
  b : Nat
  core : ℚ × ℚ
  hull : ℚ × ℚ
  deriving DecidableEq, Repr
def zone (z : Center ℚ) : Zone := ⟨z.start,z.stop,(z.core.lo,z.core.hi),(z.zZone.hull.lo,z.zZone.hull.hi)⟩
structure Trace where
  origin : Option Nat
  cuts : List Nat
  centers : List Zone
  scope : List Zone
  window : Option FinClockFrame.WindowTrace
  deriving DecidableEq, Repr
def trace (p : CarryNineParams) (h : List ℚ) (clock : Clock := .canonical) : Option Trace := (frame? p h clock).map fun f =>
  ⟨f.opened,f.stage.marks,f.stage.ledger.centers.map zone,
   (DivGeometry.sameScope f.stage 0 h.length).map zone,
   (DivGeometry.trendWindow? f 0 .down).map FinClockFrame.src⟩

end
end SessionRead
