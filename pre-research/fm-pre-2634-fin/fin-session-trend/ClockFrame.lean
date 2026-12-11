module
public import ClockSeam.Reads

namespace FinClockFrame
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Dynamics
open Chan.Defs.Signal ChanLab.Signal
@[expose] public section
def rule := carryNineRule CarryNineParams.default
def pivots (h : List ℚ) := scanLocalFractals (klineNormalize ⟨.up⟩ (h.map fun p => ⟨p,p,le_rfl⟩))
def stage? (h : List ℚ) := decompAtDepth0? .maxExt rule 0 (ChanLab.Tower.segsOfPts h)

theorem stageTags {h : List ℚ} {d : Decomposition ℚ} (he : stage? h = some d) :
    d.rule = rule ∧ d.depth = 0 := by
  unfold stage? decompAtDepth0? at he
  dsimp only at he
  split at he
  · contradiction
  · obtain rfl := Option.some.inj he; exact ⟨rfl,rfl⟩

def endOK (z : Option (Seg ℚ)) (j : Nat) : Prop := match z with
  | none => j = 0
  | some s => s.source.last = j ∨ s.source.last+1 = j
instance (z : Option (Seg ℚ)) (j : Nat) : Decidable (endOK z j) := by
  cases z <;> unfold endOK <;> infer_instance

/-- 固定时钟：由已见三根确认中间的原始极值；只在已确认端点逐拍连续的折线上取段。
直接返回官方认证分解，逐段核对实价、来源及顺序，不填造中枢或指定某个合约。 -/
def frame? (h : List ℚ) : Option (DivFrame rule 0 h) :=
  let ps := (pivots h).map LocalFractal.extremeAt
  match ps.getLast? with
  | none => none
  | some j => if ps != List.range' 1 j then none else
      let closed := h.take (j+1)
      match he : stage? closed with
      | none => none
      | some d =>
        if obs : ∀ (i : Fin d.steps.length), let s := d.steps[i.val]
            s.source.last < h.length ∧ DivGeometry.bounds? h s.source = some (s.range.lo,s.range.hi) ∧
            h[s.source.first]? = some (d.ledger.price i).entry ∧ h[s.source.last]? = some (d.ledger.price i).exit then
          if ch : d.steps.Pairwise (fun a b => a.source.last ≤ b.source.first) then
            if hb : j < h.length ∧ endOK d.steps.getLast? j then
              some ⟨d,(stageTags he).1,(stageTags he).2,obs,ch,some j, fun k hk => by
                obtain rfl := Option.some.inj hk; exact hb⟩
            else none
          else none
        else none

/-- 若成功构帧，段表必来自该列最后一个已确认原始极值处的正式零层分解。 -/
theorem stageOrigin {h : List ℚ} {f : DivFrame rule 0 h} (hf : frame? h = some f) :
    some f.stage = stage? (h.take ((f.opened.getD 0)+1)) := by
  unfold frame? at hf
  dsimp only at hf
  split at hf
  · contradiction
  · split at hf
    · contradiction
    · split at hf
      · contradiction
      · split at hf
        · split at hf
          · split at hf
            · cases Option.some.inj hf
              symm
              assumption
            · contradiction
          · contradiction
        · contradiction

def analysis : DivAnalysis rule
  | 0, h => frame? h
  | _+1, _ => none

def span (a b : Nat) (p : a ≤ b) : Span := ⟨a,b,p⟩
def anchored (lo hi : ℚ) (hle : lo ≤ hi) : ForceWindow :=
  ⟨span 2 3 (by decide),span 4 5 (by decide),some (span 0 4 (by decide), ⟨lo,hi,hle⟩),by decide⟩
def w := anchored 65351 76520 (by decide +kernel)
def spec : ForceSpec := ⟨w,⟨fun _ x => x⟩,.endpointDiff,.interiorOnly⟩
structure WindowTrace where
  earlier : Nat × Nat
  later : Nat × Nat
  cover : Option (Nat × Nat)
  core : Option (ℚ × ℚ)
  deriving DecidableEq, Repr
def src (p : ForceWindow) : WindowTrace :=
  ⟨(p.earlier.first,p.earlier.last),(p.later.first,p.later.last),
    p.anchor.map (fun a => (a.1.first,a.1.last)),p.anchor.map (fun a => (a.2.lo,a.2.hi))⟩
structure FrameTrace where
  opened : Option Nat
  cuts : List Nat
  zones : List (Nat × Nat × ℚ × ℚ)
  entry : Option WindowTrace
  repeatWin : Option WindowTrace
  deriving DecidableEq, Repr
def diag (h : List ℚ) : Option FrameTrace := (frame? h).map fun f =>
  let p := DivGeometry.consolWindowPair f 0 .up
  ⟨f.opened,f.stage.marks,f.stage.ledger.centers.map (fun z => (z.start,z.stop,z.core.lo,z.core.hi)),
    p.1.map src,p.2.map src⟩
end
end FinClockFrame
