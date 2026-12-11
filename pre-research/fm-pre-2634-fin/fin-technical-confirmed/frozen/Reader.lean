module
public import FrozenResult
public import ChanLab.Proved.Tower.Prefix
namespace ConfirmedTick
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Dynamics
open Chan.Defs.Signal ChanLab.Signal
open FinClockFrame (pivots endOK rule)
@[expose] public section
def stage? (h : List ℚ) : Option (Decomposition ℚ) :=
  let xs := ChanLab.Tower.segsOfPts h
  let ms := 0 :: ChanLab.Tower.confirmedRow rule 0 xs
  match certifyStage .maxExt rule 0 0 xs ms with
  | none => none
  | some ledger => some ⟨0,rule,xs,ms,ledger,fun i => xs[i]?.map Seg.dir,fun _ _ => rfl⟩

theorem stageTags {h : List ℚ} {d : Decomposition ℚ} (he : stage? h=some d) :
    d.rule=rule ∧ d.depth=0 := by
  unfold stage? at he; dsimp only at he; split at he
  · contradiction
  · cases Option.some.inj he; exact ⟨rfl,rfl⟩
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

end
end ConfirmedTick
