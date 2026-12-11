module

public import ChanLab.Proved.Base.QueryCertificate.Pens
public import Chan.Defs.Base.Instance

/-! 已见有限原 K 窗口的报价回执（#2634、#2753）。入口依次为原 K、分型和笔；技术段消费目标自己的笔表。 -/

@[expose] public section

namespace ChanLab.Base.QueryCertificate
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {I P : Type} [LinearOrder P]

def verifiedPens [DecidableEq I] (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule)
    (js : List I) (log : Prog.Log (Query I)) : Option (List (Pen P)) := do
  let some ps ← Prog.verify (oracle t) (readyQ p r js) log | none
  let fs ← ps.mapM (restorePivot t)
  return assemble fs

/-- 笔证书程序的规范日志；可分发的票由 issuePens 给出。 -/
def penLog (p : InitIncludePolicy) (r : PenRule) (xs : List (Bar P)) : Receipt xs.length :=
  Prog.record (oracle xs.get) (readyQ p r (List.finRange xs.length))
def consumePens (p : InitIncludePolicy) (r : PenRule) (xs : List (Bar P)) (l : Receipt xs.length) :=
  verifiedPens xs.get p r (List.finRange xs.length) l

/-- 对公开消费口，一次写清任意来票、适用域和整张目标价域笔表。 -/
theorem consumer_iff {P : Type} [LinearOrder P] (p : InitIncludePolicy)
    (r : PenRule) (tie : PenTiePolicy) (xs : List (Bar P))
    (l : Receipt xs.length) (ps : List (Pen P)) :
    consumePens p r xs l = some ps ↔
      l = penLog p r xs ∧
      penPivots r (klineNormalize p xs) tie = scanLocalFractals (klineNormalize p xs) ∧
      ps = parsePens r (klineNormalize p xs) tie := by
  have recover (l : Receipt xs.length) {ks} (h : Prog.verify (oracle xs.get) (readyQ p r (List.finRange xs.length)) l = some (some ks)) :
      consumePens p r xs l = some (parsePens r (klineNormalize p xs) tie) := by
    have fit := (ready_correct xs.get p r tie _ ((Prog.verify_iff _ _ _ _).mp h).2.symm).1
    rw [List.map_get_finRange] at fit
    simp only [consumePens,verifiedPens,h,Option.bind_eq_bind,Option.bind_some,restore_list_correct fit]
    rfl
  let w := readyQ p r (List.finRange xs.length)
  have dom : (Prog.run (oracle xs.get) w).isSome = true ↔
      penPivots r (klineNormalize p xs) tie = scanLocalFractals (klineNormalize p xs) := by
    simpa only [List.map_get_finRange] using ready_domain xs.get p r tie (List.finRange xs.length)
  constructor
  · intro acc
    have hv : ∃ ks, Prog.verify (oracle xs.get) w l = some (some ks) := by
      cases h : Prog.verify (oracle xs.get) w l with
      | none => simp [w] at h; simp [consumePens, verifiedPens, h] at acc
      | some x => cases x with
        | none => simp [w] at h; simp [consumePens, verifiedPens, h] at acc
        | some ks => exact ⟨ks,rfl⟩
    obtain ⟨ks,h⟩ := hv
    obtain ⟨hl,hr⟩ := (Prog.verify_iff _ _ _ _).mp h
    exact ⟨hl,dom.mp (by rw [← hr]; rfl),
      Option.some.inj (acc.symm.trans (recover l h))⟩
  · rintro ⟨rfl,keep,rfl⟩
    obtain ⟨ks,h⟩ := Option.isSome_iff_exists.mp (dom.mpr keep)
    exact recover _ ((Prog.verify_iff _ _ _ _).mpr ⟨rfl,h.symm⟩)

/-- 域外没有笔票；域内的空笔表仍有票。penLog 是查询日志（包括域外的失败路径）。 -/
def issuePens (p : InitIncludePolicy) (r : PenRule) (xs : List (Bar P)) : Option (Receipt xs.length) :=
  if (Prog.run (oracle xs.get) (readyQ p r (List.finRange xs.length))).isSome
  then some (penLog p r xs) else none

theorem issuePens_iff (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (xs : List (Bar P)) (l : Receipt xs.length) :
    issuePens p r xs = some l ↔ l = penLog p r xs ∧
      penPivots r (klineNormalize p xs) tie = scanLocalFractals (klineNormalize p xs) := by
  have h := ready_domain xs.get p r tie (List.finRange xs.length)
  rw [List.map_get_finRange] at h
  unfold issuePens
  split <;> rename_i hg
  · simp [h.mp hg,eq_comm]
  · exact ⟨by simp, fun ⟨_,keep⟩ => (hg (h.mpr keep)).elim⟩

/-- 真正的下一阶段：用验出的目标笔表解析，而不是迁移参考带的技术段。 -/
def consumeSegments (p : InitIncludePolicy) (r : PenRule) (cfg : SegRuleConfig)
    (start : Nat) (xs : List (Bar P)) (l : Receipt xs.length) :=
  (consumePens p r xs l).map (fun ps => parseSegments cfg ps start)

theorem consumeSegments_exact (p : InitIncludePolicy) (r : PenRule) (cfg : SegRuleConfig)
    (start : Nat) (xs : List (Bar P)) (l : Receipt xs.length) (issued : issuePens p r xs = some l) :
    consumeSegments p r cfg start xs l = some (((segmentBase p r start cfg).build xs).seq) := by
  obtain ⟨hl,keep⟩ := (issuePens_iff p r .preferEarlier xs l).mp issued
  rw [consumeSegments,(consumer_iff p r .preferEarlier xs l _).mpr ⟨hl,keep,rfl⟩]
  rfl

end ChanLab.Base.QueryCertificate
