import Handoff

namespace QCert
open Chan.Defs.Base Chan.Defs.Order
variable {P : Type} [LinearOrder P]

/-- 公开 API 只接收同一有限观察窗内的下标；不需要价格默认值。 -/
abbrev Receipt (n : Nat) := Prog.Log (Query (Fin n))
def issue (p : InitIncludePolicy) (r : PenRule) (xs : List (Bar P)) : Receipt xs.length :=
  Prog.record (oracle xs.get) (readyQ p r (List.finRange xs.length))
def consume (p : InitIncludePolicy) (r : PenRule) (xs : List (Bar P)) (l : Receipt xs.length) :=
  verifiedPens xs.get p r (List.finRange xs.length) l

theorem consume_exact (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (xs : List (Bar P)) (l : Receipt xs.length) {fs}
    (h : Prog.verify (oracle xs.get) (readyQ p r (List.finRange xs.length)) l = some (some fs)) :
    consume p r xs l = some (parsePens r (klineNormalize p xs) tie) := by
  simpa only [consume,List.map_get_finRange] using
    verifiedPens_exact xs.get p r tie (List.finRange xs.length) l h
end QCert

namespace QCert
open Chan.Defs.Base Chan.Defs.Order
variable {I P T : Type} [LinearOrder P] [LinearOrder T]

/-- 精确适用域：当且仅当原生选择器保留扫描到的全部候选时，这一证明方法成功。
    因而一次不适用不能由“原生输出为空”替代。 -/
theorem ready_domain (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (js : List I) :
    (Prog.run (oracle t) (readyQ p r js)).isSome = true ↔
    penPivots r (klineNormalize p (js.map t)) tie = scanLocalFractals (klineNormalize p (js.map t)) := by
  let bs := klineNormalize p (js.map t)
  have hn := normalize_correct t p js
  have hp := scan_correct _ 0 _ _ hn
  simp only [readyQ,Prog.run_bind,run_ite,Prog.run_pure]
  split
  · rename_i hg
    exact ⟨fun _ => all_pivots_selected r bs tie ((chain_correct hn r hp).mp hg),fun _ => rfl⟩
  · rename_i hg
    refine ⟨(fun hh => by cases hh),fun he => ?_⟩
    have native := Chan.Proofs.PenBridge.penPivots_isChain_validPenPair r bs tie
    change penPivots r bs tie = scanLocalFractals bs at he
    rw [he] at native
    exact (hg ((chain_correct hn r hp).mpr native)).elim

/-- 公开出票程序实际使用的路径（readyQ），直接联结两条已见带。 -/
theorem transfer_receipt [DecidableEq I] (t : I → Bar P) (u : I → Bar T) (p : InitIncludePolicy)
    (r : PenRule) (tie tie' : PenTiePolicy) (js : List I)
    (ok : (Prog.run (oracle t) (readyQ p r js)).isSome = true)
    (hg : Prog.holds (oracle u) (Prog.record (oracle t) (readyQ p r js)) = true) :
    (parsePens r (klineNormalize p (js.map t)) tie).map nativeRow =
    (parsePens r (klineNormalize p (js.map u)) tie').map nativeRow := by
  obtain ⟨fs,hs⟩ := Option.isSome_iff_exists.mp ok
  have ht := (Prog.transfer _ _ _ hg).symm.trans hs
  have getRows {Q : Type} [LinearOrder Q] (o : I → Bar Q) (tie0 : PenTiePolicy)
      (h : Prog.run (oracle o) (readyQ p r js) = some fs) :
      (links fs).map row = (parsePens r (klineNormalize p (js.map o)) tie0).map nativeRow := by
    apply rows_correct (pen_correct o p r tie0 js ?_)
    simp only [penQ,Prog.run_bind,h,Prog.run_pure,Option.map_some]
  exact (getRows t tie hs).symm.trans (getRows u tie' ht)

end QCert
