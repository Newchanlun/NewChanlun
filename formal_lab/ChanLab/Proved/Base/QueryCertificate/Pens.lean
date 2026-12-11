module

public import ChanLab.Proved.Base.QueryCertificate.Edges
public import ChanLab.Proved.Base.QueryCertificate.Selection

/-! 从相邻边生成笔的源键；只在原生确实保留全部局部分型的窗口发笔票。 -/

@[expose] public section

namespace ChanLab.Base.QueryCertificate
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {I P T : Type} [LinearOrder P] [LinearOrder T]

/-- 只查时间相邻候选间的实际合法笔谓词；失败立即返回，不把失败解释成无笔。 -/
def chainQ (r : PenRule) (ks : List (Key I)) : List (Pivot I) → C I Bool
  | a::b::rest => do
    if ← edgeQ r ks a b then chainQ r ks (b::rest) else pure false
  | _ => pure true

theorem chain_correct {t : I → Bar P} {ks bs} (hn : List.Forall₂ (Fits t) ks bs) (r : PenRule)
    {ps fs} (hp : List.Forall₂ (FitsPivot t) ps fs) :
    Prog.run (oracle t) (chainQ r ks ps) = true ↔ fs.IsChain (ValidPenPair r bs) := by
  match ps,fs,hp with
  | [],[],.nil | [_],[_],.cons _ .nil => simp [chainQ]
  | a::b::ps,x::y::fs,.cons ha (.cons hb ht) =>
    have ih := chain_correct hn r (.cons hb ht)
    simp only [chainQ,Prog.run_bind,run_ite,Prog.run_pure,edge_correct ha hb r hn,
      List.isChain_cons_cons]
    split
    · rename_i he; exact ⟨fun x => ⟨he,ih.mp x⟩,fun x => ih.mpr x.2⟩
    · rename_i he; exact ⟨(fun x => by cases x),fun x => (he x.1).elim⟩
termination_by ps.length

structure Link (I : Type) where
  start : Pivot I
  stop : Pivot I
  deriving DecidableEq

def links : List (Pivot I) → List (Link I)
  | a::b::rest => ⟨a,b⟩ :: links (b::rest)
  | _ => []

def FitsLink (t : I → Bar P) (k : Link I) (p : Pen P) : Prop :=
  FitsPivot t k.start p.start.pivot ∧ FitsPivot t k.stop p.stop.pivot

def assemble : List (LocalFractal P) → List (Pen P)
  | [] => [] | f::rest => connectPivots ⟨f,none,by simp⟩ rest

/-- 认证的是完整候选链；none 表示接口不适用，不表示原生笔表为空。 -/
def readyQ (p : InitIncludePolicy) (r : PenRule) (js : List I) : C I (Option (List (Pivot I))) := do
  let ks ← normQ p js
  let ps ← scanQ 0 ks
  if ← chainQ r ks ps then pure (some ps) else pure none

theorem ready_correct (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (js : List I) {ps} (ok : Prog.run (oracle t) (readyQ p r js) = some ps) :
    List.Forall₂ (FitsPivot t) ps (penPivots r (klineNormalize p (js.map t)) tie) ∧
    (penPivots r (klineNormalize p (js.map t)) tie).IsChain (ValidPenPair r (klineNormalize p (js.map t))) := by
  let bs := klineNormalize p (js.map t)
  have hn := normalize_correct t p js
  let ks := Prog.run (oracle t) (normQ p js)
  let ss := Prog.run (oracle t) (scanQ 0 ks)
  have hp : List.Forall₂ (FitsPivot t) ss (scanLocalFractals bs) := scan_correct _ _ _ _ hn
  simp only [readyQ,Prog.run_bind,run_ite,Prog.run_pure] at ok
  change (if Prog.run (oracle t) (chainQ r ks ss) then some ss else none) = some ps at ok
  split at ok
  · rename_i hg
    have hc := (chain_correct hn r hp).1 hg
    rw [← Option.some.inj ok]
    rw [all_pivots_selected r bs tie hc]
    exact ⟨hp,hc⟩
  · contradiction

/-- 价格无关的正式读数：方向和两极值之间的原始闭跨度，非分型翼窗。 -/
def row (k : Link I) : Dir × Span :=
  let a := tipAt k.start
  let b := tipAt k.stop
  (if k.start.kind = .bottom then .up else .down,
    ⟨min a b,max a b,(Nat.min_le_left _ _).trans (Nat.le_max_left _ _)⟩)
def nativeRow (p : Pen P) := (p.dir,p.source)

/-- 已出票时，从源键读出的有向闭跨度，正是原生笔表各行。 -/
theorem penRows_correct (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (js : List I) {ps} (h : Prog.run (oracle t) (readyQ p r js) = some ps) :
    (links ps).map row = (parsePens r (klineNormalize p (js.map t)) tie).map nativeRow := by
  have connect_correct {t : I → Bar P} (r : PenRule) (bs : List (MergedBar P))
      (first : RetainedFractal P) (a : Pivot I) (ha : FitsPivot t a first.pivot)
      (as : List (Pivot I)) (fs : List (LocalFractal P)) (hs : List.Forall₂ (FitsPivot t) as fs)
      (hc : (first.pivot :: fs).IsChain (ValidPenPair r bs)) :
      List.Forall₂ (FitsLink t) (links (a::as)) (connectPivots first fs) := by
    induction hs generalizing a first with
    | nil => exact .nil
    | cons hb hbs ih =>
      obtain ⟨he,ht⟩ := List.isChain_cons_cons.mp hc
      have g := And.intro he.1 he.2.1
      simp only [links,connectPivots,dite_eq_left g]
      exact .cons ⟨ha,hb⟩ (ih _ _ hb ht)
  have all_links_correct {t : I → Bar P} (r : PenRule) (bs : List (MergedBar P))
      {ps fs} (hp : List.Forall₂ (FitsPivot t) ps fs) (hc : fs.IsChain (ValidPenPair r bs)) :
      List.Forall₂ (FitsLink t) (links ps) (assemble fs) := by
    cases hp with
    | nil => exact .nil
    | cons hf ht => exact connect_correct r bs _ _ hf _ _ ht hc
  have rows_correct {t : I → Bar P} {ls ps} (h : List.Forall₂ (FitsLink t) ls ps) :
      ls.map row = ps.map nativeRow := by
    induction h with
    | nil => rfl
    | cons hh _ ih =>
      simp only [List.map_cons,ih,row,nativeRow,Pen.source,Pen.dir,hh.1.kind,
        tip_correct hh.1,tip_correct hh.2]
  obtain ⟨hp,hc⟩ := ready_correct t p r tie js h
  exact rows_correct (all_links_correct r _ hp hc)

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
    have legalChain := Chan.Proofs.PenBridge.penPivots_isChain_validPenPair r bs tie
    change penPivots r bs tie = scanLocalFractals bs at he
    rw [he] at legalChain
    exact (hg ((chain_correct hn r hp).mpr legalChain)).elim

/-- 公开出票程序实际使用的路径（readyQ），直接联结两条已见带。 -/
theorem transfer_receipt [DecidableEq I] (t : I → Bar P) (u : I → Bar T) (p : InitIncludePolicy)
    (r : PenRule) (tie tie' : PenTiePolicy) (js : List I)
    (ok : (Prog.run (oracle t) (readyQ p r js)).isSome = true)
    (hg : Prog.holds (oracle u) (Prog.record (oracle t) (readyQ p r js)) = true) :
    (parsePens r (klineNormalize p (js.map t)) tie).map nativeRow =
    (parsePens r (klineNormalize p (js.map u)) tie').map nativeRow := by
  obtain ⟨fs,hs⟩ := Option.isSome_iff_exists.mp ok
  have ht := (Prog.transfer _ _ _ hg).symm.trans hs
  exact (penRows_correct t p r tie js hs).symm.trans (penRows_correct u p r tie' js ht)

end ChanLab.Base.QueryCertificate
