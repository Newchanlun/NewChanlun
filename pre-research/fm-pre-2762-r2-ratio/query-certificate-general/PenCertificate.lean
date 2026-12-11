import Edges
import NativeChain

namespace QCert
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

private theorem connect_correct {t : I → Bar P} (r : PenRule) (bs : List (MergedBar P))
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

def assemble : List (LocalFractal P) → List (Pen P)
  | [] => [] | f::rest => connectPivots ⟨f,none,by simp⟩ rest

private theorem all_links_correct {t : I → Bar P} (r : PenRule) (bs : List (MergedBar P))
    {ps fs} (hp : List.Forall₂ (FitsPivot t) ps fs) (hc : fs.IsChain (ValidPenPair r bs)) :
    List.Forall₂ (FitsLink t) (links ps) (assemble fs) := by
  cases hp with
  | nil => exact .nil
  | cons hf ht => exact connect_correct r bs _ _ hf _ _ ht hc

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

/-- some [] 是有效的空笔表。 -/
def penQ (p : InitIncludePolicy) (r : PenRule) (js : List I) : C I (Option (List (Link I))) := do
  let ps ← readyQ p r js
  pure (ps.map links)

theorem pen_correct (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (js : List I) {ls} (ok : Prog.run (oracle t) (penQ p r js) = some ls) :
    List.Forall₂ (FitsLink t) ls (parsePens r (klineNormalize p (js.map t)) tie) := by
  simp only [penQ,Prog.run_bind,Prog.run_pure,Option.map_eq_some_iff] at ok
  obtain ⟨ps,h,rfl⟩ := ok
  obtain ⟨hp,hc⟩ := ready_correct t p r tie js h
  exact all_links_correct r _ hp hc

/-- 价格无关的正式读数：方向和两极值之间的原始闭跨度，非分型翼窗。 -/
def row (k : Link I) : Dir × Span :=
  let a := tipAt k.start
  let b := tipAt k.stop
  (if k.start.kind = .bottom then .up else .down,
    ⟨min a b,max a b,(Nat.min_le_left _ _).trans (Nat.le_max_left _ _)⟩)
def nativeRow (p : Pen P) := (p.dir,p.source)

theorem rows_correct {t : I → Bar P} {ls ps} (h : List.Forall₂ (FitsLink t) ls ps) :
    ls.map row = ps.map nativeRow := by
  induction h with
  | nil => rfl
  | cons hh _ ih =>
    simp only [List.map_cons,ih,row,nativeRow,Pen.source,Pen.dir,hh.1.kind,
      tip_correct hh.1,tip_correct hh.2]

/-- 不可信回执通过后就得到原生笔表的结构；无须拿目标笔输出作验证前提。 -/
theorem verified_pen [DecidableEq I] (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule)
    (tie : PenTiePolicy) (js : List I) (l : Prog.Log (Query I)) {ls}
    (ok : Prog.verify (oracle t) (penQ p r js) l = some (some ls)) :
    List.Forall₂ (FitsLink t) ls (parsePens r (klineNormalize p (js.map t)) tie) :=
  pen_correct _ _ _ _ _ ((Prog.verify_iff _ _ _ _).1 ok).2.symm

/-- 两边甚至可用不同线性序价域。假设由单带出票、另一带按源键读价；
    不比较任意两拍，不以输出同构作输入。 -/
theorem transfer_pens [DecidableEq I] (t : I → Bar P) (u : I → Bar T)
    (p : InitIncludePolicy) (r : PenRule) (tie tie' : PenTiePolicy) (js : List I) {ls}
    (ok : Prog.run (oracle t) (penQ p r js) = some ls)
    (guards : Prog.holds (oracle u) (Prog.record (oracle t) (penQ p r js)) = true) :
    (parsePens r (klineNormalize p (js.map t)) tie).map nativeRow =
    (parsePens r (klineNormalize p (js.map u)) tie').map nativeRow := by
  have he := Prog.transfer _ _ _ guards
  exact (rows_correct (pen_correct t p r tie js ok)).symm.trans
    (rows_correct (pen_correct u p r tie' js (he.symm.trans ok)))

end QCert
