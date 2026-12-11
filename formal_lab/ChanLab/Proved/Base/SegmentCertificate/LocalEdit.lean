module

public import ChanLab.Proved.Base.SegmentCertificate.PenWindow

/-! 逐问核对一次工作笔编辑；返回各笔方向、原拍闭跨度和净删数。 -/

@[expose] public section

namespace ChanLab.Base.SegmentCertificate
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order ChanLab.Base.QueryCertificate
variable {I P : Type} [LinearOrder P]

def tipSlot (k : Pivot I) : Slot I := match k.kind with
  | .top => (.hi,k.middle.hi) | .bottom => (.lo,k.middle.lo)

theorem tipPrice_eq {t : I → Bar P} {k f} (h : FitsPivot t k f) :
    slotPrice t (tipSlot k) = f.extreme := by
  cases hk : k.kind <;>
    simp [tipSlot,hk,slotPrice,price,LocalFractal.extreme,← h.kind,h.middle.hi,h.middle.lo]

abbrev BoundQ (I : Type) := Slot I × Slot I
def leOracle (t : I → Bar P) (q : BoundQ I) : Bool := decide (slotPrice t q.1 ≤ slotPrice t q.2)

def orderEnds (k : Link I) : Prog (BoundQ I) (Slot I × Slot I) := do
  let a := tipSlot k.start
  let b := tipSlot k.stop
  if ← Prog.read (a,b) then pure (a,b) else pure (b,a)

def containsPen (a b : Link I) : Prog (BoundQ I) Bool := do
  let x ← orderEnds a
  let y ← orderEnds b
  if ← Prog.read (x.1,y.1) then Prog.read (y.2,x.2) else pure false

theorem ordered_correct {t : I → Bar P} {k p} (h : FitsLink t k p) :
    let x := Prog.run (leOracle t) (orderEnds k)
    slotPrice t x.1 = p.range.lo ∧ slotPrice t x.2 = p.range.hi := by
  simp only [orderEnds,Prog.run_bind,Prog.run_read,run_ite,Prog.run_pure,leOracle,
    decide_eq_true_eq,tipPrice_eq h.1,tipPrice_eq h.2,Pen.range]
  split <;> simp_all [tipPrice_eq h.1,tipPrice_eq h.2,le_of_lt]

theorem contains_pen_correct {t : I → Bar P} {a b p q} (ha : FitsLink t a p) (hb : FitsLink t b q) :
    Prog.run (leOracle t) (containsPen a b) = true ↔ p.range.contains q.range := by
  have h1 := ordered_correct ha
  have h2 := ordered_correct hb
  simp only [containsPen,Prog.run_bind,Prog.run_read,run_ite,Prog.run_pure,leOracle,
    decide_eq_true_eq,h1.1,h1.2,h2.1,h2.2,Bar.contains]
  split <;> simp_all

/-- 与 editConfirmOnce 相同的游标，只在抵达 j 且够三笔时计一次闭包含并入。 -/
def editQ : Nat → List (Link I) → Prog (BoundQ I) (List (Link I) × Nat)
  | _, [] => pure ([],0)
  | 0, a::m::b::rest => do
    if ← containsPen a b then
      if a.start.kind ≠ b.stop.kind ∧ a.start.first + 3 ≤ b.stop.first
        then pure (⟨a.start,b.stop⟩ :: rest,2) else pure (a::m::b::rest,0)
    else pure (a::m::b::rest,0)
  | 0, as => pure (as,0)
  | j+1, a::as => do
    let (rs,h) ← editQ j as
    pure (a::rs,h)

theorem edit_correct (t : I → Bar P) (j : Nat) {ks : List (Link I)} {ps : List (Pen P)}
    (h : List.Forall₂ (FitsLink t) ks ps) :
    let (ks',n) := Prog.run (leOracle t) (editQ j ks)
    let (ps',m) := editConfirmOnce j ps
    n = m ∧ List.Forall₂ (FitsLink t) ks' ps' := by
  induction j generalizing ks ps with
  | zero =>
    match ks, ps, h with
    | [], [], .nil => exact ⟨rfl,.nil⟩
    | [_], [_], .cons a .nil => exact ⟨rfl,.cons a .nil⟩
    | [_,_], [_,_], .cons a (.cons b .nil) => exact ⟨rfl,.cons a (.cons b .nil)⟩
    | a::k::b::rest, x::y::z::rs,.cons ha (.cons hk (.cons hb hr)) =>
      simp only [editQ,Prog.run_bind,run_ite,Prog.run_pure,editConfirmOnce,splicePen?,
        contains_pen_correct ha hb,ha.1.kind,hb.2.kind,ha.1.first,hb.2.first]
      by_cases hc : x.range.contains z.range
      · rw [ite_eq_left hc, ite_eq_left hc]
        by_cases hg : x.start.pivot.kind ≠ z.stop.pivot.kind ∧ x.start.pivot.first + 3 ≤ z.stop.pivot.first
        · rw [ite_eq_left hg,dite_eq_left hg]
          exact ⟨rfl,.cons ⟨ha.1,hb.2⟩ hr⟩
        · rw [ite_eq_right hg,dite_eq_right hg]
          exact ⟨rfl,.cons ha (.cons hk (.cons hb hr))⟩
      · rw [ite_eq_right hc,ite_eq_right hc]; exact ⟨rfl,.cons ha (.cons hk (.cons hb hr))⟩
  | succ j ih =>
    cases h with
    | nil => exact ⟨rfl,.nil⟩
    | cons hh ht =>
      obtain ⟨eq,hr⟩ := ih ht
      simp only [editQ,Prog.run_bind,Prog.run_pure,editConfirmOnce]
      exact ⟨eq,.cons hh hr⟩

theorem penLinks_fit (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (xs : List (Bar P)) {ticket ks} (h : penKeys? p r xs ticket = some ks) :
    List.Forall₂ (FitsLink xs.get) (links ks) (parsePens r (klineNormalize p xs) tie) := by
  have connect_correct {J : Type} {t : J → Bar P} (r : PenRule) (bs : List (MergedBar P))
      (first : RetainedFractal P) (a : Pivot J) (ha : FitsPivot t a first.pivot)
      (as : List (Pivot J)) (fs : List (LocalFractal P)) (hs : List.Forall₂ (FitsPivot t) as fs)
      (hc : (first.pivot :: fs).IsChain (ValidPenPair r bs)) :
      List.Forall₂ (FitsLink t) (links (a::as)) (connectPivots first fs) := by
    induction hs generalizing a first with
    | nil => exact .nil
    | cons hb hbs ih =>
      obtain ⟨he,ht⟩ := List.isChain_cons_cons.mp hc
      have g := And.intro he.1 he.2.1
      simp only [links,connectPivots,dite_eq_left g]
      exact .cons ⟨ha,hb⟩ (ih _ _ hb ht)
  have all_links_correct {J : Type} {t : J → Bar P} (r : PenRule) (bs : List (MergedBar P))
      {ps fs} (hp : List.Forall₂ (FitsPivot t) ps fs) (hc : fs.IsChain (ValidPenPair r bs)) :
      List.Forall₂ (FitsLink t) (links ps) (assemble fs) := by
    cases hp with
    | nil => exact .nil
    | cons hf ht => exact connect_correct r bs _ _ hf _ _ ht hc
  obtain ⟨hp,hc⟩ := penKeys_fit p r tie xs h
  exact all_links_correct r _ hp hc

/-- `off` 从原笔表计，`cursor` 从截出的工作列计；两者均从零起算。 -/
def localEdit (ks : List (Pivot I)) (off len cursor : Nat) :=
  editQ cursor (((links ks).drop off).take len)

abbrev EditWord (n : Nat) := Prog.Log (BoundQ (Fin n))

def issueEdit (p : InitIncludePolicy) (r : PenRule) (xs : List (Bar P)) (pen : Receipt xs.length)
    (off len cursor : Nat) : Option (EditWord xs.length) := do
  let ks ← penKeys? p r xs pen
  return Prog.record (leOracle xs.get) (localEdit ks off len cursor)

def consumeEdit (p : InitIncludePolicy) (r : PenRule) (xs : List (Bar P)) (pen : Receipt xs.length)
    (off len cursor : Nat) (word : EditWord xs.length) := do
  let ks ← penKeys? p r xs pen
  let (rs,n) ← Prog.verify (leOracle xs.get) (localEdit ks off len cursor) word
  return (rs.map row,n)

/-- 任意来词验收后，输出是目标原笔切片在指定游标上的原生单次编辑。 -/
theorem consumeEdit_sound (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (xs : List (Bar P)) (pen : Receipt xs.length) (off len cursor : Nat) (word : EditWord xs.length)
    {out} (ok : consumeEdit p r xs pen off len cursor word = some out) :
    let pens := parsePens r (klineNormalize p xs) tie
    let (ps,n) := editConfirmOnce cursor ((pens.drop off).take len)
    (ps.map nativeRow,n) = out := by
  have rows_correct {J : Type} {t : J → Bar P} {ls ps} (h : List.Forall₂ (FitsLink t) ls ps) :
      ls.map row = ps.map nativeRow := by
    induction h with
    | nil => rfl
    | cons hh _ ih =>
      simp only [List.map_cons,ih,row,nativeRow,Pen.source,Pen.dir,hh.1.kind,
        tip_correct hh.1,tip_correct hh.2]
  obtain ⟨ks,hk,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨rs,n⟩,hw,ho⟩ := Option.bind_eq_some_iff.mp h
  have hf := List.forall₂_take len (List.forall₂_drop off (penLinks_fit p r tie xs hk))
  have he := edit_correct xs.get cursor hf
  have hr := ((Prog.verify_iff _ _ _ _).mp hw).2
  change (rs,n) = Prog.run (leOracle xs.get) (editQ cursor _) at hr
  rw [← hr] at he
  cases eq : editConfirmOnce cursor (((parsePens r (klineNormalize p xs) tie).drop off).take len) with
  | mk ps m =>
    simp only [eq] at he ⊢
    exact (Prod.ext (rows_correct he.2).symm he.1.symm).trans (Option.some.inj ho)

end ChanLab.Base.SegmentCertificate
