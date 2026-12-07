module

public import Chan.Defs.Path.Symmetry
public import Chan.Defs.Order.IntervalAlg

@[expose] public section

namespace Chan.Proofs.SymmetryBasics

open Chan.Defs.Order Chan.Defs.Path

universe u v w

variable {P : Type u} {Q : Type u} {R : Type u} [LinearOrder P] [LinearOrder Q] [LinearOrder R]

/-! ## 辅助定义 -/

/-- 恒等换价。 -/
def embId : OrderEmb P P := ⟨fun x => x, fun _ _ => Iff.rfl⟩

/-- 换价的复合。 -/
def embComp (g : OrderEmb Q R) (f : OrderEmb P Q) : OrderEmb P R :=
  ⟨fun x => g.apply (f.apply x), fun a b => (g.le_iff _ _).trans (f.le_iff a b)⟩

/-- 换价在两侧同时取对偶。 -/
def embDual (f : OrderEmb P Q) : OrderEmb (OrderDual P) (OrderDual Q) :=
  ⟨fun x => OrderDual.toDual (f.apply (OrderDual.ofDual x)),
    fun a b => f.le_iff (OrderDual.ofDual b) (OrderDual.ofDual a)⟩

/-- 两次对偶回到原序。 -/
def embUndual : OrderEmb (OrderDual (OrderDual P)) P :=
  ⟨fun x => OrderDual.ofDual (OrderDual.ofDual x), fun _ _ => Iff.rfl⟩

/-- 严格保序嵌入是一个单调预处理映射。 -/
def embQuantizer (f : OrderEmb P Q) : Quantizer P Q :=
  ⟨f.apply, fun h => (f.le_iff _ _).2 h⟩

/-- 两张区间表的端点序型相同：等长，且任取两个下标，四种端点比较的结果逐一相同。
两张表的价格类型可以在不同的宇宙层。 -/
def SameOrderType {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    (xs : List (Bar S)) (ys : List (Bar T)) : Prop :=
  xs.length = ys.length ∧
    ∀ (i j : Nat) (x x' : Bar S) (y y' : Bar T),
      xs[i]? = some x → xs[j]? = some x' → ys[i]? = some y → ys[j]? = some y' →
        (x.lo ≤ x'.lo ↔ y.lo ≤ y'.lo) ∧ (x.lo ≤ x'.hi ↔ y.lo ≤ y'.hi) ∧
        (x.hi ≤ x'.lo ↔ y.hi ≤ y'.lo) ∧ (x.hi ≤ x'.hi ↔ y.hi ≤ y'.hi)


example : Function.Injective (dualBar (P := P)) := by
  first
  | (rfl; done); trace "YES:dualBar_injective:rfl"
  | trace "NO:dualBar_injective:rfl"; sorry

example : Function.Injective (dualBar (P := P)) := by
  first
  | (decide; done); trace "YES:dualBar_injective:decide"
  | trace "NO:dualBar_injective:decide"; sorry

example : Function.Injective (dualBar (P := P)) := by
  first
  | (simp; done); trace "YES:dualBar_injective:simp"
  | trace "NO:dualBar_injective:simp"; sorry

example : Function.Injective (dualBar (P := P)) := by
  first
  | (omega; done); trace "YES:dualBar_injective:omega"
  | trace "NO:dualBar_injective:omega"; sorry

example : Function.Injective (dualBar (P := P)) := by
  first
  | (grind; done); trace "YES:dualBar_injective:grind"
  | trace "NO:dualBar_injective:grind"; sorry

example : Function.Injective (dualBar (P := P)) := by
  first
  | (aesop; done); trace "YES:dualBar_injective:aesop"
  | trace "NO:dualBar_injective:aesop"; sorry

example (b : Bar P) : mapBarEmb embUndual (dualBar (dualBar b)) = b := by
  first
  | (rfl; done); trace "YES:dualBar_dualBar:rfl"
  | trace "NO:dualBar_dualBar:rfl"; sorry

example (b : Bar P) : mapBarEmb embUndual (dualBar (dualBar b)) = b := by
  first
  | (decide; done); trace "YES:dualBar_dualBar:decide"
  | trace "NO:dualBar_dualBar:decide"; sorry

example (b : Bar P) : mapBarEmb embUndual (dualBar (dualBar b)) = b := by
  first
  | (simp; done); trace "YES:dualBar_dualBar:simp"
  | trace "NO:dualBar_dualBar:simp"; sorry

example (b : Bar P) : mapBarEmb embUndual (dualBar (dualBar b)) = b := by
  first
  | (omega; done); trace "YES:dualBar_dualBar:omega"
  | trace "NO:dualBar_dualBar:omega"; sorry

example (b : Bar P) : mapBarEmb embUndual (dualBar (dualBar b)) = b := by
  first
  | (grind; done); trace "YES:dualBar_dualBar:grind"
  | trace "NO:dualBar_dualBar:grind"; sorry

example (b : Bar P) : mapBarEmb embUndual (dualBar (dualBar b)) = b := by
  first
  | (aesop; done); trace "YES:dualBar_dualBar:aesop"
  | trace "NO:dualBar_dualBar:aesop"; sorry

example (a b : Bar P) :
    (dualBar a).contains (dualBar b) ↔ a.contains b := by
  first
  | (rfl; done); trace "YES:dualBar_contains:rfl"
  | trace "NO:dualBar_contains:rfl"; sorry

example (a b : Bar P) :
    (dualBar a).contains (dualBar b) ↔ a.contains b := by
  first
  | (decide; done); trace "YES:dualBar_contains:decide"
  | trace "NO:dualBar_contains:decide"; sorry

example (a b : Bar P) :
    (dualBar a).contains (dualBar b) ↔ a.contains b := by
  first
  | (simp; done); trace "YES:dualBar_contains:simp"
  | trace "NO:dualBar_contains:simp"; sorry

example (a b : Bar P) :
    (dualBar a).contains (dualBar b) ↔ a.contains b := by
  first
  | (omega; done); trace "YES:dualBar_contains:omega"
  | trace "NO:dualBar_contains:omega"; sorry

example (a b : Bar P) :
    (dualBar a).contains (dualBar b) ↔ a.contains b := by
  first
  | (grind; done); trace "YES:dualBar_contains:grind"
  | trace "NO:dualBar_contains:grind"; sorry

example (a b : Bar P) :
    (dualBar a).contains (dualBar b) ↔ a.contains b := by
  first
  | (aesop; done); trace "YES:dualBar_contains:aesop"
  | trace "NO:dualBar_contains:aesop"; sorry

example (a b : Bar P) : gapUp (dualBar a) (dualBar b) ↔ gapDown a b := by
  first
  | (rfl; done); trace "YES:dualBar_gapUp:rfl"
  | trace "NO:dualBar_gapUp:rfl"; sorry

example (a b : Bar P) : gapUp (dualBar a) (dualBar b) ↔ gapDown a b := by
  first
  | (decide; done); trace "YES:dualBar_gapUp:decide"
  | trace "NO:dualBar_gapUp:decide"; sorry

example (a b : Bar P) : gapUp (dualBar a) (dualBar b) ↔ gapDown a b := by
  first
  | (simp; done); trace "YES:dualBar_gapUp:simp"
  | trace "NO:dualBar_gapUp:simp"; sorry

example (a b : Bar P) : gapUp (dualBar a) (dualBar b) ↔ gapDown a b := by
  first
  | (omega; done); trace "YES:dualBar_gapUp:omega"
  | trace "NO:dualBar_gapUp:omega"; sorry

example (a b : Bar P) : gapUp (dualBar a) (dualBar b) ↔ gapDown a b := by
  first
  | (grind; done); trace "YES:dualBar_gapUp:grind"
  | trace "NO:dualBar_gapUp:grind"; sorry

example (a b : Bar P) : gapUp (dualBar a) (dualBar b) ↔ gapDown a b := by
  first
  | (aesop; done); trace "YES:dualBar_gapUp:aesop"
  | trace "NO:dualBar_gapUp:aesop"; sorry

example (a b : Bar P) : gapDown (dualBar a) (dualBar b) ↔ gapUp a b := by
  first
  | (rfl; done); trace "YES:dualBar_gapDown:rfl"
  | trace "NO:dualBar_gapDown:rfl"; sorry

example (a b : Bar P) : gapDown (dualBar a) (dualBar b) ↔ gapUp a b := by
  first
  | (decide; done); trace "YES:dualBar_gapDown:decide"
  | trace "NO:dualBar_gapDown:decide"; sorry

example (a b : Bar P) : gapDown (dualBar a) (dualBar b) ↔ gapUp a b := by
  first
  | (simp; done); trace "YES:dualBar_gapDown:simp"
  | trace "NO:dualBar_gapDown:simp"; sorry

example (a b : Bar P) : gapDown (dualBar a) (dualBar b) ↔ gapUp a b := by
  first
  | (omega; done); trace "YES:dualBar_gapDown:omega"
  | trace "NO:dualBar_gapDown:omega"; sorry

example (a b : Bar P) : gapDown (dualBar a) (dualBar b) ↔ gapUp a b := by
  first
  | (grind; done); trace "YES:dualBar_gapDown:grind"
  | trace "NO:dualBar_gapDown:grind"; sorry

example (a b : Bar P) : gapDown (dualBar a) (dualBar b) ↔ gapUp a b := by
  first
  | (aesop; done); trace "YES:dualBar_gapDown:aesop"
  | trace "NO:dualBar_gapDown:aesop"; sorry

example (a b : Bar P) :
    (dualBar a).strictUp (dualBar b) ↔ a.strictDown b := by
  first
  | (rfl; done); trace "YES:dualBar_strictUp:rfl"
  | trace "NO:dualBar_strictUp:rfl"; sorry

example (a b : Bar P) :
    (dualBar a).strictUp (dualBar b) ↔ a.strictDown b := by
  first
  | (decide; done); trace "YES:dualBar_strictUp:decide"
  | trace "NO:dualBar_strictUp:decide"; sorry

example (a b : Bar P) :
    (dualBar a).strictUp (dualBar b) ↔ a.strictDown b := by
  first
  | (simp; done); trace "YES:dualBar_strictUp:simp"
  | trace "NO:dualBar_strictUp:simp"; sorry

example (a b : Bar P) :
    (dualBar a).strictUp (dualBar b) ↔ a.strictDown b := by
  first
  | (omega; done); trace "YES:dualBar_strictUp:omega"
  | trace "NO:dualBar_strictUp:omega"; sorry

example (a b : Bar P) :
    (dualBar a).strictUp (dualBar b) ↔ a.strictDown b := by
  first
  | (grind; done); trace "YES:dualBar_strictUp:grind"
  | trace "NO:dualBar_strictUp:grind"; sorry

example (a b : Bar P) :
    (dualBar a).strictUp (dualBar b) ↔ a.strictDown b := by
  first
  | (aesop; done); trace "YES:dualBar_strictUp:aesop"
  | trace "NO:dualBar_strictUp:aesop"; sorry

example (a b : Bar P) :
    (dualBar a).strictDown (dualBar b) ↔ a.strictUp b := by
  first
  | (rfl; done); trace "YES:dualBar_strictDown:rfl"
  | trace "NO:dualBar_strictDown:rfl"; sorry

example (a b : Bar P) :
    (dualBar a).strictDown (dualBar b) ↔ a.strictUp b := by
  first
  | (decide; done); trace "YES:dualBar_strictDown:decide"
  | trace "NO:dualBar_strictDown:decide"; sorry

example (a b : Bar P) :
    (dualBar a).strictDown (dualBar b) ↔ a.strictUp b := by
  first
  | (simp; done); trace "YES:dualBar_strictDown:simp"
  | trace "NO:dualBar_strictDown:simp"; sorry

example (a b : Bar P) :
    (dualBar a).strictDown (dualBar b) ↔ a.strictUp b := by
  first
  | (omega; done); trace "YES:dualBar_strictDown:omega"
  | trace "NO:dualBar_strictDown:omega"; sorry

example (a b : Bar P) :
    (dualBar a).strictDown (dualBar b) ↔ a.strictUp b := by
  first
  | (grind; done); trace "YES:dualBar_strictDown:grind"
  | trace "NO:dualBar_strictDown:grind"; sorry

example (a b : Bar P) :
    (dualBar a).strictDown (dualBar b) ↔ a.strictUp b := by
  first
  | (aesop; done); trace "YES:dualBar_strictDown:aesop"
  | trace "NO:dualBar_strictDown:aesop"; sorry

example (f : OrderEmb P Q) : Function.Injective f.apply := by
  first
  | (rfl; done); trace "YES:emb_injective:rfl"
  | trace "NO:emb_injective:rfl"; sorry

example (f : OrderEmb P Q) : Function.Injective f.apply := by
  first
  | (decide; done); trace "YES:emb_injective:decide"
  | trace "NO:emb_injective:decide"; sorry

example (f : OrderEmb P Q) : Function.Injective f.apply := by
  first
  | (simp; done); trace "YES:emb_injective:simp"
  | trace "NO:emb_injective:simp"; sorry

example (f : OrderEmb P Q) : Function.Injective f.apply := by
  first
  | (omega; done); trace "YES:emb_injective:omega"
  | trace "NO:emb_injective:omega"; sorry

example (f : OrderEmb P Q) : Function.Injective f.apply := by
  first
  | (grind; done); trace "YES:emb_injective:grind"
  | trace "NO:emb_injective:grind"; sorry

example (f : OrderEmb P Q) : Function.Injective f.apply := by
  first
  | (aesop; done); trace "YES:emb_injective:aesop"
  | trace "NO:emb_injective:aesop"; sorry

example (f : OrderEmb P Q) : StrictMono f.apply := by
  first
  | (rfl; done); trace "YES:emb_strictMono:rfl"
  | trace "NO:emb_strictMono:rfl"; sorry

example (f : OrderEmb P Q) : StrictMono f.apply := by
  first
  | (decide; done); trace "YES:emb_strictMono:decide"
  | trace "NO:emb_strictMono:decide"; sorry

example (f : OrderEmb P Q) : StrictMono f.apply := by
  first
  | (simp; done); trace "YES:emb_strictMono:simp"
  | trace "NO:emb_strictMono:simp"; sorry

example (f : OrderEmb P Q) : StrictMono f.apply := by
  first
  | (omega; done); trace "YES:emb_strictMono:omega"
  | trace "NO:emb_strictMono:omega"; sorry

example (f : OrderEmb P Q) : StrictMono f.apply := by
  first
  | (grind; done); trace "YES:emb_strictMono:grind"
  | trace "NO:emb_strictMono:grind"; sorry

example (f : OrderEmb P Q) : StrictMono f.apply := by
  first
  | (aesop; done); trace "YES:emb_strictMono:aesop"
  | trace "NO:emb_strictMono:aesop"; sorry

example (f : OrderEmb P Q) : Function.Injective (mapBarEmb f) := by
  first
  | (rfl; done); trace "YES:mapBarEmb_injective:rfl"
  | trace "NO:mapBarEmb_injective:rfl"; sorry

example (f : OrderEmb P Q) : Function.Injective (mapBarEmb f) := by
  first
  | (decide; done); trace "YES:mapBarEmb_injective:decide"
  | trace "NO:mapBarEmb_injective:decide"; sorry

example (f : OrderEmb P Q) : Function.Injective (mapBarEmb f) := by
  first
  | (simp; done); trace "YES:mapBarEmb_injective:simp"
  | trace "NO:mapBarEmb_injective:simp"; sorry

example (f : OrderEmb P Q) : Function.Injective (mapBarEmb f) := by
  first
  | (omega; done); trace "YES:mapBarEmb_injective:omega"
  | trace "NO:mapBarEmb_injective:omega"; sorry

example (f : OrderEmb P Q) : Function.Injective (mapBarEmb f) := by
  first
  | (grind; done); trace "YES:mapBarEmb_injective:grind"
  | trace "NO:mapBarEmb_injective:grind"; sorry

example (f : OrderEmb P Q) : Function.Injective (mapBarEmb f) := by
  first
  | (aesop; done); trace "YES:mapBarEmb_injective:aesop"
  | trace "NO:mapBarEmb_injective:aesop"; sorry

example (b : Bar P) : mapBarEmb embId b = b := by
  first
  | (rfl; done); trace "YES:mapBarEmb_id:rfl"
  | trace "NO:mapBarEmb_id:rfl"; sorry

example (b : Bar P) : mapBarEmb embId b = b := by
  first
  | (decide; done); trace "YES:mapBarEmb_id:decide"
  | trace "NO:mapBarEmb_id:decide"; sorry

example (b : Bar P) : mapBarEmb embId b = b := by
  first
  | (simp; done); trace "YES:mapBarEmb_id:simp"
  | trace "NO:mapBarEmb_id:simp"; sorry

example (b : Bar P) : mapBarEmb embId b = b := by
  first
  | (omega; done); trace "YES:mapBarEmb_id:omega"
  | trace "NO:mapBarEmb_id:omega"; sorry

example (b : Bar P) : mapBarEmb embId b = b := by
  first
  | (grind; done); trace "YES:mapBarEmb_id:grind"
  | trace "NO:mapBarEmb_id:grind"; sorry

example (b : Bar P) : mapBarEmb embId b = b := by
  first
  | (aesop; done); trace "YES:mapBarEmb_id:aesop"
  | trace "NO:mapBarEmb_id:aesop"; sorry

example (g : OrderEmb Q R) (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb (embComp g f) b = mapBarEmb g (mapBarEmb f b) := by
  first
  | (rfl; done); trace "YES:mapBarEmb_comp:rfl"
  | trace "NO:mapBarEmb_comp:rfl"; sorry

example (g : OrderEmb Q R) (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb (embComp g f) b = mapBarEmb g (mapBarEmb f b) := by
  first
  | (decide; done); trace "YES:mapBarEmb_comp:decide"
  | trace "NO:mapBarEmb_comp:decide"; sorry

example (g : OrderEmb Q R) (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb (embComp g f) b = mapBarEmb g (mapBarEmb f b) := by
  first
  | (simp; done); trace "YES:mapBarEmb_comp:simp"
  | trace "NO:mapBarEmb_comp:simp"; sorry

example (g : OrderEmb Q R) (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb (embComp g f) b = mapBarEmb g (mapBarEmb f b) := by
  first
  | (omega; done); trace "YES:mapBarEmb_comp:omega"
  | trace "NO:mapBarEmb_comp:omega"; sorry

example (g : OrderEmb Q R) (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb (embComp g f) b = mapBarEmb g (mapBarEmb f b) := by
  first
  | (grind; done); trace "YES:mapBarEmb_comp:grind"
  | trace "NO:mapBarEmb_comp:grind"; sorry

example (g : OrderEmb Q R) (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb (embComp g f) b = mapBarEmb g (mapBarEmb f b) := by
  first
  | (aesop; done); trace "YES:mapBarEmb_comp:aesop"
  | trace "NO:mapBarEmb_comp:aesop"; sorry

example (f : OrderEmb P Q) (b : Bar P) :
    dualBar (mapBarEmb f b) = mapBarEmb (embDual f) (dualBar b) := by
  first
  | (rfl; done); trace "YES:mapBarEmb_dualBar:rfl"
  | trace "NO:mapBarEmb_dualBar:rfl"; sorry

example (f : OrderEmb P Q) (b : Bar P) :
    dualBar (mapBarEmb f b) = mapBarEmb (embDual f) (dualBar b) := by
  first
  | (decide; done); trace "YES:mapBarEmb_dualBar:decide"
  | trace "NO:mapBarEmb_dualBar:decide"; sorry

example (f : OrderEmb P Q) (b : Bar P) :
    dualBar (mapBarEmb f b) = mapBarEmb (embDual f) (dualBar b) := by
  first
  | (simp; done); trace "YES:mapBarEmb_dualBar:simp"
  | trace "NO:mapBarEmb_dualBar:simp"; sorry

example (f : OrderEmb P Q) (b : Bar P) :
    dualBar (mapBarEmb f b) = mapBarEmb (embDual f) (dualBar b) := by
  first
  | (omega; done); trace "YES:mapBarEmb_dualBar:omega"
  | trace "NO:mapBarEmb_dualBar:omega"; sorry

example (f : OrderEmb P Q) (b : Bar P) :
    dualBar (mapBarEmb f b) = mapBarEmb (embDual f) (dualBar b) := by
  first
  | (grind; done); trace "YES:mapBarEmb_dualBar:grind"
  | trace "NO:mapBarEmb_dualBar:grind"; sorry

example (f : OrderEmb P Q) (b : Bar P) :
    dualBar (mapBarEmb f b) = mapBarEmb (embDual f) (dualBar b) := by
  first
  | (aesop; done); trace "YES:mapBarEmb_dualBar:aesop"
  | trace "NO:mapBarEmb_dualBar:aesop"; sorry

example (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb f b = (embQuantizer f).mapBar b := by
  first
  | (rfl; done); trace "YES:mapBarEmb_eq_mapBar:rfl"
  | trace "NO:mapBarEmb_eq_mapBar:rfl"; sorry

example (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb f b = (embQuantizer f).mapBar b := by
  first
  | (decide; done); trace "YES:mapBarEmb_eq_mapBar:decide"
  | trace "NO:mapBarEmb_eq_mapBar:decide"; sorry

example (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb f b = (embQuantizer f).mapBar b := by
  first
  | (simp; done); trace "YES:mapBarEmb_eq_mapBar:simp"
  | trace "NO:mapBarEmb_eq_mapBar:simp"; sorry

example (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb f b = (embQuantizer f).mapBar b := by
  first
  | (omega; done); trace "YES:mapBarEmb_eq_mapBar:omega"
  | trace "NO:mapBarEmb_eq_mapBar:omega"; sorry

example (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb f b = (embQuantizer f).mapBar b := by
  first
  | (grind; done); trace "YES:mapBarEmb_eq_mapBar:grind"
  | trace "NO:mapBarEmb_eq_mapBar:grind"; sorry

example (f : OrderEmb P Q) (b : Bar P) :
    mapBarEmb f b = (embQuantizer f).mapBar b := by
  first
  | (aesop; done); trace "YES:mapBarEmb_eq_mapBar:aesop"
  | trace "NO:mapBarEmb_eq_mapBar:aesop"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).contains (mapBarEmb f b) ↔ a.contains b := by
  first
  | (rfl; done); trace "YES:mapBarEmb_contains:rfl"
  | trace "NO:mapBarEmb_contains:rfl"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).contains (mapBarEmb f b) ↔ a.contains b := by
  first
  | (decide; done); trace "YES:mapBarEmb_contains:decide"
  | trace "NO:mapBarEmb_contains:decide"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).contains (mapBarEmb f b) ↔ a.contains b := by
  first
  | (simp; done); trace "YES:mapBarEmb_contains:simp"
  | trace "NO:mapBarEmb_contains:simp"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).contains (mapBarEmb f b) ↔ a.contains b := by
  first
  | (omega; done); trace "YES:mapBarEmb_contains:omega"
  | trace "NO:mapBarEmb_contains:omega"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).contains (mapBarEmb f b) ↔ a.contains b := by
  first
  | (grind; done); trace "YES:mapBarEmb_contains:grind"
  | trace "NO:mapBarEmb_contains:grind"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).contains (mapBarEmb f b) ↔ a.contains b := by
  first
  | (aesop; done); trace "YES:mapBarEmb_contains:aesop"
  | trace "NO:mapBarEmb_contains:aesop"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    gapUp (mapBarEmb f a) (mapBarEmb f b) ↔ gapUp a b := by
  first
  | (rfl; done); trace "YES:mapBarEmb_gapUp:rfl"
  | trace "NO:mapBarEmb_gapUp:rfl"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    gapUp (mapBarEmb f a) (mapBarEmb f b) ↔ gapUp a b := by
  first
  | (decide; done); trace "YES:mapBarEmb_gapUp:decide"
  | trace "NO:mapBarEmb_gapUp:decide"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    gapUp (mapBarEmb f a) (mapBarEmb f b) ↔ gapUp a b := by
  first
  | (simp; done); trace "YES:mapBarEmb_gapUp:simp"
  | trace "NO:mapBarEmb_gapUp:simp"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    gapUp (mapBarEmb f a) (mapBarEmb f b) ↔ gapUp a b := by
  first
  | (omega; done); trace "YES:mapBarEmb_gapUp:omega"
  | trace "NO:mapBarEmb_gapUp:omega"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    gapUp (mapBarEmb f a) (mapBarEmb f b) ↔ gapUp a b := by
  first
  | (grind; done); trace "YES:mapBarEmb_gapUp:grind"
  | trace "NO:mapBarEmb_gapUp:grind"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    gapUp (mapBarEmb f a) (mapBarEmb f b) ↔ gapUp a b := by
  first
  | (aesop; done); trace "YES:mapBarEmb_gapUp:aesop"
  | trace "NO:mapBarEmb_gapUp:aesop"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    gapDown (mapBarEmb f a) (mapBarEmb f b) ↔ gapDown a b := by
  first
  | (rfl; done); trace "YES:mapBarEmb_gapDown:rfl"
  | trace "NO:mapBarEmb_gapDown:rfl"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    gapDown (mapBarEmb f a) (mapBarEmb f b) ↔ gapDown a b := by
  first
  | (decide; done); trace "YES:mapBarEmb_gapDown:decide"
  | trace "NO:mapBarEmb_gapDown:decide"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    gapDown (mapBarEmb f a) (mapBarEmb f b) ↔ gapDown a b := by
  first
  | (simp; done); trace "YES:mapBarEmb_gapDown:simp"
  | trace "NO:mapBarEmb_gapDown:simp"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    gapDown (mapBarEmb f a) (mapBarEmb f b) ↔ gapDown a b := by
  first
  | (omega; done); trace "YES:mapBarEmb_gapDown:omega"
  | trace "NO:mapBarEmb_gapDown:omega"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    gapDown (mapBarEmb f a) (mapBarEmb f b) ↔ gapDown a b := by
  first
  | (grind; done); trace "YES:mapBarEmb_gapDown:grind"
  | trace "NO:mapBarEmb_gapDown:grind"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    gapDown (mapBarEmb f a) (mapBarEmb f b) ↔ gapDown a b := by
  first
  | (aesop; done); trace "YES:mapBarEmb_gapDown:aesop"
  | trace "NO:mapBarEmb_gapDown:aesop"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictUp (mapBarEmb f b) ↔ a.strictUp b := by
  first
  | (rfl; done); trace "YES:mapBarEmb_strictUp:rfl"
  | trace "NO:mapBarEmb_strictUp:rfl"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictUp (mapBarEmb f b) ↔ a.strictUp b := by
  first
  | (decide; done); trace "YES:mapBarEmb_strictUp:decide"
  | trace "NO:mapBarEmb_strictUp:decide"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictUp (mapBarEmb f b) ↔ a.strictUp b := by
  first
  | (simp; done); trace "YES:mapBarEmb_strictUp:simp"
  | trace "NO:mapBarEmb_strictUp:simp"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictUp (mapBarEmb f b) ↔ a.strictUp b := by
  first
  | (omega; done); trace "YES:mapBarEmb_strictUp:omega"
  | trace "NO:mapBarEmb_strictUp:omega"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictUp (mapBarEmb f b) ↔ a.strictUp b := by
  first
  | (grind; done); trace "YES:mapBarEmb_strictUp:grind"
  | trace "NO:mapBarEmb_strictUp:grind"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictUp (mapBarEmb f b) ↔ a.strictUp b := by
  first
  | (aesop; done); trace "YES:mapBarEmb_strictUp:aesop"
  | trace "NO:mapBarEmb_strictUp:aesop"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictDown (mapBarEmb f b) ↔ a.strictDown b := by
  first
  | (rfl; done); trace "YES:mapBarEmb_strictDown:rfl"
  | trace "NO:mapBarEmb_strictDown:rfl"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictDown (mapBarEmb f b) ↔ a.strictDown b := by
  first
  | (decide; done); trace "YES:mapBarEmb_strictDown:decide"
  | trace "NO:mapBarEmb_strictDown:decide"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictDown (mapBarEmb f b) ↔ a.strictDown b := by
  first
  | (simp; done); trace "YES:mapBarEmb_strictDown:simp"
  | trace "NO:mapBarEmb_strictDown:simp"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictDown (mapBarEmb f b) ↔ a.strictDown b := by
  first
  | (omega; done); trace "YES:mapBarEmb_strictDown:omega"
  | trace "NO:mapBarEmb_strictDown:omega"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictDown (mapBarEmb f b) ↔ a.strictDown b := by
  first
  | (grind; done); trace "YES:mapBarEmb_strictDown:grind"
  | trace "NO:mapBarEmb_strictDown:grind"; sorry

example (f : OrderEmb P Q) (a b : Bar P) :
    (mapBarEmb f a).strictDown (mapBarEmb f b) ↔ a.strictDown b := by
  first
  | (aesop; done); trace "YES:mapBarEmb_strictDown:aesop"
  | trace "NO:mapBarEmb_strictDown:aesop"; sorry

example (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictAbove (mapBarEmb f a) (f.apply p) ↔ strictAbove a p := by
  first
  | (rfl; done); trace "YES:mapBarEmb_strictAbove:rfl"
  | trace "NO:mapBarEmb_strictAbove:rfl"; sorry

example (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictAbove (mapBarEmb f a) (f.apply p) ↔ strictAbove a p := by
  first
  | (decide; done); trace "YES:mapBarEmb_strictAbove:decide"
  | trace "NO:mapBarEmb_strictAbove:decide"; sorry

example (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictAbove (mapBarEmb f a) (f.apply p) ↔ strictAbove a p := by
  first
  | (simp; done); trace "YES:mapBarEmb_strictAbove:simp"
  | trace "NO:mapBarEmb_strictAbove:simp"; sorry

example (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictAbove (mapBarEmb f a) (f.apply p) ↔ strictAbove a p := by
  first
  | (omega; done); trace "YES:mapBarEmb_strictAbove:omega"
  | trace "NO:mapBarEmb_strictAbove:omega"; sorry

example (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictAbove (mapBarEmb f a) (f.apply p) ↔ strictAbove a p := by
  first
  | (grind; done); trace "YES:mapBarEmb_strictAbove:grind"
  | trace "NO:mapBarEmb_strictAbove:grind"; sorry

example (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictAbove (mapBarEmb f a) (f.apply p) ↔ strictAbove a p := by
  first
  | (aesop; done); trace "YES:mapBarEmb_strictAbove:aesop"
  | trace "NO:mapBarEmb_strictAbove:aesop"; sorry

example (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictBelow (mapBarEmb f a) (f.apply p) ↔ strictBelow a p := by
  first
  | (rfl; done); trace "YES:mapBarEmb_strictBelow:rfl"
  | trace "NO:mapBarEmb_strictBelow:rfl"; sorry

example (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictBelow (mapBarEmb f a) (f.apply p) ↔ strictBelow a p := by
  first
  | (decide; done); trace "YES:mapBarEmb_strictBelow:decide"
  | trace "NO:mapBarEmb_strictBelow:decide"; sorry

example (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictBelow (mapBarEmb f a) (f.apply p) ↔ strictBelow a p := by
  first
  | (simp; done); trace "YES:mapBarEmb_strictBelow:simp"
  | trace "NO:mapBarEmb_strictBelow:simp"; sorry

example (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictBelow (mapBarEmb f a) (f.apply p) ↔ strictBelow a p := by
  first
  | (omega; done); trace "YES:mapBarEmb_strictBelow:omega"
  | trace "NO:mapBarEmb_strictBelow:omega"; sorry

example (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictBelow (mapBarEmb f a) (f.apply p) ↔ strictBelow a p := by
  first
  | (grind; done); trace "YES:mapBarEmb_strictBelow:grind"
  | trace "NO:mapBarEmb_strictBelow:grind"; sorry

example (f : OrderEmb P Q) (a : Bar P) (p : P) :
    strictBelow (mapBarEmb f a) (f.apply p) ↔ strictBelow a p := by
  first
  | (aesop; done); trace "YES:mapBarEmb_strictBelow:aesop"
  | trace "NO:mapBarEmb_strictBelow:aesop"; sorry

example {S : Type v} [LinearOrder S] (xs : List (Bar S)) :
    SameOrderType xs xs := by
  first
  | (rfl; done); trace "YES:sameOrderType_refl:rfl"
  | trace "NO:sameOrderType_refl:rfl"; sorry

example {S : Type v} [LinearOrder S] (xs : List (Bar S)) :
    SameOrderType xs xs := by
  first
  | (decide; done); trace "YES:sameOrderType_refl:decide"
  | trace "NO:sameOrderType_refl:decide"; sorry

example {S : Type v} [LinearOrder S] (xs : List (Bar S)) :
    SameOrderType xs xs := by
  first
  | (simp; done); trace "YES:sameOrderType_refl:simp"
  | trace "NO:sameOrderType_refl:simp"; sorry

example {S : Type v} [LinearOrder S] (xs : List (Bar S)) :
    SameOrderType xs xs := by
  first
  | (omega; done); trace "YES:sameOrderType_refl:omega"
  | trace "NO:sameOrderType_refl:omega"; sorry

example {S : Type v} [LinearOrder S] (xs : List (Bar S)) :
    SameOrderType xs xs := by
  first
  | (grind; done); trace "YES:sameOrderType_refl:grind"
  | trace "NO:sameOrderType_refl:grind"; sorry

example {S : Type v} [LinearOrder S] (xs : List (Bar S)) :
    SameOrderType xs xs := by
  first
  | (aesop; done); trace "YES:sameOrderType_refl:aesop"
  | trace "NO:sameOrderType_refl:aesop"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    SameOrderType ys xs := by
  first
  | (rfl; done); trace "YES:sameOrderType_symm:rfl"
  | trace "NO:sameOrderType_symm:rfl"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    SameOrderType ys xs := by
  first
  | (decide; done); trace "YES:sameOrderType_symm:decide"
  | trace "NO:sameOrderType_symm:decide"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    SameOrderType ys xs := by
  first
  | (simp; done); trace "YES:sameOrderType_symm:simp"
  | trace "NO:sameOrderType_symm:simp"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    SameOrderType ys xs := by
  first
  | (omega; done); trace "YES:sameOrderType_symm:omega"
  | trace "NO:sameOrderType_symm:omega"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    SameOrderType ys xs := by
  first
  | (grind; done); trace "YES:sameOrderType_symm:grind"
  | trace "NO:sameOrderType_symm:grind"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    SameOrderType ys xs := by
  first
  | (aesop; done); trace "YES:sameOrderType_symm:aesop"
  | trace "NO:sameOrderType_symm:aesop"; sorry

example {S : Type u} {T : Type v} {U : Type w}
    [LinearOrder S] [LinearOrder T] [LinearOrder U]
    {xs : List (Bar S)} {ys : List (Bar T)} {zs : List (Bar U)}
    (h1 : SameOrderType xs ys) (h2 : SameOrderType ys zs) : SameOrderType xs zs := by
  first
  | (rfl; done); trace "YES:sameOrderType_trans:rfl"
  | trace "NO:sameOrderType_trans:rfl"; sorry

example {S : Type u} {T : Type v} {U : Type w}
    [LinearOrder S] [LinearOrder T] [LinearOrder U]
    {xs : List (Bar S)} {ys : List (Bar T)} {zs : List (Bar U)}
    (h1 : SameOrderType xs ys) (h2 : SameOrderType ys zs) : SameOrderType xs zs := by
  first
  | (decide; done); trace "YES:sameOrderType_trans:decide"
  | trace "NO:sameOrderType_trans:decide"; sorry

example {S : Type u} {T : Type v} {U : Type w}
    [LinearOrder S] [LinearOrder T] [LinearOrder U]
    {xs : List (Bar S)} {ys : List (Bar T)} {zs : List (Bar U)}
    (h1 : SameOrderType xs ys) (h2 : SameOrderType ys zs) : SameOrderType xs zs := by
  first
  | (simp; done); trace "YES:sameOrderType_trans:simp"
  | trace "NO:sameOrderType_trans:simp"; sorry

example {S : Type u} {T : Type v} {U : Type w}
    [LinearOrder S] [LinearOrder T] [LinearOrder U]
    {xs : List (Bar S)} {ys : List (Bar T)} {zs : List (Bar U)}
    (h1 : SameOrderType xs ys) (h2 : SameOrderType ys zs) : SameOrderType xs zs := by
  first
  | (omega; done); trace "YES:sameOrderType_trans:omega"
  | trace "NO:sameOrderType_trans:omega"; sorry

example {S : Type u} {T : Type v} {U : Type w}
    [LinearOrder S] [LinearOrder T] [LinearOrder U]
    {xs : List (Bar S)} {ys : List (Bar T)} {zs : List (Bar U)}
    (h1 : SameOrderType xs ys) (h2 : SameOrderType ys zs) : SameOrderType xs zs := by
  first
  | (grind; done); trace "YES:sameOrderType_trans:grind"
  | trace "NO:sameOrderType_trans:grind"; sorry

example {S : Type u} {T : Type v} {U : Type w}
    [LinearOrder S] [LinearOrder T] [LinearOrder U]
    {xs : List (Bar S)} {ys : List (Bar T)} {zs : List (Bar U)}
    (h1 : SameOrderType xs ys) (h2 : SameOrderType ys zs) : SameOrderType xs zs := by
  first
  | (aesop; done); trace "YES:sameOrderType_trans:aesop"
  | trace "NO:sameOrderType_trans:aesop"; sorry

example (f : OrderEmb P Q) (xs : List (Bar P)) :
    SameOrderType xs (xs.map (mapBarEmb f)) := by
  first
  | (rfl; done); trace "YES:sameOrderType_map_emb:rfl"
  | trace "NO:sameOrderType_map_emb:rfl"; sorry

example (f : OrderEmb P Q) (xs : List (Bar P)) :
    SameOrderType xs (xs.map (mapBarEmb f)) := by
  first
  | (decide; done); trace "YES:sameOrderType_map_emb:decide"
  | trace "NO:sameOrderType_map_emb:decide"; sorry

example (f : OrderEmb P Q) (xs : List (Bar P)) :
    SameOrderType xs (xs.map (mapBarEmb f)) := by
  first
  | (simp; done); trace "YES:sameOrderType_map_emb:simp"
  | trace "NO:sameOrderType_map_emb:simp"; sorry

example (f : OrderEmb P Q) (xs : List (Bar P)) :
    SameOrderType xs (xs.map (mapBarEmb f)) := by
  first
  | (omega; done); trace "YES:sameOrderType_map_emb:omega"
  | trace "NO:sameOrderType_map_emb:omega"; sorry

example (f : OrderEmb P Q) (xs : List (Bar P)) :
    SameOrderType xs (xs.map (mapBarEmb f)) := by
  first
  | (grind; done); trace "YES:sameOrderType_map_emb:grind"
  | trace "NO:sameOrderType_map_emb:grind"; sorry

example (f : OrderEmb P Q) (xs : List (Bar P)) :
    SameOrderType xs (xs.map (mapBarEmb f)) := by
  first
  | (aesop; done); trace "YES:sameOrderType_map_emb:aesop"
  | trace "NO:sameOrderType_map_emb:aesop"; sorry

example (bars : List (Bar P)) :
    SameOrderType bars (SmallModel.compress bars).cells := by
  first
  | (rfl; done); trace "YES:compress_sameOrderType:rfl"
  | trace "NO:compress_sameOrderType:rfl"; sorry

example (bars : List (Bar P)) :
    SameOrderType bars (SmallModel.compress bars).cells := by
  first
  | (decide; done); trace "YES:compress_sameOrderType:decide"
  | trace "NO:compress_sameOrderType:decide"; sorry

example (bars : List (Bar P)) :
    SameOrderType bars (SmallModel.compress bars).cells := by
  first
  | (simp; done); trace "YES:compress_sameOrderType:simp"
  | trace "NO:compress_sameOrderType:simp"; sorry

example (bars : List (Bar P)) :
    SameOrderType bars (SmallModel.compress bars).cells := by
  first
  | (omega; done); trace "YES:compress_sameOrderType:omega"
  | trace "NO:compress_sameOrderType:omega"; sorry

example (bars : List (Bar P)) :
    SameOrderType bars (SmallModel.compress bars).cells := by
  first
  | (grind; done); trace "YES:compress_sameOrderType:grind"
  | trace "NO:compress_sameOrderType:grind"; sorry

example (bars : List (Bar P)) :
    SameOrderType bars (SmallModel.compress bars).cells := by
  first
  | (aesop; done); trace "YES:compress_sameOrderType:aesop"
  | trace "NO:compress_sameOrderType:aesop"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {a b : Bar S} {c d : Bar T} (h : SameOrderType [a, b] [c, d]) :
    overlaps a b ↔ overlaps c d := by
  first
  | (rfl; done); trace "YES:sameOrderType_overlaps:rfl"
  | trace "NO:sameOrderType_overlaps:rfl"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {a b : Bar S} {c d : Bar T} (h : SameOrderType [a, b] [c, d]) :
    overlaps a b ↔ overlaps c d := by
  first
  | (decide; done); trace "YES:sameOrderType_overlaps:decide"
  | trace "NO:sameOrderType_overlaps:decide"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {a b : Bar S} {c d : Bar T} (h : SameOrderType [a, b] [c, d]) :
    overlaps a b ↔ overlaps c d := by
  first
  | (simp; done); trace "YES:sameOrderType_overlaps:simp"
  | trace "NO:sameOrderType_overlaps:simp"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {a b : Bar S} {c d : Bar T} (h : SameOrderType [a, b] [c, d]) :
    overlaps a b ↔ overlaps c d := by
  first
  | (omega; done); trace "YES:sameOrderType_overlaps:omega"
  | trace "NO:sameOrderType_overlaps:omega"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {a b : Bar S} {c d : Bar T} (h : SameOrderType [a, b] [c, d]) :
    overlaps a b ↔ overlaps c d := by
  first
  | (grind; done); trace "YES:sameOrderType_overlaps:grind"
  | trace "NO:sameOrderType_overlaps:grind"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {a b : Bar S} {c d : Bar T} (h : SameOrderType [a, b] [c, d]) :
    overlaps a b ↔ overlaps c d := by
  first
  | (aesop; done); trace "YES:sameOrderType_overlaps:aesop"
  | trace "NO:sameOrderType_overlaps:aesop"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    overlapsList? xs ↔ overlapsList? ys := by
  first
  | (rfl; done); trace "YES:sameOrderType_overlapsList?:rfl"
  | trace "NO:sameOrderType_overlapsList?:rfl"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    overlapsList? xs ↔ overlapsList? ys := by
  first
  | (decide; done); trace "YES:sameOrderType_overlapsList?:decide"
  | trace "NO:sameOrderType_overlapsList?:decide"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    overlapsList? xs ↔ overlapsList? ys := by
  first
  | (simp; done); trace "YES:sameOrderType_overlapsList?:simp"
  | trace "NO:sameOrderType_overlapsList?:simp"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    overlapsList? xs ↔ overlapsList? ys := by
  first
  | (omega; done); trace "YES:sameOrderType_overlapsList?:omega"
  | trace "NO:sameOrderType_overlapsList?:omega"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    overlapsList? xs ↔ overlapsList? ys := by
  first
  | (grind; done); trace "YES:sameOrderType_overlapsList?:grind"
  | trace "NO:sameOrderType_overlapsList?:grind"; sorry

example {S : Type v} {T : Type w} [LinearOrder S] [LinearOrder T]
    {xs : List (Bar S)} {ys : List (Bar T)} (h : SameOrderType xs ys) :
    overlapsList? xs ↔ overlapsList? ys := by
  first
  | (aesop; done); trace "YES:sameOrderType_overlapsList?:aesop"
  | trace "NO:sameOrderType_overlapsList?:aesop"; sorry

example {n : Nat}
    (Φ : ∀ (T : Type) [LinearOrder T], List (Bar T) → Prop)
    (hΦ : ∀ (S T : Type) [LinearOrder S] [LinearOrder T] (xs : List (Bar S)) (ys : List (Bar T)),
      SameOrderType xs ys → (Φ S xs ↔ Φ T ys))
    (hsmall : ∀ cells : List (Bar (Fin (2 * n + 1))), cells.length = n →
      Φ (Fin (2 * n + 1)) cells) :
    ∀ (T : Type) [LinearOrder T] (bars : List (Bar T)), bars.length = n → Φ T bars := by
  first
  | (rfl; done); trace "YES:small_model_reduction:rfl"
  | trace "NO:small_model_reduction:rfl"; sorry

example {n : Nat}
    (Φ : ∀ (T : Type) [LinearOrder T], List (Bar T) → Prop)
    (hΦ : ∀ (S T : Type) [LinearOrder S] [LinearOrder T] (xs : List (Bar S)) (ys : List (Bar T)),
      SameOrderType xs ys → (Φ S xs ↔ Φ T ys))
    (hsmall : ∀ cells : List (Bar (Fin (2 * n + 1))), cells.length = n →
      Φ (Fin (2 * n + 1)) cells) :
    ∀ (T : Type) [LinearOrder T] (bars : List (Bar T)), bars.length = n → Φ T bars := by
  first
  | (decide; done); trace "YES:small_model_reduction:decide"
  | trace "NO:small_model_reduction:decide"; sorry

example {n : Nat}
    (Φ : ∀ (T : Type) [LinearOrder T], List (Bar T) → Prop)
    (hΦ : ∀ (S T : Type) [LinearOrder S] [LinearOrder T] (xs : List (Bar S)) (ys : List (Bar T)),
      SameOrderType xs ys → (Φ S xs ↔ Φ T ys))
    (hsmall : ∀ cells : List (Bar (Fin (2 * n + 1))), cells.length = n →
      Φ (Fin (2 * n + 1)) cells) :
    ∀ (T : Type) [LinearOrder T] (bars : List (Bar T)), bars.length = n → Φ T bars := by
  first
  | (simp; done); trace "YES:small_model_reduction:simp"
  | trace "NO:small_model_reduction:simp"; sorry

example {n : Nat}
    (Φ : ∀ (T : Type) [LinearOrder T], List (Bar T) → Prop)
    (hΦ : ∀ (S T : Type) [LinearOrder S] [LinearOrder T] (xs : List (Bar S)) (ys : List (Bar T)),
      SameOrderType xs ys → (Φ S xs ↔ Φ T ys))
    (hsmall : ∀ cells : List (Bar (Fin (2 * n + 1))), cells.length = n →
      Φ (Fin (2 * n + 1)) cells) :
    ∀ (T : Type) [LinearOrder T] (bars : List (Bar T)), bars.length = n → Φ T bars := by
  first
  | (omega; done); trace "YES:small_model_reduction:omega"
  | trace "NO:small_model_reduction:omega"; sorry

example {n : Nat}
    (Φ : ∀ (T : Type) [LinearOrder T], List (Bar T) → Prop)
    (hΦ : ∀ (S T : Type) [LinearOrder S] [LinearOrder T] (xs : List (Bar S)) (ys : List (Bar T)),
      SameOrderType xs ys → (Φ S xs ↔ Φ T ys))
    (hsmall : ∀ cells : List (Bar (Fin (2 * n + 1))), cells.length = n →
      Φ (Fin (2 * n + 1)) cells) :
    ∀ (T : Type) [LinearOrder T] (bars : List (Bar T)), bars.length = n → Φ T bars := by
  first
  | (grind; done); trace "YES:small_model_reduction:grind"
  | trace "NO:small_model_reduction:grind"; sorry

example {n : Nat}
    (Φ : ∀ (T : Type) [LinearOrder T], List (Bar T) → Prop)
    (hΦ : ∀ (S T : Type) [LinearOrder S] [LinearOrder T] (xs : List (Bar S)) (ys : List (Bar T)),
      SameOrderType xs ys → (Φ S xs ↔ Φ T ys))
    (hsmall : ∀ cells : List (Bar (Fin (2 * n + 1))), cells.length = n →
      Φ (Fin (2 * n + 1)) cells) :
    ∀ (T : Type) [LinearOrder T] (bars : List (Bar T)), bars.length = n → Φ T bars := by
  first
  | (aesop; done); trace "YES:small_model_reduction:aesop"
  | trace "NO:small_model_reduction:aesop"; sorry

end Chan.Proofs.SymmetryBasics