module

public import ChanLab.Proved.Base.TernaryResidual

/-! 在已封规范棒之后继续原生包含处理；保留待定末根、方向和原始下标。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual

open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt ScanCore Fold Guard

namespace PenRead.Raw
universe u
variable {P : Type u} [LinearOrder P]
def wmark (a b c:Bar P):Option (Mark P):=
 match classifyTriple a b c with
 | some .top=>some (.top,b.hi)
 | some .bottom=>some (.bottom,b.lo)
 | _=>none
def combine (d:Dir) (a b:Bar P):Bar P:=(mergePair d (MergedBar.singleton a 0) (MergedBar.singleton b 0)).range
theorem rangeComb (d:Dir) (a b:MergedBar P):(mergePair d a b).range=combine d a.range b.range:=by cases d <;> rfl
def takeR (r:List (MergedBar P)):=r.head?.map MergedBar.range
end PenRead.Raw
namespace Guard
def Low (x:V):Prop:=x=bottom ∨ x=(.top,1)
def High (x:V):Prop:=x=top ∨ x=(.bottom,1)
instance (a b:V):Decidable (Twin a b):=inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))
instance (a:V):Decidable (Low a):=inferInstanceAs (Decidable (_ ∨ _))
instance (a:V):Decidable (High a):=inferInstanceAs (Decidable (_ ∨ _))
theorem disjointBand (a:V) (l:Low a) (h:High a):False:=by rcases l with rfl|rfl <;> rcases h with eq|eq <;> contradiction
theorem place {a b:V} (ed:Geo a b): (Low a ∧ Low b) ∨ (High a ∧ High b) ∨ Twin a b:=by
 rcases a with ⟨ak,p⟩;rcases b with ⟨bk,q⟩;cases ak <;> cases bk <;> revert p q <;> decide +kernel
end Guard
namespace ScanCore
universe u
variable {P : Type u} [LinearOrder P]
/-- 包含处理执行体状态：已落定部分（逆序）、待定末根、当前合并方向、已到达根数。 -/
structure KlineState (P : Type u) [LinearOrder P] where
  doneRev : List (MergedBar P)
  pending : Option (MergedBar P)
  dir : Dir
  count : Nat
/-- 初值：开头方向由策略给定。 -/
def KlineState.init (policy : InitIncludePolicy) : KlineState P := ⟨[], none, policy.initial, 0⟩
/-- 单步：只拿待定末根与新根比较，与 `klineNormalize.loop` 逐步对应。 -/
def KlineState.step (s : KlineState P) (b : Bar P) : KlineState P :=
  match s.pending with
  | none => ⟨s.doneRev, some (MergedBar.singleton b s.count), s.dir, s.count + 1⟩
  | some a =>
    let next := MergedBar.singleton b s.count
    if hasInclusion a.range b then ⟨s.doneRev, some (mergePair s.dir a next), s.dir, s.count + 1⟩
    else ⟨a :: s.doneRev, some next, if a.range.hi < b.hi then .up else .down, s.count + 1⟩
/-- 读数：已落定部分接待定末根。 -/
def KlineState.read (s : KlineState P) : List (MergedBar P) :=
  match s.pending with
  | none => []
  | some a => (a :: s.doneRev).reverse
end ScanCore
namespace Cycle
universe u
variable {P : Type u} [LinearOrder P]
def stream (p : InitIncludePolicy) (h : List (Bar P)) : KlineState P :=
  h.foldl KlineState.step (KlineState.init p)
theorem stream_read (policy : InitIncludePolicy) (h : List (Bar P)) :
    (stream policy h).read = klineNormalize policy h := by
  have loop_eq : ∀ (xs : List (Bar P)) (i : Nat) (dir : Dir) (doneRev : List (MergedBar P))
      (a : MergedBar P),
      KlineState.read (xs.foldl KlineState.step (⟨doneRev, some a, dir, i⟩ : KlineState P)) =
        klineNormalize.loop i dir doneRev a xs := by
    intro xs
    induction xs with
    | nil => intro i dir doneRev a; simp [KlineState.read, klineNormalize.loop]
    | cons b bs ih =>
      intro i dir doneRev a
      simp only [List.foldl_cons, KlineState.step, klineNormalize.loop]
      split_ifs <;> exact ih _ _ _ _
  cases h with
  | nil => rfl
  | cons y ys => exact loop_eq ys 1 policy.initial [] (MergedBar.singleton y 0)
theorem sane (pol:InitIncludePolicy) (h:List (Bar P)):
 let k:KlineState P:=stream pol h
 k.pending=none → k.doneRev=[]:=by
 induction h using List.reverseRecOn with
 | nil=>dsimp only;intro _;rfl
 | append_singleton a b ih=>
   dsimp only
   simp only [stream,List.foldl_append,List.foldl_cons,List.foldl_nil]
   unfold KlineState.step;split
   · simp
   · split <;> simp
def turn (a b c:Bar P):Option FractalKind:=
 match classifyTriple a b c with | some .top=>some .top | some .bottom=>some .bottom | _=>none
theorem winCases (i:Nat) (a b c:K P):
 (window3 i a b c=[] ∧ turn a.range b.range c.range=none) ∨
 ∃x,window3 i a b c=[x] ∧ x.center=i+1 ∧ x.middle=b ∧ turn a.range b.range c.range=some x.kind:=by
 cases h:classifyTriple a.range b.range c.range with
 | none=>left;simp [window3,scanFractalsFrom,turn,h]
 | some k=>cases k <;> simp [window3,scanFractalsFrom,turn,h,LocalFractal.center] <;> split <;> simp_all
end Cycle
namespace Cycle.Checked
def wide : RawBar := ⟨0,2,by decide⟩
end Cycle.Checked

end ChanLab.Base.TernaryResidual
