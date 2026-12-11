import Fork
namespace QSC
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order QCert
variable {I K P : Type} [DecidableEq I] [DecidableEq K] [LinearOrder P]

/-- 补票从三份不可信模型签出；不能把任意删过行的列表当作已签程序。 -/
structure Checked (g : Slot I → K) (ks : List (Pivot I)) (cfg : SegRuleConfig) (start : Nat)
    (want : Signature) (x y : K) where
  models : Three (Ticket I)
  guards : List (Atom K)
  compiled : prepare g ks cfg start want x y models = some guards

def certify (g : Slot I → K) (ks : List (Pivot I)) (cfg : SegRuleConfig) (start : Nat)
    (want : Signature) (x y : K) (zs : Three (Ticket I)) :
    Option (Checked g ks cfg start want x y) :=
  match h : prepare g ks cfg start want x y zs with
  | some gs => some ⟨zs,gs,h⟩
  | none => none

/-- 上线只验已有笔票、候选键身份、剩余原子。没有运行目标段规或选枢器。 -/
def accept {g : Slot I → K} {ks cfg start want x y} (c : Checked g ks cfg start want x y)
    (v : K → P) (t : I → Bar P) (p : InitIncludePolicy) (r : PenRule)
    (js : List I) (log : Prog.Log (Query I)) : Bool :=
  decide (Prog.verify (oracle t) (readyQ p r js) log = some (some ks)) && c.guards.all (Atom.test v)

theorem accept_sound {g : Slot I → K} {ks cfg start want x y} (c : Checked g ks cfg start want x y)
    (v : K → P) (t : I → Bar P) (hv : ∀ s, v (g s) = val t s)
    (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (js : List I) (log : Prog.Log (Query I)) (h : accept c v t p r js log = true) :
    signature cfg start (parsePens r (klineNormalize p (js.map t)) tie) = want := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  exact prepare_sound g v t hv p r tie js log cfg start want x y
    (of_decide_eq_true h₁) c.compiled h₂
end QSC
