import ActualRows
import ChanLab.Proved.Signal.OrderInvariance
import Chan.Proofs.RealEndpoints
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order ChanLab.Tower ChanLab.Signal
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower Chan.Proofs.SymmetryBasics R2.Interval
namespace R2.RuleView
universe u
variable {A : Type _} {B : Type _} {C : Type _} {D : Type _}

private theorem filterMap_natural (f : A→B) (g : C→D) (p : A→Option C) (q : B→Option D)
    (co : ∀ a, q (f a)=(p a).map g) (l : List A) :
    (l.map f).filterMap q=(l.filterMap p).map g := by
  induction l with
  | nil=>rfl
  | cons a t ih=>simp only [List.map_cons,List.filterMap_cons,co];cases p a <;> simp [ih]
private theorem find_natural (f : A→B) (p : A→Bool) (q : B→Bool)
    (co : ∀ a, q (f a)=p a) (l : List A) :
    (l.map f).find? q=(l.find? p).map f := by
  induction l with
  | nil=>rfl
  | cons a t ih=>simp only [List.map_cons,List.find?_cons,co];split <;> simp [ih]

def entryMap (f : A→B) (x : DP.Entry A) : DP.Entry B := (f x.1,x.2.map f)
private theorem dp_equiv (f : A→B) (e : A→A→Bool) (e' : B→B→Bool)
    (src dest : A→Bool) (src' dest' : B→Bool)
    (he : ∀ a b,e' (f a) (f b)=e a b) (hs : ∀ a,src' (f a)=src a)
    (ht : ∀ a,dest' (f a)=dest a)
    (vs : List A) (n : Nat) (multi : Bool) :
    DP.answer multi (vs.map f) e' src' dest' n = (DP.answer multi vs e src dest n).map (entryMap f) := by
  have ex (tab : List (DP.Entry A)) (a : A) :
      DP.extend e' (tab.map (entryMap f)) (f a)=(DP.extend e tab a).map (entryMap f) := by
    unfold DP.extend
    rw [find_natural (entryMap f) (fun w=>e a w.1) _ (fun w=>he a w.1)]
    cases tab.find? (fun w=>e a w.1) <;> rfl
  have on (tab : List (DP.Entry A)) (a : A) :
      DP.one e' dest' (tab.map (entryMap f)) (f a)=(DP.one e dest tab a).map (entryMap f) := by
    unfold DP.one;rw [ht];split
    · rfl
    · exact ex _ _
  have table (j : Nat) : DP.table (vs.map f) e' dest' j=(DP.table vs e dest j).map (entryMap f) := by
    induction j with
    | zero=>rfl
    | succ j ih=>simp only [DP.table,ih];exact filterMap_natural _ _ _ _ (on _) _
  have init : DP.initEntry multi (vs.map f) e' dest' n=(DP.initEntry multi vs e dest n).map (entryMap f) := by
    cases multi with
    | true=>simp only [DP.initEntry,ite_true,table];exact filterMap_natural _ _ _ _ (ex _) _
    | false=>
      simp only [DP.initEntry,Bool.false_eq_true,ite_false]
      apply filterMap_natural;intro a;rw [ht];split <;> rfl
  unfold DP.answer;rw [init];apply find_natural;intro a;exact hs _

variable {P Q : Type u} [LinearOrder P] [LinearOrder Q]
/-- 统一局部几何换标，只规定查询实际观察的窗口、种子、形态以及实际净方向。 -/
structure Recode (P Q : Type u) [LinearOrder P] [LinearOrder Q] where
  s : Seg P → Seg Q
  c : Center P → Center Q
  k : TrendKind → TrendKind
  start : ∀ z,(c z).start=z.start
  stop : ∀ z,(c z).stop=z.stop
  window : ∀ xs i j, Center.window? (xs.map s) i j=(Center.window? xs i j).map c
  seed : ∀ xs i, CanSeedCenter (xs.map s) i=CanSeedCenter xs i
  kind : ∀ K x y, rel (k K) (c x) (c y) ↔ rel K x y
  multi : ∀ K,many (k K)=many K
  con : k .consolidation=.consolidation
  net : ∀ xs i j, R2.Directional.target (xs.map s) i j=(R2.Directional.target xs i j).map k
  greedy : ∀ p xs i j, greedyCenters p (xs.map s) i j=(greedyCenters p xs i j).map c
  cuts : ∀ K xs, confirmedRow (carryNineRule CarryNineParams.default) K (xs.map s)=
    confirmedRow (carryNineRule CarryNineParams.default) K xs

theorem probe_covariant (r : Recode P Q) (xs : List (Seg P)) (a b : Nat) (K : TrendKind) :
    (search (xs.map r.s) a b (r.k K)).isSome = (search xs a b K).isSome := by
  have vtx : vertices (xs.map r.s) a b = (vertices xs a b).map r.c := by
    unfold vertices
    rw [List.map_flatMap]
    apply congrArg (fun g => (coord a b).flatMap g);funext i
    simpa using filterMap_natural id r.c (Center.window? xs i) (Center.window? (xs.map r.s) i)
      (r.window xs i) (coord (i+3) b)
  have quietE (i j : Nat) : quiet (xs.map r.s) i j=quiet xs i j := by simp [quiet,r.seed]
  have edgeE (z w : Center P) : edge (xs.map r.s) (r.k K) (r.c z) (r.c w)=edge xs K z w := by
    simp [edge,r.stop,r.start,quietE,r.kind]
  have ans : answer (xs.map r.s) a b (r.k K) = (answer xs a b K).map (entryMap r.c) := by
    unfold answer;rw [vtx,r.multi];apply dp_equiv
    · exact edgeE
    · intro z; rw [r.start,quietE]
    · intro z; rw [r.stop,quietE]
  have has {A : Type _} [LinearOrder A] (ys : List (Seg A)) (K : TrendKind) :
      (search ys a b K).isSome = (decide (a<b ∧ b≤ys.length) && (answer ys a b K).isSome) := by
    unfold search;split
    · rename_i h;simp only [h];split <;> simp_all
    · rename_i h;simp [h]
  rw [has,has,ans];simp
end R2.RuleView
