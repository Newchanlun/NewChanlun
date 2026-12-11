import RowAdapter
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Proofs.CanonicalTower ChanLab.Tower ChanLab.Signal
open R2.Directional R2.Feedback
namespace R2.RuleView
variable {P : Type _} [LinearOrder P]

theorem next_tail {p : CenterPolicy} {k i : Nat} {xs : List (Seg P)} {past pre tail : List Nat}
    (e : row p k xs=pre ++ i::tail) (l : past.length=pre.length) : next p k xs past i=tail.head? := by
  simp [next,nextOf,e,l,List.getElem?_append_right, List.head?_eq_getElem?]

theorem walkTail (p : CenterPolicy) (k : Nat) (xs : List (Seg P)) (tail : List Nat)
    (pre past : List Nat) (i : Nat) (e : row p k xs=pre ++ i::tail) (l : past.length=pre.length) :
    walkRow (rowAdapter p) k xs past i=tail ∧ confirmedWalk (rowAdapter p) k xs past i=tail := by
  induction tail generalizing pre past i with
  | nil =>
    have n := next_tail e l
    rw [walkRow,confirmedWalk,noWinner n];exact ⟨rfl,rfl⟩
  | cons j js ih =>
    have n := next_tail e l
    have w := onlyWinner n
    have c : (rowAdapter p).confirmed k xs past i j = true := decide_eq_true n
    have ⟨wk,ck⟩:=ih (pre++[i]) (i::past) j (by simpa using e) (by simp [l])
    rw [walkRow,confirmedWalk,w];simp only [c,ite_true,wk,ck,and_self]

theorem localRows (p : CenterPolicy) (k : Nat) (s : Stage P) :
    walkRow (rowAdapter p) k s.items [] 0 = localEnds p k s ∧
    confirmedRow (rowAdapter p) k s.items = localEnds p k s :=
  walkTail p k s.items _ [] [] 0 rfl rfl

/-- 直接执行冻结反馈阶段机，输出每次实际成功升层的绝对行。燃料与正式接口一致。 -/
def feedbackCuts (p : CenterPolicy) (k : Nat) (s : Stage P) : Nat → List (List Nat)
  | 0 => []
  | fuel+1 =>
    match feed p k s with
    | none => []
    | some t => project s (0::localEnds p k s) :: feedbackCuts p (k+1) t fuel

theorem allRows (p : CenterPolicy) (fuel k : Nat) (s : Stage P) :
    canonicalCutsGo (rowAdapter p) .firstSegment k s fuel = feedbackCuts p k s fuel ∧
    confirmedCutsGo (rowAdapter p) .firstSegment k s fuel = feedbackCuts p k s fuel := by
  induction fuel generalizing k s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [canonicalCutsGo,confirmedCutsGo,(localRows p k s).1,(localRows p k s).2,feedbackCuts,feed]
    cases e : localEnds p k s with
    | nil => simp [project,Stage.ascend]
    | cons j js =>
      simp only [project]
      cases asc : s.ascend .firstSegment ((0::j::js).map (fun i=>s.raw[i]?.getD 0)) with
      | none => exact ⟨rfl,rfl⟩
      | some t =>
        obtain ⟨lc,t⟩ := t
        simp only [Option.map_some,List.cons.injEq,true_and]
        exact ih (k+1) t

theorem publicTowers (p : CenterPolicy) (base : AltSeq P) :
    canonicalCuts (rowAdapter p) .firstSegment base = feedbackCuts p 0 (Stage.bottom base) base.items.length ∧
    confirmedCuts (rowAdapter p) .firstSegment base = feedbackCuts p 0 (Stage.bottom base) base.items.length :=
  allRows _ _ _ _

theorem actualAscend (p : CenterPolicy) (k : Nat) (s : Stage P) :
    (s.ascend .firstSegment (project s (0::confirmedRow (rowAdapter p) k s.items))).map Prod.snd =
      feed p k s := by rw [(localRows p k s).2];rfl

#print axioms publicTowers
#print axioms actualAscend
end R2.RuleView
