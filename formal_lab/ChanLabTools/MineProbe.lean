module

public import Lean

public meta section

namespace ChanLabTools.MineProbe

open Lean Elab Command Term Meta

private def isTimeout (message : MessageData) : Bool :=
  message.hasTag (· == `runtime.maxHeartbeats)

private def attempt (goal : Expr) (tactic : TSyntax `Lean.Parser.Tactic.tacticSeq) (budget : Nat) :
    TermElabM (Option Expr × Bool) := do
  let saved ← saveState
  let log ← Core.getMessageLog
  Core.setMessageLog {}
  try
    tryCatchRuntimeEx (do
      withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := budget * 1000 }) <|
          Core.withCurrHeartbeats do
        let mvar ← mkFreshExprSyntheticOpaqueMVar goal
        let goals ← Tactic.run mvar.mvarId! <| Tactic.withoutRecover <| Tactic.evalTactic tactic
        let proof ← instantiateMVars mvar
        let messages ← Core.getMessageLog
        if !goals.isEmpty || proof.hasSorry || proof.hasMVar || messages.hasErrors then
          return (none, messages.toList.any (fun msg => isTimeout msg.data))
        -- 不保留证明；只用内核验证本次分类的证明项。
        withoutModifyingEnv <| addDecl <| .thmDecl
          { name := `_smCandidateProbe, levelParams := [`u], type := goal, value := proof }
        return (some proof, false)
    ) fun ex => do
      if ex.isInterrupt then throw ex
      let messages ← Core.getMessageLog
      return (none, isTimeout ex.toMessageData || (messages.toList.any (fun msg => isTimeout msg.data)))
  finally
    saved.restore true
    Core.setMessageLog log

/-- 对同一命题使用四个独立的精化状态，首个成功即停止。 -/
def classify (name : Name) : CommandElabM Unit := do
  liftTermElabM do
    let goal ← whnf (mkConst name [.param `u])
    let attempts ← pure #[
      ("decide", ← `(tacticSeq| decide), 2000),
      ("simp", ← `(tacticSeq| simp), 3000),
      ("intro_simp_all", ← `(tacticSeq| intro P _ z i h; simp_all), 3000),
      ("exact?", ← `(tacticSeq| exact?), 10000)]
    let mut hit := ""
    let mut theorems : Array String := #[]
    let mut timeouts : Array String := #[]
    for (label, term, budget) in attempts do
      let (proof, timedOut) ← attempt goal term budget
      if timedOut then
        timeouts := timeouts.push label
      if let some p := proof then
        hit := label
        if label == "exact?" then
          let env ← getEnv
          theorems := p.getUsedConstants.filterMap fun n =>
            match env.find? n with
            | some (.thmInfo _) => if "Chan.Proofs.".isPrefixOf n.toString then some n.toString else none
            | _ => none
        break
    liftM (IO.println (Json.mkObj [
      ("id", toJson name.toString), ("probe", toJson hit),
      ("exact_theorems", toJson theorems), ("probe_timeouts", toJson timeouts)]).compress)

end ChanLabTools.MineProbe
