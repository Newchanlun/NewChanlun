module

public import Lean
public meta import Lean.Meta.Tactic.LibrarySearch
public meta import Std.Internal.UV.Timer

public meta section

namespace ChanLabTools.MineProbe

open Lean Elab Command Term Meta

private def isTimeout (message : MessageData) : Bool :=
  message.hasTag (· == `runtime.maxHeartbeats)

private def attempt (lparams : List Name) (goal : Expr) (tactic : TSyntax `Lean.Parser.Tactic.tacticSeq)
    (budget : Nat) : TermElabM (Option Expr × Bool) := do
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
          { name := `_smCandidateProbe, levelParams := lparams, type := goal, value := proof }
        return (some proof, false)
    ) fun ex => do
      if ex.isInterrupt then throw ex
      let messages ← Core.getMessageLog
      return (none, isTimeout ex.toMessageData || (messages.toList.any (fun msg => isTimeout msg.data)))
  finally
    saved.restore true
    Core.setMessageLog log

private def targetOf (name : Name) : TermElabM (List Name × Expr) := do
  let some info := (← getEnv).find? name
    | throwError "未找到候选陈述 {name}"
  let lparams := info.levelParams
  let goal ← whnf (mkConst name (lparams.map .param))
  return (lparams, goal)

/-- 对同一命题使用四个独立的精化状态，首个成功即停止。 -/
def classify (name : Name) : CommandElabM Unit := do
  liftTermElabM do
    let (lparams, goal) ← targetOf name
    let attempts ← pure #[
      ("decide", ← `(tacticSeq| decide), 2000),
      ("simp", ← `(tacticSeq| simp), 3000),
      ("intro_simp_all", ← `(tacticSeq| intro P _ z i h; simp_all), 3000),
      ("exact?", ← `(tacticSeq| exact?), 10000)]
    let mut hit := ""
    let mut theorems : Array String := #[]
    let mut timeouts : Array String := #[]
    for (label, term, budget) in attempts do
      let (proof, timedOut) ← attempt lparams goal term budget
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


private def timedAttempt (lparams : List Name) (goal : Expr)
    (tactic : TSyntax `Lean.Parser.Tactic.tacticSeq) (ms : Nat) :
    TermElabM (Option Expr × Bool × Nat) := do
  let outer ← readThe Core.Context
  let token ← IO.CancelToken.new
  let timer ← Std.Internal.UV.Timer.mk ms.toUInt64 false
  let start ← IO.monoMsNow
  let alarm ← timer.next
  BaseIO.chainTask alarm.result? (sync := true) fun tick =>
    if tick.isSome then token.set else pure ()
  let _ : MonadExceptOf Exception TermElabM := MonadAlwaysExcept.except
  let answer ← try
    withTheReader Core.Context (fun ctx => { ctx with cancelTk? := some token }) <|
      withOptions (fun opts => opts.set `maxHeartbeats (0 : Nat) |>.set `synthInstance.maxHeartbeats (0 : Nat)) <|
        attempt lparams goal tactic 0
  catch ex =>
    let external ← outer.cancelTk?.elim (pure false) (·.isSet)
    if !ex.isInterrupt || external || !(← token.isSet) then
      throw ex
    pure (none, true)
  finally
    timer.stop
  let elapsed := (← IO.monoMsNow) - start
  if elapsed ≥ ms then return (none, true, elapsed)
  return (answer.1, answer.2, elapsed)

/-- 共享的库索引只建一次，不计入第一条命题的战术时间。 -/
def warmup : CommandElabM Unit :=
  liftTermElabM do
    discard <| LibrarySearch.getStarLemmas

/-- 每条陈述复用同一导入环境，每次尝试独立计时、独立恢复精化状态。 -/
def classifyTimed (name : Name) (decideMs simpMs introMs exactMs : Nat) : CommandElabM Unit := do
  liftTermElabM do
    let (lparams, goal) ← targetOf name
    let attempts ← pure #[
      ("decide", ← `(tacticSeq| decide), decideMs),
      ("simp", ← `(tacticSeq| simp), simpMs),
      ("intro_simp_all", ← `(tacticSeq| intro P _ z i h; simp_all), introMs),
      ("exact?", ← `(tacticSeq| intro P _ z i h; try dsimp only [Nat.add_zero]; exact?), exactMs)]
    let mut hit := ""
    let mut theorems : Array String := #[]
    let mut timeouts : Array String := #[]
    let mut elapsed : Array (String × Json) := #[]
    for (label, tactic, ms) in attempts do
      let (proof, timedOut, duration) ← timedAttempt lparams goal tactic ms
      elapsed := elapsed.push (label, toJson duration)
      if timedOut then
        timeouts := timeouts.push label
      if let some p := proof then
        hit := label
        if label == "exact?" then
          let env ← getEnv
          theorems := (p.getUsedConstants.filterMap fun n =>
            match env.find? n with
            | some (.thmInfo _) => if "Chan.Proofs.".isPrefixOf n.toString then some n.toString else none
            | _ => none).qsort (· < ·)
        break
    liftM (IO.println (Json.mkObj [
      ("id", toJson name.toString), ("probe", toJson hit), ("probe_ms", Json.mkObj elapsed.toList),
      ("exact_theorems", toJson theorems), ("probe_timeouts", toJson timeouts)]).compress)

end ChanLabTools.MineProbe
