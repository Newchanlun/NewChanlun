import ShapeH
open Chan.Defs Chan.Defs.Base Chan.Defs.Order R2.Future R2.TernObs R2.Head.Checked

/-- 消费者直接读取原棒两端对应的完整段表。 -/
example (u v:List (Bar (Fin 3))) :
    (∀z:List (Bar (Fin 3)),
      (segmentTrace .main (parsePens oldPenRule (klineNormalize ⟨.up⟩ (Slack.seed++(u++z))) .preferLater) 0).isEmpty =
      (segmentTrace .main (parsePens oldPenRule (klineNormalize ⟨.up⟩ (Slack.seed++(v++z))) .preferLater) 0).isEmpty) ↔
    u.foldl Phase.step Phase.start=v.foldl Phase.step Phase.start :=
  HBridge.quotient u v

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in [``HBridge.anchor, ``HBridge.waveLast, ``HBridge.waveMiddle, ``HBridge.afterFour,
      ``HBridge.endsOfFuel, ``HBridge.shapeLaw, ``HBridge.quotient, ``HBridge.readout,
      ``HBridge.broke, ``HBridge.minimal] do
    let axs ← Lean.collectAxioms name
    unless axs.all allowed.contains do
      throwError "{name}: 未许可的公理：{axs.filter (!allowed.contains ·)}"
    logInfo m!"{name}: {axs}"
