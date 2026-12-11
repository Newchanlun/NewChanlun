module
public import Accounts
namespace ConfirmedTick.Accounts
@[expose] public section

/-- 真实确认行的同域枢数可以是二；外缘也能严格分离。连接 b 的原价方向相反。 -/
theorem twoInScope :
    bill densePrices .down=some ⟨some 9,[0],
      [⟨0,4,(151,158),(150,160)⟩,⟨5,8,(128,130),(116,149)⟩],true,some (4,5,148,149),false⟩ ∧
    bill mirror .up=some ⟨some 9,[0],
      [⟨0,4,(142,149),(140,150)⟩,⟨5,8,(170,172),(151,184)⟩],true,some (4,5,152,151),false⟩ := by
  decide +kernel

/-- 不报整分也一样：同一实际树逐拍取公平条件价，只换切点仍无翻转；固定日段才翻转。 -/
theorem unrounded :
    let n := (NewClockTree.raw NewClockTree.width 17 18).take 16
    let l := (NewClockTree.raw NewClockTree.width 18 18).take 16
    Chan.Defs.Dynamics.TrendDiv FinClockFrame.rule ConfirmedTick.analysis 0 0 n .down SessionResult.spec .strict=false ∧
    Chan.Defs.Dynamics.TrendDiv FinClockFrame.rule ConfirmedTick.analysis 0 0 l .down SessionResult.spec .strict=false ∧
    (SessionResult.label n).1=false ∧ (SessionResult.label l).1=true := by
  exact ⟨neverTrend ..,neverTrend ..,congrArg Prod.fst SessionResult.rawResult.2.2.1,
    congrArg Prod.fst SessionResult.rawResult.2.2.2⟩

end
end ConfirmedTick.Accounts
