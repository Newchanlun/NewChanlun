module

public import ChanLab.Proved.Base.SegmentCertificate.LocalEdit
public import ChanLab.Proved.Base.SegmentCertificate.Rank

/-! 原笔票之上的技术段入口：局部词认证一次工作笔编辑，价档票还原目标的整张技术段表。 -/

@[expose] public section

namespace ChanLab.Base.SegmentCertificate
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order ChanLab.Base.QueryCertificate
variable {P : Type} [LinearOrder P]

/-- 只在有限价档模型上运行段器，再用验出的嵌入还原为目标价域的整张段表。 -/
def consumeTrace (p : InitIncludePolicy) (r : PenRule) (xs : List (Bar P)) (pen : Receipt xs.length)
    (z : RankTicket (Fin xs.length)) (cfg : SegRuleConfig) (start : Nat) : Option (List (Segment P)) := do
  let e ← rankEmbedding? p r xs pen z
  return (segmentTrace cfg (assemble z.model) start).map (mapSegment e)

/-- 每个输出都是目标原生段本身，包含有向原拍跨度、笔范围、价格与终结方式。 -/
theorem consumeTrace_exact (p : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy)
    (xs : List (Bar P)) (pen : Receipt xs.length) (z : RankTicket (Fin xs.length))
    (cfg : SegRuleConfig) (start : Nat) {ss}
    (ok : consumeTrace p r xs pen z cfg start = some ss) :
    segmentTrace cfg (parsePens r (klineNormalize p xs) tie) start = ss := by
  obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp ok
  rw [rankEmbedding_sound p r tie xs pen z he,segmentTrace_mapEmb]
  exact Option.some.inj h

end ChanLab.Base.SegmentCertificate
