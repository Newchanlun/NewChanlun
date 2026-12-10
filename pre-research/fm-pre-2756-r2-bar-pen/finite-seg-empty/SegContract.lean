import NerodeContract
open Chan.Defs Chan.Defs.Base Chan.Defs.Path Chan.Defs.Order Chan.Defs.Alt
namespace Chan.Exec
/-- 线段的去下标视图：起笔方向与真实首尾价。 -/
def segView (n : Nat) (policy : InitIncludePolicy) (p : PenExecParams) (cfg : SegRuleConfig)
    (h : History (GridBar n)) : List (Dir × Fin n × Fin n) :=
  (segmentTrace cfg (parsePens p.rule (klineNormalize policy h) p.tie) 0).map fun s =>
    (s.a.dir, s.toSeg.entry, s.toSeg.exit)
/-- 第 2 项正题（未判）：线段层同形（「段表是否为空」）。 -/
def SegEmptyNerodeConj (policy : InitIncludePolicy) (p : PenExecParams) (cfg : SegRuleConfig) : Prop :=
  ∃ n, NerodeInfinite (fun h : History (GridBar n) => (segView n policy p cfg h).isEmpty)

end Chan.Exec
