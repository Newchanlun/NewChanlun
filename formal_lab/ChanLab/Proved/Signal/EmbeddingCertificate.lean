module

public import ChanLab.Proved.Signal.Certifier
public import Chan.Proofs.InterfaceLaws

/-! # 严格保序嵌入下的分解证书

Signal 的 P/Q 接口和比价模块的 A/B 接口共用这一个记录。
-/

namespace ChanLab.Signal.Embedding

open Chan.Defs.Alt Chan.Defs.Path Chan.Defs.Signal Chan.Proofs.InterfaceLaws
universe u

@[expose] public section

/-- 两个分解满足严格保序嵌入 `f` 下的结构同构关系：层深、切点、观察起点、收笔方向逐位相同，
段表经 `Seg.mapEmb f` 映射，中枢表与完成块中枢经 `centerMapEmb f` 映射。 -/
structure IsEmbDecomp {P Q : Type u} [LinearOrder P] [LinearOrder Q]
    (f : OrderEmb P Q) (d : Decomposition P) (d' : Decomposition Q) : Prop where
  depthEq : d'.depth = d.depth
  stepsEq : d'.steps = d.steps.map (Seg.mapEmb f)
  marksEq : d'.marks = d.marks
  originEq : d'.origin = d.origin
  centersEq : d'.ledger.centers = d.ledger.centers.map (centerMapEmb f)
  completedEq : d'.ledger.completed.map (fun b => (b.first, b.stop, b.centers)) =
    d.ledger.completed.map (fun b => (b.first, b.stop, b.centers.map (centerMapEmb f)))
  closingEq : ∀ i, d'.closingDir? i = d.closingDir? i

end

end ChanLab.Signal.Embedding
