import Chan.Proofs.RealEndpoints
import Chan.Proofs.DirectionReadersStructure
open Chan.Defs.Alt Chan.Defs.Path
universe u v
example (d : Dir) : d.flip.flip = d := Chan.Proofs.DirectionReadersStructure.dir_flip_flip d
example {P : Type u} [LinearOrder P] (s : Seg P) :
    (dualSeg s).priceDir? = s.priceDir?.map Dir.flip := Chan.Proofs.RealEndpoints.priceDir?_dualSeg s
example {P Q : Type u} [LinearOrder P] [LinearOrder Q] (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).priceDir? = s.priceDir? := Chan.Proofs.RealEndpoints.priceDir?_mapEmb f s
example {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q] (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).priceDir? = s.priceDir? := by
  fail_if_success exact Chan.Proofs.RealEndpoints.priceDir?_mapEmb f s
  trace "独立宇宙签名不能直接引用同宇宙原理"
  sorry

