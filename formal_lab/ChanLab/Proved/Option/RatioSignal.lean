module

public import ChanLab.Proved.Signal.OrderInvariance
public import ChanLab.Proved.Option.RatioStructIso

/-! # 两份原生证书的显式转换（#2770）

只在要同时使用两套全名时导入。单侧旧客户端继续使用原有导入即可。
-/

namespace ChanLab.Option.Ratio

open Chan.Defs.Path Chan.Defs.Signal

universe u

public section

/-- 两侧构造器逐项保留七个字段，不另设证书或自动强制转换。 -/
theorem certificate_iff_signal {A B : Type u} [LinearOrder A] [LinearOrder B]
    {f : OrderEmb A B} {d : Decomposition A} {e : Decomposition B} :
    IsEmbDecomp f d e ↔ ChanLab.Signal.IsEmbDecomp f d e := by
  constructor <;> rintro ⟨hd, hs, hm, ho, hc, hb, he⟩ <;> exact ⟨hd, hs, hm, ho, hc, hb, he⟩

end

end ChanLab.Option.Ratio
