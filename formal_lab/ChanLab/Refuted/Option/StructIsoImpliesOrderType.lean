module

public import ChanLab.Proved.Option.RatioWitnesses
public import ChanLab.Refuted.Signal.StructIsoImpliesOrderType

/-! # 旧比价研究的反例入口 -/

-- Lean 按需生成方程和消去原理。这里先解析签名，下面的 export 才能把旧名直接指向同一条声明。
namespace ChanLab.Signal
variable (_ : type_of% @StructIsoImpliesOrderType.eq_1) (_ : type_of% @StructIsoImpliesOrderType.eq_def)
variable (_ : type_of% @StructIsoImpliesOrderType.eq_unfold) (_ : type_of% @StructIsoImpliesOrderType.fun_cases)
end ChanLab.Signal

namespace ChanLab.Option.Ratio

public section

export ChanLab.Signal (StructIsoImpliesOrderType StructIsoImpliesOrderType_refuted)

export ChanLab.Signal (StructIsoImpliesOrderType.eq_1 StructIsoImpliesOrderType.eq_def
  StructIsoImpliesOrderType.eq_unfold StructIsoImpliesOrderType.fun_cases)

end

end ChanLab.Option.Ratio
