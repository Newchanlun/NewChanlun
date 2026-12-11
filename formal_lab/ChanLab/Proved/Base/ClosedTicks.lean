module

public import Chan.Defs.Base.Instance

@[expose] public section

namespace ChanLab.Base

open Chan.Defs.Alt Chan.Defs.Base

/-- 将全部报价送入逐笔基底，只取已封段建塔。末端活动段要等后续反转才封口
（#2760 的 `RawCover.closedBase`）。 -/
def closedTickBase {P : Type*} [LinearOrder P] (ts : (tickBase (P := P)).Input) :
    AltSeq P :=
  let all := (tickBase.build ts).seq
  ⟨all.items.dropLast, all.alternating.prefix (List.dropLast_prefix _)⟩

end ChanLab.Base
