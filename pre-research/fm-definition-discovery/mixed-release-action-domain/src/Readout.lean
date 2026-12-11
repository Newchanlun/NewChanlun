import Mixed
namespace Mix.Readout
open Mix.Witness Mix.Orders Mix.Clock
-- 复算者可直接读取原生末状态，而非抄录目标仓。
#eval [452,635,662,663].map (fun i => (i+1,left i,basket false i,basket true i))
#eval [149,150].map (fun l : ℚ => (l,row (E free l),row (L free l),row (next free (E free l)),row (next free (L free l))))
#eval (receipt (own toll) .sell (E toll 149),receipt (own toll) .sell (L toll 149))
end Mix.Readout
