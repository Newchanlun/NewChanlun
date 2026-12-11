# FM-60b：读一个窗口的正式第三类事件

```lean
import CenterPort
open Chan.Defs Chan.Exec
-- xs : List (Seg P)；窗口 [i,j)，k 为离开段的零基下标
#check windowThird?      -- xs → i → j → d → k → Option Bool
#check windowThird_spec
```

`windowThird? xs i j d k` 返 `none` 表示该窗口不成枢；`some false` 表示成枢但该位置不是该侧正式事件。若已持有和同一段列匹配的窗口累加器，可直接调用 `acc.thirdAt d xs k`；追加段后仍可沿用（`ofWindow_thirdAt_append`）。段列发生回写时，先重建受影响窗口；用旧对象做对照时，`execThirdAt z d xs k` 会核覆盖是否匹配。

`CenterCases.lean: e04Exec` 已消费冻结 E04 的中性读数 `E04.thirdSell4077_N.3`：六段的 `b057p6.items` 上，`windowThird? b057p6.items 1 5 .down 4 = some true`。第 4 段离开，第 5 段回试，到六段齐才由假变真。两个种子同属这一个正式事件；本件没有跑 rC/rS 回归，不更新两条规则的预期或样本分母。
