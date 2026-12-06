module

public import Chan.Defs.Level.CarryNine

@[expose] public section

namespace Chan.Defs.Level

open Chan.Defs.Center

universe u

/-- 带前导搜索的同级别分解块规则实例（B1 型入口），与现行 `sameLevelRule` 并列，不替换现行也不设为默认。

目标层 `atDepth` 从块首 `i` 向右搜索最早三段成核位置 `s = firstSeedFrom xs i`，
将前导段一并吸收并在核末 `s + 3` 收块且立即确认（`rank = some 0`、`confirmed = true`）；
若从 `i` 起找不到成核三段窗口，则不出块。
目标层以下委托调用方指定的子规则 `subRule`，目标层以上不再分解。

与现行 `sameLevelRule`（A 型入口，仅检验 `[i, i + 3)` 成核）的区分对应票 #2487 所裁 A、B 并列幸存；
B 族内选取本实例入库属于结构选择（与 `sameLevelRule` 同为目标深度参数化规则、单合法尾立即确认、
与多候选版在任意交替序列上目标深度 0 规范切点相同，且支持上层一般前导长度）。

[038:18] 显然，一个好的分解，其分解规则下，必须保证分解的唯一性，否则这种分解就绝对不可能是好的分解。
[038:26] 因此，完全合理、不违反任何理论原则的，可以制定出这样的同级别分解规则：在某级别中，不定义中枢延伸，允许该级别上的盘整+盘整连接；与此同时，规定该级别以下的所有级别，都允许中枢延伸，不允许盘整+盘整连接；至于该级别以上级别，根本不考虑，因为所有走势都按该级别给分解了。
[033:24] 例如，对a+A+b+B+c，a完全可以有另一种释义，就是把a看成是围绕A这个中枢的一个波动，虽然A其实是后出现的，但不影响这种看法的意义。
-/
def sameLevelSearchLeadRule (atDepth : Nat := 0) (subRule : BlockRule.{u}) : BlockRule.{u} where
  rank k xs past i j :=
    if k < atDepth then subRule.rank k xs past i j
    else if k == atDepth then
      match firstSeedFrom xs i with
      | some s => if j == s + 3 then some 0 else none
      | none => none
    else none
  confirmed k xs past i j :=
    if k < atDepth then subRule.confirmed k xs past i j
    else if k == atDepth then
      match firstSeedFrom xs i with
      | some s => j == s + 3
      | none => false
    else false

end Chan.Defs.Level
