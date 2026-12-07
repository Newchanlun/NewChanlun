module

public import Chan.Defs.Level.CarryNine

@[expose] public section

namespace Chan.Defs.Level

universe u

/-- 同级别分解的并列实例：目标层带前导搜索。与现行 `sameLevelRule` 并列，不替换现行，也不是默认规则。

目标层 `atDepth` 上，从块首 `i` 向右找最早的三段成核位置 `s = firstSeedFrom xs i`；找到则以 `s + 3` 为该块的块尾（`rank = some 0`，`confirmed = true`），首核之前的段 `[i, s)` 并入这一块；从 `i` 起找不到核则不出块。目标层以下委托 `subRule`，目标层以上不再分解。

`sameLevelRule` 在目标层只验 `[i, i + 3)` 是否成核。首三段不成核时前导段归谁，所核原文没有规定（#2487），两条规则并列保留。`033:24` 把 a 看成围绕 A 的波动，是与本实例相容的一种说法，不是对它的规定。

[038:18] 所谓同级别分解，就是把所有走势按一固定级别的走势类型进行分解。根据“缠中说禅走势分解定理”，同级别分解具有唯一性，不存在任何含糊乱分解的可能。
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
