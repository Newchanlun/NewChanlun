# 在给定编制里找股票，而不是先猜名字

对同一批报价换两次分组，程序会从 A 改选 B：

```zsh
./replay.zsh
./run.zsh --run Main.lean select cases/rotation-A.json
./run.zsh --run Main.lean select cases/rotation-B.json
```

查看[中文判决](结果.md)或直接复读[一次失败树](evidence/two-cuts-guarantee.json)。三种命令分别回答三个问题：

| 问题 | 命令 | 返回 |
|---|---|---|
| **给定编制，谁逐边通过？** | `select 行情.json` | 严格／不弱胜者全集、各自一个具名选择及其逐组倍率。无严格胜者时为 null；非空合法树必有不弱胜者。 |
| **无论怎样编制，是否总能选到一个严格胜者？** | `guarantee 行情.json` | 真，或两组不交的等倍率成分、剩余组、实际失败二叉树及树上的选择结果。 |
| **手上已有两组，足以把所有路径都挡住吗？** | `certify 行情.json` | 检查两组后直接造失败树，不搜索其他组；不够作证时报错。 |

输入格式见 [三股示例](cases/rotation-B.json)。`quotes` 每行依次为唯一叶名、固定有效数量、期初价、期末价，数值用整数或 `"5/3"` 形式的精确分数。`select` 另读 `tree`：字符串是叶，数组是至少两个子组，必须不重不漏地覆盖原叶。子组输出按输入行的次序规范排列，无关乎比价结果。有多只胜者时，具名选择取输入中最靠前者。`guarantee` 只读报价，没有预先点名参数；`certify` 还读 `A`、`B` 两个叶名数组，例如：

```zsh
./run.zsh --run Main.lean guarantee cases/two-cuts.json
./run.zsh --run Main.lean certify cases/weighted.json
```

全称判决的实现枚举 A⊆S、B⊆S∖A，最多 3ⁿ 个有序候选分配（含随后被排除的空组）。它不生成所有编制树，是小规模精确判定接口；指定树用 `select`、已有证书用 `certify`，均不做这项指数搜索。

## 内核怎样接到可运行结果

- [冻结输入](frozen/) 是项目提交 `3c48df58fa1f51e1616fb8574911d60dd3d1a331` 下 `pre-research/fm-definition-discovery/sector-regroup-route/` 的五个原模块。行情、树、单叶路径、正权汇总和合法二叉的含义直接导入，不另造判据。
- [Stop.lean](Stop.lean)：`nodeLive` 把“存在一只通过股”接到原 `Regroup.path`；`sumEx / flatStop` 验证真分割的期初金额平均；`necessity / weakWinner` 给出障碍的必要性和不弱必达。
- [Fork.lean](Fork.lean)、[Kill.lean](Kill.lean)、[Boundary.lean](Boundary.lean)：`fork / liveFork` 是真正的原类型父节点；`plant / deadPlant / binPlant` 指定至多两次分叉，允许任意合法补齐；`uniformIff / badBinaryIff / oneRoot` 给出两个树族和等号特例。
- [Choose.lean](Choose.lean)、[Select.lean](Select.lean)：`wins / winSpec` 对给定树返回**恰好**满足原路径的叶，而非只走一个孩子；`chooseOne / chosen / emptyChoice / weakReturns` 为实际返回的名字提供证明。`findPair / searched / noneIff` 实现有限成分搜索，查无证书等价于全称肯定。
- [RunTree.lean](RunTree.lean)：`assemble` 把输入树核成原 `Regroup.Tree`；`comb / combBin` 是可执行二叉补齐；`returned` 证明按搜索结果造出的树确为二叉且无严格胜者。[Read.lean](Read.lean) 将精确报价和具名树送入上述接口，同一失败树再交 `wins / chooseOne` 实读。
- [Witness.lean](Witness.lean)：`chooseButCannotName` 机械区分 ∀树∃股 与 ∃股∀树；`twoKill / oneCannot` 证明同一四股输入上两处指定分叉既够且有时必要。
- [公理回执](evidence/axioms.log)：所列结论只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。[外部读数核对](evidence/readings.tsv) 用精确分数另算被返回的那些树上每条路径，不参与证明，也不枚举树族。

## 复算环境

取 Lean 4.36.0 和与项目匹配的 Mathlib 缓存（mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）。在空目录解开包：

```zsh
# 本机可直接使用 run.zsh 的只读缓存；其他机显式指定
# export LEAN_BIN=/path/to/lean-4.36.0/bin/lean
# export PACKAGES=/path/to/compatible/.lake/packages
./replay.zsh
```

脚本在本目录编译冻结输入和本项新增定理，再运行案例和核对；除 Lean 包缓存外，只需 zsh 和 Python 3，不用原研究工作区、Mathlib 副本或联网。
