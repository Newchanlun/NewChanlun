# 从 1,710 根原 K 读出 NT-17 技术段反例

终局塔里，已确认的下跌块和上涨块在技术段界 **71** 相接。任取力度函数，在同一界都找不到现行一、二、三类点；同一塔深度 1、起点 0 的认证账，却在 **52 有正式三卖、123 有正式三买**。这是对固定解析政策和这三个入口的反例。

只导入一个模块即可取用。等式 `rawToCert` 已从原 K 证明，无须给出段、塔、切点或前提证明：

```lean
import ChanLab.Refuted.Signal.NT17Technical

open Chan.Defs.Signal ChanLab.Signal.NT17Technical

example : closed quotes = base := rawToCert

example (J : StrengthJudge ℚ) :
    turnAt (closed quotes) 71 ∧ ¬ hasSignal (closed quotes) J 71 ∧
    thirdControls (closed quotes) := parsedWithControls J
```

`thirdControls` 直接调用 `isThirdSell`、`isThirdBuy`，层内切点分别是 6 和 14。`parsed J` 保留原研究件的四个结论：反转、71 无信号、52 有信号、123 有信号。`certificate q` 可比较替代报价带：只有整份已终止底座相等才返回证明对象。

## 哪个 71？哪一拍确认？

旧 NT-17 的 143 个报价这里只作控制价。把它们直接当点 K，虽有 141 个分型，但只成 11 笔、一条开放段，已终止底座为空（`original143`）。[报价构造](Tape.lean)在每对控制价间统一插入三个四拍的腿，起首保留同价包含，末尾保留反向翼。正式解析用向上初始包含、旧笔取早、从第 0 笔起的 `.main` 特征序列。

`parseReadout` 核验 1,709 根合并 K、427 个分型、426 笔。完整游走为 141 个 `some .noGap` 后接一个开放尾（原 K 1696→1708，价 31→32）；只有连续已终止段进入默认九段、`.firstSegment`、`.maxExt` 的塔。[独立消费者](../../../../ChanLabTools/NT17TechnicalCases.lean)从原价逐段重取 13 拍窗口，比对 141 段的起讫、方向、进出价与高低。段界 71 左侧是原 K [844,856] 的 6→2，右侧是 [856,868] 的 2→16。全带唯一最低价在原 K **856** 拍（`rawLow`）。同一段界在终局三层的坐标分别是 (0,71)、(1,8)、(2,1)；各层成功起点分别为 142、17、3 个。

确认时刻来自**全 1,710 个报价前缀的实跑**：截至第 868 拍，深度 1 没有确认行；869…1708 为 `[0,71]`；1709 首次为 `[0,71,141]`。把末拍 511/16 改平为 32，右块仍未确认；下一拍补回 511/16 才确认。另在开头多报一个 39，终局确认行相同，但整条原 K 来源平移，故全字段证书拒收。`parsed` 和 `parsedWithControls` 证明的是原带的**终局**，不量化这些前缀或替代行情。

## 复算

在[正式包环境](../../../../README.md#依赖与首次构建)下，从仓根运行：

```sh
(cd formal_lab && lake build --wfail ChanLabTools.NT17TechnicalCases)
(cd formal_lab && lake env lean --run tools/nt17/Clock.lean controls)
(cd formal_lab && lake env lean --run tools/nt17/Clock.lean)
python3 -I formal_lab/tools/lab.py status --kind refuted --topic Signal \
  --decl ChanLab.Signal.NT17Technical.turnAt
```

`Clock.lean` 每拍都重新解析笔，只有整列笔相等才复用上拍的段和确认行。查到的否证命题是 `ChanLab.Signal.NT17Technical.ConfirmedTurnAlwaysSignals`。

证书源已经提交，普通构建不运行 Python。若要复建计算分片，下列命令把候选值写入空目录，逐文件与入库版比较：

```sh
out=$(mktemp -d)
python3 -I formal_lab/tools/nt17/generate.py --out "$out"
for f in Data Edges Pieces Trace; do
  cmp "$out/$f.lean" "formal_lab/ChanLab/Proved/Signal/NT17Technical/Proof/$f.lean" || exit 1
done
```

[内核桥](Raw.lean)在**完整合并 K 表**上验证全部相邻旧笔边，以主线唯一性定理 `tu12_r10_unique_decomp_any_rule` 接回真正的 `penPivots`。每次主特征序列的首次命中都在原笔列上投回，最后按 `parseSegments.go` 的方向和终止前缀投影建立等式。[终局证明](../NT17Technical.lean)在技术段底座上重新构造规范塔，只复用旧 NT-17 的规则、段界行与结构排除引理，不借逐笔底座的来源窗。四份生成文件仅由证明侧导入。

预研绑定：[可执行版 365ae8a9](https://github.com/Newchanlun/NewChanlun/tree/365ae8a9e164d6b0b2d87b265d7a6f07707684f4/pre-research/fm-pre-2763-r2-nt/nt17-technical-parse) · [内核桥 cf173d7a](https://github.com/Newchanlun/NewChanlun/tree/cf173d7afc73c99962de9d2c7c141765dbaca981/pre-research/fm-pre-2763-r2-nt/nt17-technical-kernel) · [可执行版独审](https://github.com/Newchanlun/NewChanlun/issues/2763#issuecomment-7611751342) · [内核桥独审](https://github.com/Newchanlun/NewChanlun/issues/2763#issuecomment-7612197920)。
