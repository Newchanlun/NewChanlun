# 用一张报价回执，在另一条带上重建分型与笔

想知道两条带是否有相同的笔方向和起止拍，不必先对齐全部报价的排名。先把两条带按同一时钟逐拍对齐，固定已见窗口、初始包含方向和笔规。以下两条 19 拍带，第 3 拍与第 14 拍的价序相反，一张票却能在两边验出同样的三笔。在已构建的 `formal_lab/` 下运行：

```sh
qcert() { lake env lean --run tools/qcert/ReadReceipt.lean "$@"; }
ticket=$(mktemp)
qcert issue up old tools/qcert/reference.tsv > "$ticket"
qcert check up old tools/qcert/inverted.tsv "$ticket"
```

得到 ↑[1,6]、↓[6,12]、↑[12,17]（零基、两端均含）。第 6、7 拍高点并列，极值留在第 6 拍；把目标换成 `tools/qcert/tie-broken.tsv`，第 7 拍严格更高，前两笔的共端移到 7，原票拒收。

## 选入口：原 K 和分型全域，笔要看候选链

导入 `ChanLab.Proved.Base.QueryCertificate`，打开命名空间 `ChanLab.Base.QueryCertificate`。输入 `xs : List (Bar P)` 可以取任意线性序价域；`Receipt xs.length` 只准引用本窗内的原始拍。窗口延长后重新出票。

| 想恢复的目标对象 | 出票 / 验任意来票 | 验收条件和返回值 |
|---|---|---|
| 包含处理后的原 K | `issueNormalize` / `consumeNormalize` | 任意窗可出票；验过得到目标自己的完整合并根表，包括每根源窗及高、低极值拍。 |
| 全部局部分型 | `issueFractals` / `consumeFractals` | 任意窗可出票；验过得到目标自己的完整分型表，保留顶底、左根位置、三根源窗与极值拍。 |
| 原生笔 | `issuePens` / `consumePens` | 当且仅当原生保留全部局部分型时可出票。来票须逐项等于目标规范日志，成功返回目标价域的整张原生笔表。 |
| 用笔解析技术段 | `consumeSegments p r cfg start xs ticket` | 验票后将目标自己的笔交给指定段规及起点；与在**这条目标带**上运行原生段入口相同。 |

[公开定理](../QueryCertificate.lean) `consumer_iff` 同时量化**任意来票和指定笔表**：验出该表 ⇔ 来票等于本窗的 `penLog`、原生不跳过局部分型、该表等于目标的 `parsePens`。验票器不以这个原生结果作输入。跨带的 [transfer_receipt](Pens.lean) 只传递逐笔的方向和源闭跨度，不复制价格。十拍带即使有原生 ↑[1,8]，也可能因跳过候选而没有笔票；空窗则有票且验出空笔表。域外仍可用分型入口：

```sh
qcert issue-fractals up tools/qcert/reference.tsv > "$ticket"
qcert check-fractals up tools/qcert/inverted.tsv "$ticket"
```

四个极值拍依次为 1、6、12、17。第二个是覆盖 [5,8] 的顶分型；三根源窗的终点 8 不是笔端点 6。

报价文件每行一拍，以制表符分隔低、高两个整数。零字节文件表示零拍；空行、缺价或多列均按原行号报错，不跳拍。可用 LF 或 CRLF，末行可不加换行。`QCert-1` 头绑定窗长、方向及阶段／笔规；没有时间戳，等长不代替调用方的逐拍对齐。笔命令只接受 `old`、`new`、`six`、`old-disjoint`；`fractals` 是专属分型头标。笔命令出票域外退出 3，有效格式的票在目标上不符退出 2。三拍点价 1、4、2 的真实分型票与两种笔命令的错用可直接运行 `bash tools/qcert/stage-check.sh` 核对。

## 同一张票，为什么下一层可以分开？

```sh
lake env lean --run tools/qcert/ReadBoundary.lean
```

这次用 A 的票分别验 A、B，以两条带各自恢复的笔运行主段规（从第 0 笔起、含开放尾段），再从第 0 段在全段表上作最大延伸选枢。两条带均 111 拍，27 个有向笔跨度逐项相同：

| 目标带 | 首笔上沿 | 技术段 | 实选段窗（右开）→ 原始源窗（闭） | 恰好两枢的分支 |
|---|---:|---:|---|---|
| A | 296 | 7 | [0,3) → [1,61]；[3,7) → [61,109] | 向上扩展 |
| B | 164 | 5 | [0,3) → [1,61] | 无；实取一枢 |

[文件消费者](../../../../tools/qcert/ReadBoundary.lean) 用同一张票，在 B 读回的是 **164**。它还将验出的笔表、两枢分支分别与各自的原生入口对照。笔端点的来源相同，不意味着段确认或选枢时所读的价格相同。两枢读取沿用扩展层 `Xidx.branch`；涉及冻结定义 `zZone` 的一般对接及具体反例保留在[原审科学冻件](https://github.com/Newchanlun/NewChanlun/blob/af1d5d059f2430f7349967033d63891dc81351af/pre-research/fm-pre-2762-r2-ratio/query-certificate-general/Selected.lean)，不登记在本批纯结构台账。

## 守卫、路径与结果

每项守卫写明读高还是低、比较符、左右原始拍号和真值。[verify_iff 与 same_path_iff](Program.lean) 证明：验票器既要在目标报价上核对真值，也要重建每一道问题，并在同一位置停止。对参考带的**规范票**，守卫全真恰好刻画同一**证书程序**路径；对任意来票，只验守卫真假不够。[两拍见证](Examples.lean) 交换并列高点的最后一道题的两端，每项仍真、长度不变，依旧拒收。反过来，两条不同的证书路径也能给出完全相同的原生合并根。

证书程序可用已证引理跳过原生选笔器的回溯及收尾修补；它没有记录原生解释器逐条执行的比较。一般结论由 Lean 核验；19 拍翻序、两拍错问和十拍域外是库内的具体闭证。上面的 111 拍命令是正式入口的运行观察；相应的内核见证和「同票、目标自有价格」分别见[科学冻件](https://github.com/Newchanlun/NewChanlun/tree/af1d5d059f2430f7349967033d63891dc81351af/pre-research/fm-pre-2762-r2-ratio/query-certificate-general)与[非作者复核及完整源码](https://github.com/Newchanlun/NewChanlun/issues/2634#issuecomment-7617645578)。文件命令分派沿用[阶段修订](https://github.com/Newchanlun/NewChanlun/tree/4d606aa6b1f05219adc2fa7dfff00028b14027ea/pre-research/fm-pre-2762-r2-ratio/query-certificate-general)。
