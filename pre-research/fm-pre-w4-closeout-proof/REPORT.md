# W4 批 1 关票草稿交接

四份草稿：closeout-2622.md、closeout-2623.md、closeout-2624.md、closeout-2625.md。供非作者逐句核对，之后由主控发布。每份的「待主控定」与「自查表」留给核对工位，不是已经发布的评论。未发评论，未修改票面或 PR，未推业务分支。

## 证据

* 源码基线：285b25acc9be0e057989f286ebf264c93dfa3ba5。在 OrbStack 的临时无 blob 稀疏克隆中检出 formal_math 与 scripts。Github HTTPS 克隆在 OrbStack 出现 TLS 握手错误，在 Mac 上也未连通，改用 Git 的 file 传输从共享检出只读取对象；未在共享检出 fetch 或写入。
* 票面和评论用 gh issue view 的 JSON 输出读取，PR #2643 用 gh pr view，PR #2635 在 GraphQL 连接中断后改用 gh api 读取 PR 正文、分页评论及审阅记录。四份草稿中的独审链接、末轮绑定、机械重绑定字段取原评论。参照 W3 的五张结论对账评论。
* inventory.py 的 counts 模式复算每条新增路径的行首 theorem 数；index 模式按源码命名空间定位。counts.log 是基线与文件计数；verify.log 记录全限定名、行号、计数和必列独审链接的复核。proxy-count.py 和 proxy-count.log 单独计算代理模块显式顶层声明与锁键。check-numbers.py 和 arithmetic.log 记录所列有理数样本的算术复算。
* 本工位读源码和既有核验记录，未另运行 Lean；没有使用或挂载金源依赖。本工位复查的对象是草稿与入库签名，不替代非作者发布核对。
* SHA256SUMS.sha256 对应四份草稿的原始字节。工位临时克隆中的原始 issue、PR 响应未入镜像，复核来源均在草稿内链接。
