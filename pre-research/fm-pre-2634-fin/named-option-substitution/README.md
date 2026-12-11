# #2634 · 具名期权替代

[结果与逐账读数](结果.md)｜[下游消费入口](src/Consumer.lean)｜[单账实成](src/Named/Execution.lean)｜[联合充要条件](src/Named/Capacity.lean)

把包解到空目录后运行：

```sh
zsh replay.zsh
zsh replay.zsh LedgerReadout.lean
```

要求 Lean **4.36.0** 和 mathlib **fc4f59e577feb1a4956671bc04ac18aaaf8cd842**（v4.36.0）及其依赖已构建。脚本默认使用本机的对应 elan 编译器与既有 mathlib 缓存。在其他机器上，设置 `LEAN_BIN` 为该版 lean 的完整路径，`MATHLIB_SEARCH_PATH` 为各依赖的 `.lake/build/lib/lean` 目录，用冒号相连。无需 NewChanlun checkout 或其 .olean。默认构建目录是本包下 build，可用 `BUILD_DIR` 指向另一空目录。

脚本按 [upstream.list](upstream.list) 从源编译 80 个项目上游模块，再编 [Market](src/Named/Market.lean)、[Execution](src/Named/Execution.lean)、[Capacity](src/Named/Capacity.lean) 与独立导入入口 [Consumer](src/Consumer.lean)，全部 warnings-as-errors。带参数则只编指定模块：在已完成的 build 上，把自己的消费者置于 src/ 后运行 `zsh replay.zsh MyConsumer.lean`。

包中 src/ChanLab 与 src/Chan 按模块路径镜像自主干 **35f7f226a1eecd18a61377ff5de415575333ee14** 的 formal_lab 与 formal_math。对应文件由 [extract.py](extract.py) 用固定提交的 Git 对象逐份读取；抽取脚本不是常规复跑的前置。三个 Named 模块、Consumer 和第二个消费入口 [LedgerReadout](src/LedgerReadout.lean) 是本研究新作。后者从真实末账读出两重各自四个到期金额。研究使用的现股件为 **73e806d4bd8b294e46f18ae9245154fecdc753f2**，只作制度对照，未重复引入现股撮合器。

R2 可先从 `Consumer.splitLots` 对照合账、具名和整数张，再用 `Consumer.privateCash` 比较两种结算制度。新增主定理为 `Named.joint_iff`，输入是实账、同一个未吸收节点和外部三侧深度；`Named.noLaterRescue` 检查把比较放宽到到期、首跳后允许自融资改仓时的量词。执行脚本末尾打印实际配额与公理依赖。包内不含预编译产物。
