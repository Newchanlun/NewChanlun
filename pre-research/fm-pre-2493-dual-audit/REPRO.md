# 复算入口

固定提交为 405fb24662acd41e689149b9f3dd318ab6b2e6e9。baseline 是从该提交导出的 63 份输入，trial 是在 baseline 上替换四份定义的候选，small 是两价格字段的独立试验。镜像不含 build 或任何 .lake。所有命令应在独立审计副本执行。复制到别处时先把 scripts/lean.sh、rebuild.py、lock_diff.py、build_research.sh 的 ROOT 指向自己的副本，保留只读依赖路径。首次构建用新的空 build 路径，不要清理别人的目录。

1. python3 scripts/check-inputs.py 从固定 Git 对象逐份比较 63 个输入；需要原送审目录在同级。修订面是 Alt/Basic、Base/Segment、Level/Rule、Level/CarryNine。
2. python3 scripts/rebuild.py baseline --force 及 python3 scripts/rebuild.py trial --keep-going --force 编译全部 59 模块，后者退出非零是本试验的输出。两文件阶段的源码在 build/two 中由 baseline 加 Basic、Rule 组成，以 two 符号链接作构建根。分阶段解阻只使用 evidence/probe-patches 的五份源码；build/probe 以 trial 为底，build/probe-lib 对成功的 trial-lib 文件逐个建立链接，使同名 Lean 包头可见，新增探针对象写到 probe-lib。然后运行 bash scripts/probes.sh。build/pass1 从基准取未改的 Base/Segment 与 Level/CarryNine。按声明去重见 scripts/failure-map.py 和 scripts/compare-failures.py。
3. bash scripts/build_research.sh 重编研究及其公理清单。附加审计证明分别用 scripts/lean.sh research -D warningAsError=true AuditParse.lean、AuditParity.lean、AuditStrictParity.lean 运行。
4. 锁计算须先建立 build/auditor-lib/Auditor，并用 scripts/lean.sh auditor -o "$PWD/build/auditor-lib/Auditor/EnvGates.olean" Auditor/EnvGates.lean 编译受信计算器；python3 scripts/lock_diff.py trial logs/lock-trial.json 从新对象读锁。baseline、small 的参数名同各自目录。散列是被测 FM-lock-v3 语句锁的一部分。
5. 使用 c++ -O2 -std=c++17 scripts/measure_dual.cpp -o build/measure，分别运行 build/measure batch data/btc-segs.txt 和 build/measure market data/btc-segs.txt。镜像仅保留 .cpp.txt，内容与 C++ 源相同。scripts/metric-semantics.py 只为同一随机流分拆计数，生成的 build/metric-semantics.cpp 用相同选项编译运行。logs/metric-semantics.log 每行七列依次为：L1 切点不同、更高层单独不同、在线尾坐标不同、仅扩展标志不同、destroyed 或尾坐标不同、离开位置或尾坐标不同、destroyed 或完整在线返回值不同。第 0 行默认九段，第 1 行无上限。
6. scripts/market-rebuild.py 从固定提交读取 BTC 夹具，用同一提交的 src/newchan 解析代码重新提取段，不使用主干工作树中的可变源码。构建用的只读解析依赖路径见该脚本，以及上一轮 REPRO.md 中的 git archive 输入清单，本审放在 build/parser。
7. python3 scripts/make-small.py 生成 small 的 5 个源码改动，按 small 模式重编。scripts/small-frame.py 移植作者的历史极值与塔归纳，并用历史上首末价位于闭跨度极值之间构造新价格证书。small/AuditSmallParity.lean 从固定版抽取通用奇偶证明，绕开与这四条无关、尚未迁移的测试构造器。small/AuditSmallMarket.lean 用本审复取的 126 组数据核验真实样本的规范切点。三者均为 scripts/lean.sh small -D warningAsError=true 后加相应文件名。

数值模拟、内核证明、票内裁定属于不同证据。完整诊断在 logs，逐条解释在 AUDIT.md。
