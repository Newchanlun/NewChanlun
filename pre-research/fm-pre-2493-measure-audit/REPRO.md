# 复算入口

先在独立工作目录还原镜像源码。镜像保留 C++ 的文本副本；本机审计目录另有原扩展名文件。所有命令均在本目录执行。Lean 入口只读复用外置盘预编译依赖；不运行 lake update 或从源码编 Mathlib。正式数值保存在 logs 下，重跑输出请写到自己的目录。

```sh
mkdir -p tmp_work
for f in *.cpp.txt *.hpp.txt; do cp "$f" "${f%.txt}"; done
python3 rebuild.py ChanExplore.Measure2493.AuditAllAxioms
./lean.sh -D warningAsError=true AuditOne.lean
./lean.sh -D warningAsError=true AuditBlind.lean
./lean.sh -D warningAsError=true AuditFrame.lean
./lean.sh -D warningAsError=true AuditMarket.lean
./lean.sh -D warningAsError=true AuditOracle.lean
./lean.sh -D warningAsError=true AuditGate2.lean
```

replay.cpp 直接调用作者的三个指定批次；穷举只改为两个工作线程，不改变枚举空间或随机流。blockcounts.cpp 独立遍历起点和价格，再调默认九段胜者，分块计实际原价，不用「此条路径是否逆向」冒充块率。

```sh
clang++ -std=c++17 -O3 -pthread replay.cpp -o tmp_work/replay
nice -n 15 tmp_work/replay
clang++ -std=c++17 -O3 -pthread blockcounts.cpp -o tmp_work/blockcounts
nice -n 15 tmp_work/blockcounts
python3 prepare_variant.py
clang++ -std=c++17 -O3 -pthread sensitivity.cpp -o tmp_work/sensitivity
tmp_work/sensitivity
python3 physical.py
clang++ -std=c++17 -O3 tmp_work/phys.cpp -o tmp_work/phys
tmp_work/phys
clang++ -std=c++17 -O3 paired.cpp -o tmp_work/paired
tmp_work/paired
```

sensitivity 的 gen 0、1、2 依次为原样本、宽价域、上漂。每个字段的分母见 AUDIT 的 R5、R7、R8。physical 额外按每层的底层实际端点过门，同时比较「由来源查原历史」与「字段里保存原价」两种净向实现。paired 输出本来与改后都交替、由有变无、由无变有的三项计数。

实价原件及解析代码均来自主干固定 Git 对象，依赖现有 Python 环境的 pandas 和 numpy。market.py 的输出是每段经保序秩映射后的入价、出价、范围低、高、方向。重新解析：

```sh
repo=/Users/silencehan/Projects/NewChanlun
ref=405fb24662acd41e689149b9f3dd318ab6b2e6e9
mkdir -p tmp_work/parser
git -C "$repo" archive "$ref" src/newchan/{__init__.py,a_fractal.py,a_stroke.py,a_segment_v0.py,a_segment_v1.py,a_inclusion.py,segment_policy.py} rust/src/theta_v0/policy_records/{segment-second,second-seq-scan-budget}.json | tar -xf - -C tmp_work/parser
PYTHONDONTWRITEBYTECODE=1 "$repo/.venv/bin/python" market.py
python3 market_oracle.py
./lean.sh -D warningAsError=true AuditMarket.lean
```

原作者 750 项见 CrossCheck.lean。本审 18 条长路径输入和四个预期值在 logs/probe-data.txt，数值型 Lean 求值与 AuditOne 的纯内核证明有别。check_base.py 对 56 个送审基线逐个比较 GitHub raw 字节；hygiene.py 只扫描八个送审文件。
