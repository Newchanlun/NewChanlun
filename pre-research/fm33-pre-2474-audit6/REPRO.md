# 第六步独审复核入口

以下路径以本独审目录为基准。受审源码在同级 fm33-pre-2474-step6，均从只读来源复制。build 不进镜像，scripts、evidence 与 logs 下的文本供复核。

* 版本与卫生：scripts/checkfiles.py 对 Git 归档明文比较。scripts/init.sh 记录初始复制、当前主干应用补丁及 #2500 直接应用失败的实验，当作记录而非就地覆盖运行。各副本从空 .lake/build 开始，.lake/packages 指向任务给定的只读缓存，在副本的 lakefile.toml 既有 [leanOptions] 下增加 warningAsError = true。scripts/env.sh 限制写入边界。研究入口是 `scripts/env.sh build/research lake build ChanTest.Step6Verify`，当前主干补丁是 `scripts/env.sh build/formal_math lake build`。
* 定理、公理和管线：在研究副本的 `lake env lean -DautoImplicit=false -DwarningAsError=true` 后给 scripts/Scan.lean、Premises.lean、Ablations.lean 的**绝对路径**。前者以归属模块找全部定理再收集传递公理。scripts/statements.py 从定义文件逐段取陈述。给定代码的来源和插桩点见 scripts/ablations.py。
* 判例：scripts/fixtures.py 从第四步独审原始顶点与期望生成 Grid.lean。在 build/research（旧主配置）和 build/formal_math（补丁）分别执行同一文件。scripts/kernel_grid.py 将两个读数表生成逐行内核等式，再在各自环境运行。
* 枚举：`TMPDIR="$PWD/tmp" clang++ -O2 -std=c++17 -x c++ scripts/model.cpp.txt -o build/model`，然后 `build/model > logs/enum.log`。枚举二进制不链接 Lean 或作者程序。每行五列是笔数、链数、Land 对主干、Land 对 Min、Min 对主干的差异。前两组见证的前三元组中末位 0/1/2 表示开放/无缺口/第二种。末尾类别掩码见源码。scripts/bounds.py 由同一独立模型生成单次闭/严格版的一步追加检查，读数依次是分母、两臂坏行数、两臂回写数。
* 锁：从本轮归档 verification/auditor 独立 `lake build`。在待测副本 `lake env` 中执行该 fm_audit 的 `env --manifest`，输入 evidence/manifest.json 或 combined-manifest.json。scripts/locks.py 及 jointlocks.py 分别复算锁差和与 #2500 的锁交集。
* 衔接：对 bridge-new 的 Segment.lean、固定版 Segment.lean 与 Segment.patched.lean（顺序为我方、共同基准、对方）用 git merge-file -p；scripts/overlay.py 只解这一个相邻插入冲突。先编原 RealEndpoints 得 logs/combo.log。两个环境同编 scripts/Integration.lean，组合环境再编 Counter.lean、Arms.lean。只在自己的组合副本换成 scripts/Decoupled.lean 后重编整个包。logs/checks.log 登记成功和预期失败，替代镜像脚本未收录的 .exit 小文件。
