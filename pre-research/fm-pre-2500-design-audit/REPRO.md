# 复算入口

使用独立外置盘目录。固定主干为 `405fb24662acd41e689149b9f3dd318ab6b2e6e9`，Lean 4.36.0；`scripts/lean.sh` 只读既有 Mathlib 依赖，私有产物落本任务 `build/`，不需要另一份 .lake。下列命令面向新的审计工作目录，不要覆盖正在使用的审计拷贝。

## 还原受审源码

先把本目录的 `scripts/`、`stages/`、`evidence/` 放到新的目录。保持同级送审目录名 `fm-pre-2500-design`，取其中 `proto.patch.txt`，然后：

```sh
mkdir -p base build logs
git -C /Users/silencehan/Projects/NewChanlun archive 405fb24662acd41e689149b9f3dd318ab6b2e6e9:formal_math | tar -x -C base
cp -R base candidate
(cd candidate && git apply --no-index --check ../../fm-pre-2500-design/proto.patch.txt && git apply --no-index ../../fm-pre-2500-design/proto.patch.txt)
python3 scripts/rebuild.py base
python3 scripts/rebuild.py candidate
scripts/lean.sh candidate -D warningAsError=true "$PWD/scripts/DirectionProbe.lean"
```

受信锁审计器仅需固定主干 `base/verification/auditor/Auditor/EnvGates.lean`。以其目录作 Lean 根，在本任务 `build/auditor-lib/Auditor/` 生成 EnvGates.olean；`python3 scripts/lock_diff.py candidate logs/locks.json` 与固定主干的 statement-lock 逐名比较。`scripts/env.sh base` 和 `scripts/env.sh candidate` 导出两棵内核环境，`scripts/compare_env.py` 比较类型与方向引用；公理交叉核对需先产生 `logs/axioms.log`。所有已算结果均在 `logs/`，不必重跑数值才能阅读。

## 采用不撤模块的迁移

`stages/` 中四份补丁按文件名顺序，相对仓库根的 `formal_math/` 应用。前两份适用于旧 Seg，后两份迁到新 Seg。它们包含对应语句锁，不含台账定稿。只需阅读第 2 步的具体改写，直接打开 `stages/02-proof.patch.txt`。若要重新生成双形状实验，先具备 base 与 candidate，再运行：

```sh
python3 scripts/bridge.py
python3 scripts/rebuild.py bridge-old
python3 scripts/rebuild.py bridge-new
```

## 复现 #2474 的联合反例

`evidence/joint-step5.patch.txt` 仅是从本次 candidate 到已合并第五步试稿的 Segment.lean 差异，不是可落地补丁。

```sh
cp -R candidate joint
(cd joint && git apply --no-index ../evidence/joint-step5.patch.txt)
python3 scripts/rebuild.py joint Chan.Defs.Base.Segment
scripts/lean.sh joint -D warningAsError=true "$PWD/scripts/JointEndpoints.lean"
scripts/lean.sh joint -D warningAsError=true "$PWD/scripts/TraceCounter.lean"
```

前一个探针证明入口、出口、包络、来源都保留；后一个证明含起笔方向的全记录等式为假。后者输入是合法单笔组成但非共端的笔表，不是直接从行情解析出的原笔表。拍板前请在 #2474 实际候选上观察同一反例。

## 复核样本

`scripts/SampleBase.lean` 和 `scripts/SampleCandidate.lean` 已将两个样本的具体输入与切点写入各版本探针，直接用对应模式的 lean.sh 运行即可。`scripts/lean_samples.py` 保留从对照器首条随机输入及相邻独审 BTC 段摘要重新生成它们的步骤。两份未压缩的逐窗口读数在 `logs/lean-sample-base.txt` 及 `logs/lean-sample-candidate.txt`。完整十万条 C++ 重放使用送审目录的 `scripts/check_invariants_2500.cpp.txt` 和 `evidence/btc-segs.txt`。
