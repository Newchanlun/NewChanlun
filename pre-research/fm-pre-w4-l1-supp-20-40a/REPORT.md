# FM-20（#2622）与 FM-40a（#2624）补充陈述证明阶梯第一级报告

## 统计

7 条冻结陈述证出 7 条，2 条判例通过 2 条，无未证出项，无 `sorry`。全包 `lake build --wfail`（`LEAN_NUM_THREADS=4`）退出码为 0（3868 jobs 全部通过）。

## 逐条结果

| 声明名 | 类别 | 结果 | 证明行数 | 轮次 |
|:---|:---|:---|---:|---:|
| `Chan.Proofs.CenterBasics.centerMapEmb_dual` | 冻结陈述（#2622） | 证出 | 3 | 第 1 轮 |
| `Chan.Proofs.CenterBasics.centerMapEmb_undual_dual_dual` | 冻结陈述（#2622） | 证出 | 3 | 第 1 轮 |
| `Chan.Proofs.ProxyKernel.maximalMacdColorRun_iff_strictDeaLeg` | 冻结陈述（#2624） | 证出 | 26 | 第 2 轮 |
| `Chan.Proofs.ProxyKernel.maximalMacdColorRun_iff_weakDeaLeg` | 冻结陈述（#2624） | 证出 | 40 | 第 2 轮 |
| `Chan.Proofs.ProxyKernel.macdSeq_hist_eq_secondDiffKernel_add_boundary` | 冻结陈述（#2624） | 证出 | 100 | 第 2 轮 |
| `Chan.Proofs.ProxyKernel.macdSecondDiffKernel_hasSum_standard` | 冻结陈述（#2624） | 证出 | 35 | 第 2 轮 |
| `Chan.Proofs.ProxyKernel.macdSeq_linear_firstValue_transient` | 冻结陈述（#2624） | 证出 | 35 | 第 2 轮 |
| `ChanTest.ProxyKernelWitnesses.fine_macd_hist_separates` | 判例（#2624） | 通过 | 原样入库 | 第 1 轮 |
| `ChanTest.ProxyKernelWitnesses.price_red_sum_vs_signed_sum_opposite` | 判例（#2624） | 通过 | 原样入库 | 第 1 轮 |

## 分支、提交与文件

* 分支：`proof/fm-w4-supp-20-40a`
* 基线：`37cb70ab3d02c490e6c244e5d694de530c5bad6b`
* 合并基线提交：
  * `1eb9e781336c79efa82d5fe08185190d219e5893`（合入 `proof/fm-w4-fm20-center-basics` 头 `130bb38e6ed8d9d2e506a44f45c12b4ce156a8f5`）
  * `9f731aae8202d2c7e92e42e4066ac6f2dffe95ff`（合入 `proof/fm-w4-fm40a-proxy-kernel` 头 `745259cd300ec6a11c1107604278fb275f2c00fb`）
* 本次证明提交：
  * `678340a59e165f6cc64afb45ba482491dfc4e2bd`：`proof(formal_math): #2622 #2624 证明中枢对偶换价律并入库 MACD 判例`
  * `c65511dcd20a8f131a0fd85d49203961e0ad2902`：`proof(formal_math): #2624 证明 MACD 同色柱组、二阶差分核、标准核和与匀速暂态`
* 头提交：`c65511dcd20a8f131a0fd85d49203961e0ad2902`
* 三个新增入库文件及行数：
  * `formal_math/Chan/Proofs/CenterBasicsDual.lean`：36 行
  * `formal_math/Chan/Proofs/ProxyKernelMacd.lean`：836 行
  * `formal_math/ChanTest/ProxyKernelMacdWitnesses.lean`：29 行（SHA-256 `db50b4c61433e663518bfb65a5d439ec067f2c23da9322dc3c5232eae4fdc144`，与冻结件逐字节一致）

## 环境、磁盘与依赖方式

* 开工磁盘（`df -h`）：
  * Mac 数据卷：总计 926Gi，可用 5.5Gi（完整读数见 `disk-mac.log`）
  * 外置盘 `/Volumes/AgentStorage`：总计 931Gi，可用 19Gi
  * OrbStack Linux 根卷 `/dev/vdb1`：总计 118G，可用 4.6G（完整读数见 `disk-orb.log`）
* 依赖方式：因 Orb 原生盘可用空间不足以复制 7.3G 的金源副本，按任务书约定将只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 以 `mount --bind` 加 `remount,ro,bind` 只读方式挂载至本任务克隆的 `formal_math/.lake/packages`。全程未向依赖目录写入，未从源码编译 Mathlib。收尾已卸载挂载点并删除 `/var/tmp/fm-pre-w4-l1-supp-20-40a`（见 `cleanup.log`）。
* 校验与公理检查：
  * 9 条声明的 `#print axioms` 仅包含标准公理（`centerMapEmb_dual`、`centerMapEmb_undual_dual_dual` 为 `[propext, Quot.sound]`，其余 7 条为 `[propext, Classical.choice, Quot.sound]`），无 `sorryAx` 与禁用写法。
  * 所有公开声明的名字、绑定元、类型及辅助定义体与冻结件逐字一致，未新增任何冻结件以外的公开声明。
* `formal_math/Chan/Proxy/` 三文件交卷前 SHA-256（与基线完全一致）：
  * `Ema.lean`：`2b7a742c10651504540ed9a5230c26c6c9d914a94aa5a597deeaeed0a09bc1fd`
  * `MaArea.lean`：`e4ed632a080a6b0cd51f8423a8df3c9d359c9ca692fde7ee5faeaef1f3d8e23f`
  * `Macd.lean`：`b60ddb55cc8137b770580a564622eb34c6c4dfc57fdd1ed8932efb914c5d10ec`
