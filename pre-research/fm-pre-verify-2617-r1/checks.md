## 绑定与结论

第一轮非作者独立核验：**BLOCK**。核验者：T3 Code / Codex，`gpt-6.2-astra`，`xhigh`。阻断在清单第 4 项和第 5 项，不要求重写证明。`dir_flip_flip` 私有化按第 7 项放行。

* head_sha：`7171ee197302ab0a101903ffd29b2ff4ec73a53e`
* base_sha：`47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295`
* base_branch：`main`
* 独立克隆重算的 `git diff base head | git patch-id --stable`：`6781555745278e90b69a33a53a9b61816fb789c9`
* 正文快照：按指定的 gh 命令含末尾换行共 15445 字节，SHA-256 为 `6384e0e3377fc3c2211fa735e92c8704c1bda28cf72157d1f02a553f908054d1`。下文正文行号据此。

## 第 2、3、6、7 项

**第 2 项：82 个冻结定理类型、18 个公开定义通过。** 取 `9bd14c19b444ebd06f910451252eff7a74404a38` 的七个冻结原件。在独立克隆的八模块定向构建中，Ubuntu、Lean 4.36.0、只读绑定的金源缓存、`LEAN_NUM_THREADS=4`、`lake build --wfail` 返回 0，2061 个作业。把冻结签名与定义体换名放回各自命名空间，保留绑定元、宇宙、实例及所指的入库声明。复核程序对齐宇宙参数后，以 Lean `isDefEq` 比较完整常量类型，对定义另比定义体。冻结占位证明只用于生成待比的参考类型；公理检查用另一文件，只导入候选模块。

| 入库模块 | 核对的公开定理类型 | 核对的公开定义体 |
|---|---:|---:|
| AltBasics | 39 | 1 |
| SmallModelSegs | 3 | 4 |
| PenStateMachine | 14（首轮 10、二轮 4） | 2 |
| PenStateMachineWitnesses | 3 | 1 |
| PenTransitionCounterexamples | 6 | 8 |
| RhythmBasics | 17 | 2 |

六文件的公开声明名称与对应清单取指定例外后的名称集合相同；没有额外公开声明。`PenTransitionCounterexamples` 与冻结见证文件逐字节相同。

**第 3 项：93 条公开定理逐条 `#print axioms`。** 6 条无公理依赖，另 87 条的公理并集只有 `propext`、`Classical.choice`、`Quot.sound`。八个候选源文件无清单所列禁项。`RhythmWitnesses.lean:11` 是允许的 `set_option maxRecDepth 16384`，第 85、103、111 行是 `decide +kernel`。基线先例在 `CanonicalTowerHistory.lean:271`、`Closeout2322Witnesses.lean:47,54` 和 `Closeout2320Witnesses.lean:33,192`。

**第 6 项：八个 A，10160 行新增，0 行删除。** `git diff --name-status` 只有指定的八条路径；定义、锁、台账无差分。

**第 7 项：没有查到未引用的公开同题。** 用 93 个新声明的前提、结论在基线五个 Lean 库的公开签名中找同题；对定向构建已导入的主干定理与生成常量另做 Lean 类型表达式对比。公开同题 `Chan.Proofs.RealEndpoints.priceDir?_dualSeg` 经 `#check` 确认，`AltBasics.lean:79` 的证明直接引用。`#check` 显示主干 `Chan.Proofs.RealEndpoints.priceDir?_mapEmb.{u}` 的两个价格类型共用宇宙，而本 PR 的 `seg_mapEmb_priceDir?.{u,v}` 允许独立宇宙，因此不是同一陈述。`CleanSplitUpper.lean:281,284` 两条端点界引理均为私有。

**`dir_flip_flip` 的裁定：放行。** `#check Chan.Proofs.DirectionReadersStructure.dir_flip_flip` 返回 `(x : Chan.Defs.Alt.Dir) : x.flip.flip = x`。`AltBasics.lean:38` 是 `private theorem`，文件内仅第 179 行的 `simp` 引用。冻结评论建议复用主干，但封闭清单第 7 项只查公开定理；这次不要求增添导入。

## 第 4、5 项：逐句替换

下列替换只改文档串、模块说明和 PR 正文。第 4 项的位置在 `formal_math/Chan/Proofs/`，唯 `PenTransitionCounterexamples.lean` 在 `formal_math/ChanTest/`。第 5 项按 PR 正文行号标注。
