from pathlib import Path
p=Path(__file__).parent/'REPORT.md'
with p.open('a') as w:w.write("""
第 6 项：独立外置盘克隆的两端 Git 差分为指定八个 A，新增 10160 行，删除 0 行；稳定 patch-id 为 6781555745278e90b69a33a53a9b61816fb789c9。
第 2 项：OrbStack Ubuntu 的 Lean 4.36.0 在只读绑定包缓存上完成八模块定向构建，2061 个作业。Types.lean 由冻结原件逐项抽出陈述、定义，换复核名后在入库命名空间重新 elaboration，再以相同宇宙参数用 isDefEq 比完整类型及定义体。82 个公开定理类型、18 个公开定义的类型和定义体均相同。六文件的公开声明名称集合无增项，四条否定和一个私有化条目已除外。
第 3 项：独立 Axioms.lean 导入入库模块，在合成头上逐条 #print axioms。93 条中 6 条无公理，87 条的并集为 propext、Classical.choice、Quot.sound。源码禁项零命中，RhythmWitnesses:11、85、103、111 分别是允许的深度设置和三处 decide +kernel。
镜像比对：两个来源逐项排除注释、空白，Collide 对应 F 及 Collision 两段，N 指现行 Chan.Defs.Signal；9 个定义体、2 个枚举及 7 个定理陈述相符。Hands 的 13 个定义体、4 个定理陈述相符。直接核算正文七个冻结 SHA-256；PenTransitionCounterexamples 与冻结原件逐字节相同。Ubuntu 单项预检输出 PRECHECK GREEN OK 7171ee197302ab0a101903ffd29b2ff4ec73a53e role=proof。未在本机启动七步闸门。
""")

