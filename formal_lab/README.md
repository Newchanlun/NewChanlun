# Lean 研究库

要查某个主线声明有哪些研究结果，不必读 Lean 源码。先在仓库根目录加载工具链，再查台账：

```sh
source scripts/fm_env.sh
python3 -I formal_lab/tools/lab.py status --decl Chan.Defs.Alt.Seg --topic Units2493 --json
```

`--decl` 按陈述中实际出现的声明全名匹配，可与 `--topic`、`--kind proved|refuted|open` 和 `--stale` 组合。加 `--json` 得到 JSON 数组。

## 依赖与首次构建

先在 `formal_math/` 准备钉选的 Mathlib 预编译依赖，按[主线普通构建说明](../formal_math/verification/runner/README.md#mac-并行闸门依赖副本放在-orb-原生文件系统2579)使用独占副本。研究包共用 `formal_math/.lake/packages`，不再下载另一份。正常检出已有 Lake 生成的清单；首次新建清单时，在依赖已齐备后运行：

```sh
(cd formal_lab && MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail ChanLab ChanLabTools)
```

该开关跳过 Mathlib 的更新后取缓存钩子。两个包的 `lake update` 不得并发，同一份依赖副本也不要同时写入。

## 入库：登记一个可查的陈述

| 已有材料 | 放在哪里 | 源码形状 |
| :--- | :--- | :--- |
| 已证结果、能证明路径有别的分离见证 | `ChanLab/Proved/<主题>/` | 独立定理，或 `X : Prop` 与 `X_proved : X` |
| 对一个具名陈述的反例，包括反例先行和对撞找到的否定见证 | `ChanLab/Refuted/<主题>/` | `X : Prop` 与 `X_refuted : ¬ X` |
| 不可证报告标为研究项的陈述 | `ChanLab/Open/<主题>/` | 只写 `X : Prop`，不附证明 |
| 暂不升格的预研 Lean 件 | 按上述三类分流 | 票面留台账条目及陈述摘要 |

每个 Lean 文件从 `module` 开始，定义放 `@[expose] public section`，定理放 `public section`。只导入所需的 Mathlib 子模块，定理库不导入 `ChanLabTools` 或 `ChanExplore`。未决条目得到证实或否证时，把文件移到对应目录并补上定理，`X` 定义逐字保留。

在 `ledger.jsonl` 为每条独立定理或具名陈述加一行，手填以下五项：

```json
{"name":"ChanLab.Seed.OneEqualsZero","topic":"Seed","source":"#2633","search_bound":"自然数 0 与 1","note":"只用于演示已否证形态。"}
```

`name` 是 Lean 全名；成对条目登记 `X`，不重复登记后缀定理。未决和已否证条目把搜索范围写进 `search_bound`；没有开展有限搜索时留空。随后运行：

```sh
python3 -I formal_lab/tools/lab.py admit
python3 -I formal_lab/tools/lab.py admit --check
```

第一条运行严格构建，检查实际 Lean 环境、模块导入、条目形态和台账，一致后写回现算字段。第二条不写台账，适合提交前和 CI。绿行是 `LAB GREEN OK <条目数>`，红行以 `LAB RED` 开头。

`refs_locked`、`refs_unlocked` 与 `refs_local` 区分主线受锁、主线未受锁和研究库局部引用。后两类都为空才标 `pure: true`。陈述摘要对定理类型或命题定义体编码，忽略绑定名和源位置，不包含证明体。`base_commit` 记录最近改变 `formal_math/` 的提交（不计 README 指针），因此单独提交研究条目不会让台账自指。

## 检查主线变化及生成任务书提示

切换主线版本后逐模块重建，不删除条目：

```sh
python3 -I formal_lab/tools/lab.py stale
```

失败模块的条目设为 `stale: true` 并列出，其他条目恢复 `false`；发现过期仍退出 0。要进一步筛选，运行 `status --stale`。想把落位和自查口径交给实施工位时，运行：

```sh
python3 -I formal_lab/tools/lab.py brief
```

夹具用 `python3 -I formal_lab/tools/lab.py selftest` 运行。夹具只在临时隔离的研究包中构建，生产库不纳入它们。

研究库的结论不构成主线依据。升格沿用主线 `decl` 与 `proof` 角色 PR，并经非作者独立评审。
