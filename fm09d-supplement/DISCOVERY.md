# #2337 正文区缺录清单

[missing_lines.jsonl](missing_lines.jsonl) 共 **79 个课行、247 处引用文件行**。其中 **13 个**由登记册主册或总计划手册正文直接指到（R2 修复同课两端全限定范围展开后，自登记册 `033:24 至 033:30` 与 `054:54 至 054:58` 补出 `033:28` 与 `054:56`）；其余来自本次任务点名的仓内正本和声明包。旧台账有 1,604 条，现行准入表有 790 条；清单中的每个课行在两者里都没有记录。

- **018:26（id 1611）**：总计划手册 `fm09-register/FM-MASTER-PLAN-v2.md:491` 引盘整定义。
- **018:36（id 1612）**：#2320 引文正本 `pack/fm10c/citations.jsonl:71` 收作二级旁证；引文包正文、对撞报告和 Fable 裁定也指到该行。
- **038:20** 同样由 #2320 引文包指出是缺录正文；**078:50** 被声明台账和 Lean 文档串作为二级旁证使用。机器清单保存了各自的引用位置。

## 查法

[find_missing_maintext.py](find_missing_maintext.py) 从下列 Git 对象读取引用源。每个引用位置保存 `rev`、`path`、1 起文件行号 `line`、实匹配引用写法 `ref` 和来源分组 `area`。

| 引用源 | 冻结版本 | 文件数 | 指到的缺录课行数 |
|---|---|---:|---:|
| `fm09-register/FM-09-原典登记册.md` | r3 `77c6aa6eb86ced320ea7d2e15a20087c4fa63922` | 1 | 12 |
| `fm09-register/FM-MASTER-PLAN-v2.md` | 同上 | 1 | 4 |
| `formal_math/formalization.yaml`、`formal_math/Chan/` | main `9e658f8ed2a578e534bd7bb80ae3526a41069411` | 82 | 5 |
| `.chanlun/definitions/`、`docs/adr/`、`CONTEXT.md` | 同上 | 86 | 60 |
| FM-10c/d/e 各包的 Markdown 与 `citations.jsonl`，以及 #2320 对撞报告与裁定 | 见脚本 `PACKS`、`COLLISION`、`RULINGS` | 20 | 6 |

末列可重叠；其中总计划手册指到的 4 行是 `018:26`（第 491 行）与 `101:30`、`101:34`、`101:36`（第 517 行 `101:28 至 101:38`），后三行也见于登记册主册，因此两来源并集仍为 13。脚本只认能落到正本博文物理行的明确课行号，如 `018:26`、`018-第18课.md:26`、`第18课:26`。逐字引文、旁证和正文内带明确课行的概括都计；同课的 `/:行` 列举和明确范围逐行展开。仅提课号、不带正本物理行的文字、未指明来源版本的旧 `第N课L行`、自动关键词/判例索引、台账备注、验收夹具和工作草稿不作发现源。例如教义文件的旧 `第20课L18` 所附摘句实际在博文 `020:60`，不能把它读成 `020:18`。无课行号的摘句不做全文反查。

只有原文非空且在正文区内的课行可入清单。区界沿用登记册 `tmp/lib.py`：有 `↑正文` 的只取界标之前；无界标的 004、006、046、085 课分别止于 22、24、35、50 行，另五课取全文件。区内标题、编者注、帖中转引仍交两路判定，不预先当成作者文字。只按课行减去冻结台账**所有**归属和现行准入表的已录课行，不查某条已录引文有没有盖住整行。

课行用三位课号加物理行号去重，同一课行在同一 Git 对象的同一文件行只留一个引用位置。输出按课号和数字行号排序，新 id 从旧台账最大 id 1605 后顺排。每条的 `source_path` 指向 `docs/chanlun/text/blog/`，`quote` 是物理行的完整 Unicode 文本，不含换行，不作标点或空白归一。两路使用同一摘句。

## 复跑

在本证据分支的仓库根运行；如本地缺冻结 Git 对象，先取对应远端分支：

```sh
git fetch origin main evidence/2310-fm09-register-r3 pack/fm10c pack/fm10d pack/fm10e evidence/2320-fm10c-collision evidence/2320-fable-rulings
python3 -I fm09d-supplement/find_missing_maintext.py --selftest
python3 -I fm09d-supplement/find_missing_maintext.py --check
```

`--selftest` 验证范围与续行解析器的 17 组回归用例（含中文课号全限定范围 `第54课:54 至 54课:58`、全角空格 `033:24　至　033:30`、正本路径前缀 `docs/chanlun/text/blog/033-第33课.md:24 至 docs/chanlun/text/blog/033-第33课.md:30` 与跨课/跨行负例）。`--check` 只读，先跑同套解析器自检再逐字节比对重建结果；需要重写清单时改用 `--write`。本次 `--check` **退出 0**，报告 190 个引用文件、79 个缺录课行、247 处文件行，两个已知案例均由指定来源检出。现算语料指纹与 `CORPUS_FINGERPRINT` 相符：

```text
b6a35574ed6db3625da6d18f4e11c8976874ba66b0e888362e1769483f0c0a0d
```

交给独立乙路的是 **`fm09d-supplement/missing_lines.jsonl`**，配合冻结语料和 `formal_math/sources/admit/SPEC.md` 阅读。只从证据分支提取这份清单，不向乙路传递 `pass-a/`。
