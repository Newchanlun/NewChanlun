独立验收：PASS+NOTES

verifier: `gpt-6.2-astra`，`xhigh`，非作者独立进程  
head_sha: `24406795d6721335de235a76eb2973e5b7891320`  
base_sha: `d5c0e1aec9dd494275b31ba9b4aa5de026a10c9d`  
base_branch: `main`  
patch_id: `393133521e2880f7b2c092d66384af303edc4cb4`（`git diff <base_sha> <head_sha> | git patch-id --stable`，两段均退出 0）

`formal_lab/` 的树与上一轮已验收的 `9bbd5f71b2` 相同，继承[上一轮结论](https://github.com/Newchanlun/NewChanlun/pull/2638#issuecomment-7504652130)。本轮实审范围仅为 `.github/devskim-reviewed-1488.json` 的增量。

1. 范围通过。`git diff --name-status 9bbd5f71b2 24406795d6` 仅列该清单；`git rev-parse 9bbd5f71b2:formal_lab 24406795d6:formal_lab 24406795d6^` 显示两棵树均为 `11fdf5b535faef18abfb68f83677333ed5afa434`，且 head 的父提交即上一轮 head。两条命令均退出 0。
2. 清单通过。`python3 -I verify.py 清单` 退出 0：`files` 从 50 条变为 51 条，删除唯一新增的 `formal_lab/lake-manifest.json` 条目后，整份 JSON 与旧版语义相同，原条目顺序未变；新文件仍是紧凑单行 JSON 加一个换行。
3. 绑定通过。`python3 -I verify.py 绑定` 退出 0：冻结文件的 SHA-256 为 `e013c9f5951e00fb2177ca96e84fe3d2b0df81aaa338f0085742a3e6ffc11e54`，与登记字节相等，且恰有九条 `DS173237`。`gh run download 47976734776 -n devskim-sarif` 和针对该产物、以冻结检出为 `--source-root` 的 `python3 -I scripts/devskim_reviewed_false_positives.py` 均退出 0，实得 `excluded_results=9`、`remaining_results=0`。
4. 误报成立。`python3 -I verify.py 片段` 与 `python3 -I verify.py 上游` 均退出 0：九个原始片段逐一命中九个 Git 依赖的 `rev`，与已审定的 `formal_math/lake-manifest.json` 按包相同；mathlib 本身对应[公开标签 v4.36.0](https://github.com/leanprover-community/mathlib4/releases/tag/v4.36.0)，其余八项与[该标签的依赖清单](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/lake-manifest.json)逐项吻合，都是公开提交号。
5. 闸门未改。`git diff --exit-code <base_sha> <head_sha> -- .github/devskim-baseline.json .github/workflows/devskim.yml scripts/devskim_reviewed_false_positives.py scripts/devskim_sarif_gate.sh` 无输出，退出 0。

**观察**

原始 SARIF 的九个 `startColumn` 都写作 10，按从 1 起算的源文件列号，片段的起始引号在第 11 列。九条的行号、`charOffset`、`charLength` 和片段文本均精确匹配；按绝对偏移复核可避开这一列的显示偏差。开工时 PR 头与冻结 head 一致。

评论链接：https://github.com/Newchanlun/NewChanlun/pull/2638#issuecomment-7504865332

复核材料：`verify.py`、`验收.log`、`scan/devskim-results.sarif`、`mathlib-tag.txt`、`mathlib-upstream.json`。`sync-pre-research-mirror.sh` 只收录以 `fm-pre-`、`fm33-pre-` 开头的目录；本轮报告和日志以本任务目录为准。
