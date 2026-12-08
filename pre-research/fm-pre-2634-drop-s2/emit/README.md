# 去前提入库样本

在隔离研究包用 `sm.py drop --emit` 生成。逐批运行 `lab.py admit`，随后运行 `lab.py admit --check`；最后一批为 `LAB GREEN OK 74`。这 5 条只供选择，不在交付分支的台账里。

`ledger.json` 只包含本轮样本的登记。决定接收某条后，把 `ChanLab/` 下对应源码放入研究包，在 `ledger.jsonl` 加这一条的 `name`、`topic`、`source`、`search_bound`、`note`，再在目标版本运行 `lab.py admit` 现算字段。

样本含一个多余前提、三个必要前提和一个未决前提。名称带 `_u0` 的条目是加强陈述在价格宇宙 0 的精确实例：用它证伪原命题族，不把它与任意宇宙下的逐一否定混为一谈。
