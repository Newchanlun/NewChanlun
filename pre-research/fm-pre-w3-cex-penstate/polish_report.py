from pathlib import Path
p=Path("REPORT.md")
s=p.read_text().replace("带回各组实数","按各组输入个数加权").replace("偶遇没有合法后继时提前截断","若连续 100 次提议均无合法后继则提前截断")
s=s.replace("第二遍使用这些读数给每条实际输入落格；不是把 11,728 个代表当作全部行情。","第二遍使用这些读数给每条实际输入落格。全部[代表序列](evidence/representatives.txt)和[主干返回值](evidence/oracle-rows.txt)随报告交付。")
p.write_text(s)
