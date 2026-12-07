from pathlib import Path
p=Path("REPORT.md")
s=p.read_text().replace("Hands.guards","HandCases.guards")
s=s.replace("第 55 行限定要查询哪一次构造", "第 55 行限定要查询哪一次构造")
s=s.replace("两例见 HandCases.guards。","两例见 HandCases.guards。buyDone 的价格为 [12,14,12,14,6,8,6,8,1,3,2,4,2,5,4]，深度 0、完成块切点 [0,8]、枢窗 [0,3)、[4,7)、[9,13)。")
p.write_text(s)
