from pathlib import Path
p=Path('replay.py');s=p.read_text()
s=s.replace("q='OrderDual (Fin 8)'", "if rev:expr='x.val + 3' if ff=='嵌一' else '1 + 2*x.val'\n  q='OrderDual (Fin 8)'")
s=s.replace("(D/'Replay.lean').write_text('\\n'.join(out)+'\\n')","data='\\n'.join(out)+'\\n'\nfor a,b in [('反序','Rev'),('正序','Ord'),('段','seg'),('原窗','oldWin'),('后窗','newWin'),('窗口','win'),('交替','alt'),('检','caseN'),('原','orig'),('嵌一','embA'),('嵌二','embB')]: data=data.replace(a,b)\n(D/'Replay.lean').write_text(data)")
p.write_text(s)
