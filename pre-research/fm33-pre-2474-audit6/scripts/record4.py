from report import done
from pathlib import Path as P
import re
r=P('logs/grid-formal_math.log').read_text().splitlines(); o=P('logs/grid-research.log').read_text().splitlines();assert len(r)==len(o)==26
s='用第四步独审 D3Table 的 26 个期望字面值与同期 Table2474Input 的有理数顶点组表，独立生成点 K 线并通过真实旧笔规则取笔。生成脚本 scripts/fixtures.py，执行源码 scripts/Grid.lean；基准与打补丁的主干分别执行同一文件，均未导入作者的 Patched26。比较半开起止笔号与终结种类，不比较整条 Row。日志 logs/grid-{research,formal_math}.log。九格与第五步独审 AUDIT.md:54 起及 drafts/Witnesses.lean 逐格一致。\n\n'
s+='|输入|旧主配置|补丁主配置及期望|证据层|\n|:--|:--|:--|:--|\n'
for a,b in zip(r,o):
 def row(l):
  n,rs,eq=re.fullmatch(r'\("(.*?)", (\[.*\]), (true|false)\)',l).groups()
  return n,'；'.join(f'{x}→{y} '+['O','N','F'][int(z)] for x,y,z in re.findall(r'\((\d+), (\d+), (\d+)\)',rs)),eq
 n,rs,eq=row(a);nn,old,ok=row(b);assert eq=='true' and n==nn
 source='实图' if n in ['79_upper','79_lower','81_1a','81_2a'] else '正文讨论改图' if n in ['79_lower_mod','81_1d','81_2d','81_1g','81_2g'] else '派生'
 s+=f'|{n}|{old if ok=="false" else "同右"}|{rs}|{source}|\n'
done(4,'支持','补丁 26/26；旧主配置 19/26。',s+'\nN 为无缺口确认，F 为第二种确认，O 为开放。旧版错第 79 课五格及第 81 课两张 g，共七格；其中五格属于有正文依据的九格。')
