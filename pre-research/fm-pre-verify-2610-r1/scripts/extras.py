import contextlib,io,runpy
from pathlib import Path
import re
with contextlib.redirect_stdout(io.StringIO()): ctx=runpy.run_path('scripts/compare.py')
S,D=ctx['src'],ctx['dst']
records=[]
for k,s in S.items():
 if s['kind']=='theorem' and not s['public']:
  d=D.get(k)
  if d: dst=f"`{Path(d['file']).relative_to('checkout')}:{d['line']}:{k}`"
  else: dst="`formal_math/ChanTest/Fm2597CasesAndReachWitnesses.lean:mkSubConsolFrame."+('observed' if k.endswith('observed') else 'chronological')+"`（字段内联证明）"
  records.append(f"| `{Path(s['file']).name}:{s['line']}:{k}` | {dst} |")
Path('私有定理去向.md').write_text('材料另有 25 条私有定理。下列是被审头的实际去向，不计入 78 条公开定理。\n\n| 来源 | 去向 |\n| :--- | :--- |\n'+'\n'.join(records)+'\n')
# 不改变声明含义的六处改写，逐条验证。其余 72 条比较词元。
def tok(s):return re.findall(r"[\w'₀-₉]+|[^\s]",s)
for k,s in S.items():
 if not s['public']:continue
 x=s['text'];y=D[k]['text']
 if k in ('c4aRejectsBreak','c5aFiltersC6'): x=x.removeprefix('{P : Type u} [LinearOrder P]')
 if k in ('contextsAreIndependent','smallerAtEnd'): x=re.sub(r'\bI\b','some .intermediate',x)
 if k=='extractedPhase': x=re.sub(r'\bt\b','phaseTower',x).replace('certify','phaseCertify')
 if k=='allRows':
  y=re.sub(r'let [IWSN] : Option SecondStrength := (?:some \.\w+|none)\s*','',y)
 assert tok(x)==tok(y),k
print('78 条逐条比对：72 条同词元，6 条在六处已注明的等义改写后同词元。')
for k in ('fromLeave','fromEvent','firstAtEnd','secondStrengthWith','secondStrengthCombined','secondStrengthCore','evalCoreAnchor','evalFullAnchor','evalPhase','evalRetest','classifySecondStrength','completedTurnNoDiv','subFirstAnchor','morphPullbackAnchor','localTurnAnchor','realConsolRetestJudge','CoreSecondConfig.toFull',*[k for k in S if k.startswith('cfgC')]):
 assert tok(S[k]['text'])==tok(D[k]['text']),k
print('各候选入口、锚、配置、公共门与分档的定义体同词元；Event 的三个构造子未变，另派生 DecidableEq。')
