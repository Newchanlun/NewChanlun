from pathlib import Path as P
import subprocess,re,json
git=lambda *a:subprocess.check_output(['git','-C','checkout',*a],text=True)
pr=P('sources/pr2574.md').read_text()
blocks=re.findall(r'改(前|后)：\n```lean\n(.*?)\n```',pr,re.S)
for k,txt in blocks:
 r='HEAD' if k=='后' else 'origin/main'
 f='formal_math/Chan/Defs/'+('Base/Pen' if '预算' in txt else 'Dynamics/Divergence')+'.lean'
 print(k,txt.splitlines()[0],txt in git('show',r+':'+f))
print('git 差分：',git('diff','--name-status','origin/main','HEAD'))
for f in ('formal_math/statement-lock.json','.github/devskim-reviewed-1488.json'):
 print(f,git('diff','origin/main','HEAD','--',f)=='')
for t,l in [('044',[24,26,30]),('072',[42]),('037',[20]),('053',[28])]:
 ls=next(P('checkout/docs/chanlun/text/blog').glob(t+'-*.md')).read_text().splitlines()
 print(t,[(n,ls[n-1]) for n in l],next(i+1 for i,s in enumerate(ls) if '↑正文' in s))
