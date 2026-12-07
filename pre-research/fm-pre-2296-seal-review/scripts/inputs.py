from pathlib import Path
import subprocess as s,json,concurrent.futures
root='repos/Newchanlun/NewChanlun/'
prs=[2488,2512,2518,2522,2528,2537,2540,2569,2595]
ids=prs+[2296,2475,2486,2493,2500,2474,2517,2476,2515,2478,2484,2487,2558,2321,2539,2597,2598]
def get(p):return json.loads(s.check_output(['gh','api',root+p]))
def run(i):
    b=get(f'issues/{i}')
    rows=[]
    n=1
    while True:
        a=get(f'issues/{i}/comments?per_page=100&page={n}');rows+=a
        if len(a)<100:break
        n+=1
    if i in prs:
        rev=get(f'pulls/{i}/reviews?per_page=100')
        rows += [r for r in rev if r.get('body')]
    f=Path(f'logs/票{i}.md')
    f.write_text(b['title']+'\n'+b['html_url']+'\n'+(b['body'] or '')+'\n'+'\n'.join('\n'+r['html_url']+'\n'+r['body'] for r in rows))
with concurrent.futures.ThreadPoolExecutor(5) as x:list(x.map(run,ids))
for i in [7432201989,7471485952]:
    b=get(f'issues/comments/{i}');Path(f'logs/输入{i}.md').write_text(b['body']+'\n')
