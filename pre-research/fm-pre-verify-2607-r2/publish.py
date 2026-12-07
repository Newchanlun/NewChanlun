from pathlib import Path
import subprocess as sp,re,json
t=Path(__file__).resolve().parent
repo='Newchanlun/NewChanlun'
view=['gh','pr','view','2607','--repo',repo,'--json','headRefOid,baseRefOid,headRefName,baseRefName,body,closingIssuesReferences']
old=json.loads((t/'pr.json').read_bytes())
new=json.loads(sp.check_output(view))
(t/'before-post.json').write_text(json.dumps(new,ensure_ascii=False,indent=2)+'\n')
for key in ['headRefOid','headRefName','baseRefName','body','closingIssuesReferences']:
    assert new[key]==old[key],key
head='755fbafe43e82031caa164f4163eb4f317a0e4e2'
base='dacdab9ead1f96e4abd55bf39a8cc9207fd17d37'
assert old['baseRefName']=='main' and new['headRefOid']==head
nxt=new['baseRefOid']
log=(t/'gate1.log').read_text()
steps=re.findall(r'^FM STEP (\d) \S+ GREEN .*$',log,re.M)
assert steps==list('1234567') and 'FM RESULT GREEN 七步全绿' in log
assert (t/'serialization-1.log').read_text().endswith('退出码 0\n')
assert (t/'target.log').read_text().endswith('模块构建退出 0\n')
assert '722ee0684ff4287a739336b57ce707f454eb204e' in (t/'audit.log').read_text()
mainline=f'发评前远端 `main` 为 `{nxt}`，'+('与绑定基线相同。' if base==nxt else '已前进；以上结论只绑定本记录所列基线。')
body=(t/'report-template.md').read_text().replace('GATE_LINES','\n'.join(line for line in log.splitlines() if line.startswith(('FM STEP ','FM RESULT ')))).replace('MAIN_LINE',mainline)
(t/'COMMENT.md').write_text(body)
url=sp.check_output(['gh','pr','comment','2607','--repo',repo,'--body-file',str(t/'COMMENT.md')],text=True).strip()
(t/'comment-url.txt').write_text(url+'\n')
print(url,flush=True)
