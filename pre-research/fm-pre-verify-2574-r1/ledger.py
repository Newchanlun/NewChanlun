import re,subprocess,yaml,pathlib as P,collections,difflib
p=P.Path
def git(*args):return subprocess.check_output(['git','-C','checkout',*args]).decode()
def load(file,rev):return git('show',rev+':formal_math/'+file)
base='origin/main'; head='HEAD'
rows=lambda s:{r['id']:r for r in yaml.safe_load(s)}
file='formalization.yaml'
old,new=[rows(load(file,r)) for r in (base,head)]
assert list(old)==list(new) and len(new)==46
suffix={}
for k in old:
 a,b=old[k],new[k]
 if a==b:continue
 assert a.keys()==b.keys() and [j for j in a if a[j]!=b[j]]==['history_revision'] and b['history_revision'].startswith(a['history_revision'])
 suffix[k]=b['history_revision'][len(a['history_revision']):]
assert len(suffix)==13
oldtxt,newtxt=[load(file,r).splitlines(True) for r in (base,head)]
diff=[(i+1,a,b) for i,(a,b) in enumerate(zip(oldtxt,newtxt)) if a!=b]
assert len(oldtxt)==len(newtxt) and len(diff)==13 and all('history_revision:' in a for _,a,_ in diff)
hist=load('HISTORY.md',head)
h=dict(re.findall(r'^- \*\*(B-\d+)\*\*（[^）]+）：(.*)$',hist,re.M))
norm=lambda s:s.replace('`','').replace('**','')
assert {k:norm(v['history_revision']) for k,v in new.items() if v['history_revision']}=={k:norm(v) for k,v in h.items()} and len(h)==35
p('logs/新增文字.txt').write_text('\n\n'.join(k+' '+v for k,v in suffix.items()))
print(list(suffix),[x[0] for x in diff],len(h))
BLOG=p('checkout/docs/chanlun/text/blog')
count=0
for row in new.values():
 for c in row.get('citations',[]) or []:
  if c.get('quote') and re.fullmatch(r'\d+:\d+',str(c.get('cite'))):
   le,ln=map(int,c['cite'].split(':')); assert c['quote'] in next(BLOG.glob(f'{le:03}-*.md')).read_text().splitlines()[ln-1];count+=1
print('引文',count)
ls=next(BLOG.glob('053-*.md')).read_text().splitlines();print('053:28',ls[27],'↑正文',next(i for i,l in enumerate(ls,1) if '↑正文' in l))
added='\n'.join(suffix.values());lean=[]
for f in ['Chan/Defs/Base/Pen.lean','Chan/Defs/Dynamics/Divergence.lean']:
 a,b=[load(f,r) for r in (base,head)]
 # Strip full comment-only lines including their indentation and newline. Preserve other bytes, including blank lines.
 def strip(s):
  token=r'(?m)^[ \t]*--[^\n]*\n|"(?:\\.|[^"\\])*"|/-|--[^\n]*';res='';off=0
  while m:=re.search(token,s[off:]):
   start=off+m.start();end=off+m.end();t=m[0];res+=s[off:start];off=end
   if t.startswith('"'):res+=t
   if t=='/-':
    depth=1
    for e in re.finditer(r'/-|-/',s[end:]):
     depth+=1 if e[0]=='/-' else -1
     if not depth:off=end+e.end();break
    assert depth==0
  return res+s[off:]
 assert strip(a)==strip(b),f
 quotes=lambda s:[x for x in s.splitlines() if re.search(r'\[\d+:\d+\]',x)]
 assert quotes(a)==quotes(b)
 print(f,'非注释内容相同，引文行',len(quotes(b)))
 for line in git('diff','-U0',base,head,'--','formal_math/'+f).splitlines():
  if line.startswith('+') and not line.startswith('+++'):lean.append(line[1:])
all_added=added+'\n'+'\n'.join(lean)
fq=sorted(set(re.findall(r'(?<![A-Za-z0-9_])(?:ChanTest|ChanExplore|ChanDyn|Chan)(?:\.[a-zA-Z0-9_?]+)+',all_added)))
p('logs/fq.txt').write_text('\n'.join(fq)+'\n')
print('全名',len(fq))
