"""从主检出只读查询真实远端。若前进，在本次独立检出内取得新对象并逐提交列路径。"""
import subprocess as sp
from datetime import datetime,timezone
head='dacdab9ead1f96e4abd55bf39a8cc9207fd17d37'
main='/Users/silencehan/Projects/NewChanlun'
def git(repo,*args):
    return sp.check_output(['git','-C',repo,*args]).decode().strip()
ref=git(main,'ls-remote','origin','refs/heads/main').split()[0]
print(datetime.now(timezone.utc).isoformat(timespec='seconds'))
print('本地 origin/main',git(main,'rev-parse','origin/main'))
print('远端 refs/heads/main',ref,'冻结对象',head)
if ref==head:
    print('后续提交 0；新增路径 0；未触及冻结对象。')
else:
    remote=git(main,'remote','get-url','origin')
    sp.run(['git','-C','checkout','fetch','-q','--no-tags',remote,ref],check=True)
    sp.run(['git','-C','checkout','merge-base','--is-ancestor',head,ref],check=True)
    for c in git('checkout','rev-list','--reverse','--first-parent',f'{head}..{ref}').splitlines():
        print(c,git('checkout','show','-s','--format=%s',c))
        names=git('checkout','-c','core.quotepath=false','diff','--no-renames','--name-only',c+'^1',c).splitlines()
        frozen=lambda p:p in ['formal_math/statement-lock.json','formal_math/formalization.yaml','formal_math/HISTORY.md'] or p.startswith(('formal_math/Chan/Defs/','formal_math/Chan/Hypotheses/','formal_math/Chan/Audit/Literal/'))
        for p in names:print('触及冻结对象' if frozen(p) else '不触及',p)
