from pathlib import Path
from urllib.parse import quote
from concurrent.futures import ThreadPoolExecutor
import subprocess
REF='405fb24662acd41e689149b9f3dd318ab6b2e6e9'
root=Path('build/fixed')
def fetch(rel):
    data=subprocess.check_output(['gh','api','repos/Newchanlun/NewChanlun/contents/'+quote(rel)+'?ref='+REF,'-H','Accept: application/vnd.github.raw'])
    target=root/rel
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_bytes(data)
    if rel.startswith('formal_math/'):
        ok=data==Path('src',rel.removeprefix('formal_math/')).read_bytes()
        if not ok: raise RuntimeError(rel+' 不同')
        return rel+' 相同'
    return rel+' 已读回'
def main():
    files=['formal_math/'+str(p.relative_to('src')) for p in sorted(Path('src').rglob('*')) if p.is_file()]
    files+=['.chanlun/definitions/'+n+'.md' for n in ['zhongshu','fenjie']]
    files+=['rust/src/theta_v0/classifier/'+n+'.rs' for n in ['operation','recursive_tower','center']]
    files+=['docs/chanlun/text/blog/'+f'{n:03d}-第{n}课.md' for n in [17,18,20,22,33,49]]
    with ThreadPoolExecutor(max_workers=3) as pool:
        for line in pool.map(fetch,files): print(line,flush=True)
if __name__=='__main__':main()
