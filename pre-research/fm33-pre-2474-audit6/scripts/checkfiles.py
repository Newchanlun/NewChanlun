from pathlib import Path
import io,subprocess as sp,tarfile,re
repo='/Users/silencehan/Projects/NewChanlun'; tag='0e3f7ebcc228008d3c5a83478e91869aad74fb2b'; S=Path('../fm33-pre-2474-step6')
raw=sp.check_output(['git','-C',repo,'archive',tag,'formal_math'])
n=r=0; bad=[]
with tarfile.open(fileobj=io.BytesIO(raw)) as t:
 for e in t:
  if not e.isfile(): continue
  path=Path(e.name); rel=path.relative_to('formal_math'); data=t.extractfile(e).read(); opts=[S/'baseline'/path,S/'build/baseline_extra'/rel]; files=[f for f in opts if f.is_file()]
  if len(files)!=1 or files[0].read_bytes()!=data: bad.append(str(path))
  n+=1
  f=S/'research'/rel
  if f.is_file():
   r+=1
   if f.read_bytes()!=data:bad.append(str(f))
print('基线',n,'研究目录同名主干文件',r,'不同或缺失',bad)
for f in sorted((S/'research/ChanExplore').glob('SegLand*.lean'))+[S/'research/ChanTest/Step6Verify.lean',S/'drafts/Segment.patched.lean',S/'drafts/Patched26.lean',S/'drafts/Step6EnumFull.lean',S/'drafts/Step6Random.lean']:
 hits=[(i,m[0]) for i,l in enumerate(f.read_text().splitlines(),1) for m in re.finditer(r'\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by|extern|partial|opaque)\b',l)]
 print(f.name,hits)
