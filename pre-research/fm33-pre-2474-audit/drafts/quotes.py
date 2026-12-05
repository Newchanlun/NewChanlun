from pathlib import Path
nums={67:[18,20,22,24,28,38,46,170,196],71:[26,28,30,32,38,40,42,44],78:[42,52,54,58,60],79:[58,60,62,64],81:[14,16,18,20,22,24,26]}
o=['# 固定提交逐字引文及归属','','底本为 d30836a667445adfa75ea4193db4a38af032f03f 的 docs/chanlun/text/blog/。以下按原行号提取；067:20、28 仅取娇注以前的正文，078:42 仅取作者括注以前。']
for n,ids in nums.items():
 lines=Path(f'sources/{n:03}.txt').read_text().splitlines()
 boundary=next(i for i,s in enumerate(lines,1) if '↑正文' in s)
 o+=['',f'## 第{n}课，正文界 {boundary}']
 for i in ids:
  s=lines[i-1]
  if n==67 and i in [20,28]: s=s.split('（娇')[0]
  if n==78 and i==42: s=s.split('（')[0]
  assert not s.startswith(('（注','(注','（娇','(娇')) and '娇注' not in s
  role='界后答疑' if i>boundary else '作者正文'
  if n==81 and i in [16,18,20]: role='正文所引网友回帖' if i==20 else '正文所引回帖的图'
  o+=['',f'{n:03}:{i}，{role}','',f'> {s}']
Path('sources/引文.md').write_text('\n'.join(o)+'\n')
