from gen import D, W, pack, fin
import shutil
out=W/'.review-local'
out.mkdir(exist_ok=True)
for k in ('settle.py','tidy_helpers.py','Universe.lean','Universe.log','findings-initial.dat'):
 if (D/k).exists():shutil.move(str(D/k),out/k)
retain={n+'.lean' for v in fin.values() for n in v}|{'SHA256SUMS'}
(pack/'SHA256SUMS').rename(pack/'SHA256SUMS.txt')
retain.add('SHA256SUMS.txt')
for f in pack.iterdir():
 if f.name not in retain:shutil.move(str(f),out/f.name)
p=D/'provenance.md'
s=p.read_text().replace('下一版应写明与冻结件只有文档差异，并更新受影响的行数、哈希与字节一致性说明，保留旧冻结原件。','便不能再与指定旧件逐字节相同。下一轮须明确接受只改文档的例外，或绑定新的勘误冻结件；保留旧件并据实更新受影响的行数、哈希和正文说明。')
p.write_text(s)

