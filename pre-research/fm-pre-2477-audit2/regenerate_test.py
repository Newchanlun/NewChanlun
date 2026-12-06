from pathlib import Path
import tempfile, shutil
import generate_crosscheck as g
base=Path.cwd()
with tempfile.TemporaryDirectory(dir=base/'tmp_work') as tmp:
    dest=Path(tmp)
    (dest/'logs').mkdir()
    for n in ['crosscheck_samples.txt','btc-segs.txt']:
        shutil.copyfile(base/'logs'/n,dest/'logs'/n)
    rel=Path('formal_math/ChanExplore/Step2477/CrossCheck.lean')
    (dest/rel.parent).mkdir(parents=True)
    g.BASE=dest
    g.main()
    assert (dest/rel).read_bytes()==(base/rel).read_bytes()
    print('重导的 38 条样本和 BTC 段表生成的 Lean 文件与受审源逐字节相同')
