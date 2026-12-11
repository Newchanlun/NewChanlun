from pathlib import Path
d=Path(__file__).resolve().parent
r=d.parent
src=r/'query-segment-center/verified/native/ChanLab'
dst=d/'imports/ChanLab'
for sub in ['','Proved','Proved/Fin']:
    cur=dst/sub; cur.mkdir(parents=True, exist_ok=True)
    for x in (src/sub).iterdir():
        if x.is_dir() and (Path(sub)/x.name).as_posix() in {'Proved','Proved/Fin'}:continue
        if not (cur/x.name).exists():(cur/x.name).symlink_to(x)
for x in (r/'fund-g11-price-exit/build/ChanLab/Proved/Fin').glob('FundFills.*'):
    if not (dst/'Proved/Fin'/x.name).exists():(dst/'Proved/Fin'/x.name).symlink_to(x)
