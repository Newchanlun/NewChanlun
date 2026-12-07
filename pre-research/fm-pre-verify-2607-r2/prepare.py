from pathlib import Path
t=Path(__file__).resolve().parent
old=t.parent/'fm-pre-verify-2607-r1'
for name in ['audit.py','scan.py','precheck.sh','target.sh','close.sh']:
    src=(old/name).read_text().replace('2607-r1','2607-r2').replace('703d9e2c18c6b604016e41f6fcc149f0f4abe38e','dacdab9ead1f96e4abd55bf39a8cc9207fd17d37').replace('31444e8cde4f5d4ffff422545ee134df4a89469e','755fbafe43e82031caa164f4163eb4f317a0e4e2')
    if name=='audit.py':
        src=src[:src.index('print("引文包根提交"')]+src[src.index('f=blob(h,p)'):]
    if name=='target.sh':
        src=src.replace('--ro-bind "$t/Names.lean" /Names.lean ','')
        src=src[:src.index('bwrap "${args[@]}" lake env lean')]
    (t/name).write_text(src)
