from pathlib import Path
t=Path(__file__).resolve().parent
old=t.parent/'fm-pre-verify-2607-r2'
for name in ('gate.sh','serial.py','scan.py','precheck.sh','close.sh'):
    s=(old/name).read_text().replace('2607-r2','2607-r3').replace('dacdab9ead1f96e4abd55bf39a8cc9207fd17d37','a12c0e897f0361073503f9b34d051be8c5631173').replace('755fbafe43e82031caa164f4163eb4f317a0e4e2','42fba2571d54e66ead584f25156190d3bea9fcdc')
    (t/name).write_text(s)
