from pathlib import Path
header='import SeqCheck\nimport AllMaps\nopen FM\n'
s=header
for k in range(1,5):
 for full in ([False,True] if k==2 else [False]):
  abc=f'(fun d => segs {k} d {str(full).lower()})'
  for n in range(5):
   arg=f'(alts {abc} {n})'
   label=f'{k}{"全" if full else "几何"}{n}'
   s+=f'#eval emit "{label}" (seqCheck {arg})\n'
   for l in range(k,5):
    s+=f'#eval emit "{label}换{l}" (mapSeq {arg} fs{k}{l})\n'
Path('RunSeqs.lean').write_text(s)
s=header
for n in range(5):
 s+=f'#eval emit "逐位跨度{n}" (changeSpans {n} (dirs.flatMap fun d => segs 4 d false))\n'
Path('RunSpans.lean').write_text(s)

