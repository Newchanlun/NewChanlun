"""逐行核对实际表，包括非规范键、重复键及短表缺键。"""
import json
from pathlib import Path
d=Path(__file__).parent
root=Path('/var/tmp/fm-pre-2634-verify-2640')
counts=json.loads((d/'counts.json').read_text())
vocab=json.loads((d/'vocab.json').read_text())
for n in range(1,9):
    known=set()
    short={tuple(k) for k in json.loads((d/f'keys-{n}.json').read_text())} if n<=5 else None
    with (root/f'table-{n}.jsonl').open() as f:
        header=json.loads(next(f))
        assert header['evidence']=='启发式' and header['row_count']==counts[n-1]
        assert [{k:v for k,v in c.items() if k!='backed'} for c in header['columns']]==vocab
        assert all(c['backed']==bool(c['backed_by']) for c in header['columns'])
        if n==1: (root/'evidence/table-header.json').write_text(json.dumps(header,ensure_ascii=False,indent=2))
        rows=0
        for line in f:
            row=json.loads(line)
            a=tuple(row['key'])
            assert len(a)==n+1 and set(a)==set(range(max(a)+1))
            signs=[(u>v)-(u<v) for u,v in zip(a,a[1:])]
            assert 0 not in signs and all(d!=s for d,s in zip(signs,signs[1:]))
            assert row['dir0']==('up' if signs[0]<0 else 'down')
            assert a not in known
            known.add(a)
            rows+=1
        assert rows==len(known)==counts[n-1]
        if short is not None: assert known==short
        print(f'{n} 段：{rows} 行，{len(known)} 个不同规范键；'+('全键集合相等；' if short else '')+header['evidence'])
