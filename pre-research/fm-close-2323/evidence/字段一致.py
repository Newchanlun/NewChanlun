from inventory import *
for label,d in [('R8',old),('主干',fm)]:
 records=yaml.safe_load((d/'formalization.yaml').read_text());rev=hist((d/'HISTORY.md').read_text())
 ids=[f'B-{i}' for i in range(1,47)]
 assert [x['id'] for x in records]==ids
 assert set(rev)=={x['id'] for x in records if x['history_revision'] is not None}
 diff=[x['id'] for x in records if x['history_revision']!=rev.get(x['id'])]
 norm=lambda t:(t or '').replace('`','').replace('**','')
 assert all(norm(x['history_revision'])==norm(rev.get(x['id'])) for x in records)
 print(label,'YAML 46，非空修订 35 对 HISTORY 35；去代码与粗体标记一致 35；原始字符差',len(diff),','.join(diff))
assert all(o['literal_lean_defs']==x['literal_lean_defs'] for o,x in zip(b,a))
print('两版 literal_lean_defs 按组同序，127 项')
