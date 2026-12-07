from ledger import *
for s,t in pairs:
 if t['f'] not in target:continue
 a,b=words(s['text']),words(t['text']);ops=difflib.SequenceMatcher(None,a,b,autojunk=False)
 diffs=[' '.join(a[i:j])+' → '+' '.join(b[k:l]) for op,i,j,k,l in ops.get_opcodes() if op!='equal']
 if diffs:print(s['q'],':', ' | '.join(dict.fromkeys(diffs)))
