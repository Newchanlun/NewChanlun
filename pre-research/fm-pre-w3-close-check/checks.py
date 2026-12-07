from pathlib import Path
import re
mods = 'Chan.Proofs.OrderIntervals ChanTest.OrderIntervalsWitnesses Chan.Proofs.HistoryBasics Chan.Proofs.SymmetryBasics Chan.Proofs.SmallModelSegs Chan.Proofs.CutChainBasics Chan.Proofs.AltBasics ChanTest.Fm10bParity Chan.Proofs.DirectionReadersStructure'.split()
ns=['OrderIntervals','HistoryBasics','SymmetryBasics','CutChainBasics']
qual={}
for prefix, words in [
 ('Chan.Defs.Order','overlaps overlapsList hullInterval interInterval relPos RelPos RelPos.Holds Quantizer.mapBar Bar.lo Bar.hi'),
 ('Chan.Defs.Path','RevisionCount.measure FiniteImage.values PendingCandidates dualBar SmallModel.compress'),
 ('Chan.Defs.Alt','dualSeg dualAltSeq AltSeq.mapEmb'),
 ('Chan.Defs.Center','window? thirdAt'),
 ('','Fin List.cons Option.none'),
]:
    for x in words.split(): qual[x]=prefix+'.'+x if prefix else x
qual['values']=qual['FiniteImage.values']
qual.update({'m':None,'n':None,'k':None,'r':None,'h':None})
skip=set(mods)
head='\n'.join('import '+m for m in mods)+'\n\nset_option pp.universes true\nset_option pp.fullNames true\n\n'
alltext=head
for j in range(4):
    num=2590+j
    lines=[]
    for line in Path('c%d.md'%num).read_text().splitlines():
        base=ns[j]
        if j==3 and not re.match(r'^\| [123]\.',line): base='AltBasics'
        for token in re.findall(r'`([^`]+)`',line):
            if token in skip or token.startswith('dd7932'): continue
            token={'a :: bs':'List.cons','x.lo ≤ y.hi':'Bar.lo Bar.hi','k.Holds a b':'RelPos.Holds','⟨0, none⟩':'Option.none','r + 1':'r'}.get(token,token)
            if token=='Bar.lo Bar.hi':
                lines += [qual[t] for t in token.split()]
                continue
            t=token.split()[0]
            if t in qual:
                if qual[t]: lines.append(qual[t])
                continue
            if t.startswith(('Chan.','ChanTest.')): name=t
            else: name='Chan.Proofs.'+base+'.'+t
            if name=='Chan.Proofs.AltBasics.dir_flip_flip': continue
            lines.append(name)
    alltext+='-- #%d\n'%num+'\n'.join('#check @'+x for x in dict.fromkeys(lines))+'\n\n'
Path('PublicChecks.lean').write_text(alltext)
Path('PrivateProbe.lean').write_text('import Chan.Proofs.AltBasics\n#check @Chan.Proofs.AltBasics.dir_flip_flip\n')
