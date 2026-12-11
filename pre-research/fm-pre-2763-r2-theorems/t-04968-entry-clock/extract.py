"""Serialize exact stage change groups for native M16 readout; no geometry/strength prefilter."""
from clocks import root, rows, matches
import json
def extract(strict=True):
    groups=[]
    for n,q,(u,m,bs,zs,lp,up,um,uz,ls) in rows(strict,stop=2008):
        if n>2008 or len(u)<7 or not matches(u[:7],5,'net'):continue
        if groups and groups[-1]['steps']==ls and groups[-1]['marks']==m and groups[-1]['centers']==zs:
            groups[-1]['ns'].append(n)
        else:groups.append(dict(steps=ls,marks=m,centers=zs,ns=[n]))
    return groups
if __name__=='__main__':
    for g in extract(): print(json.dumps(g,separators=(',',':')))
