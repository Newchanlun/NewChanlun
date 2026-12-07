from pathlib import Path
s=Path('hunt.c.txt').read_text()
s=s.replace('static int rewound;', 'static long changedEdges, freshRewind; static int rewound;')
s=s.replace('if((up?b[i].ha:b[i].la)-(up?b[c].la:b[c].ha)<1+r.r)continue;', 'int separated=(up?b[i].ha:b[i].la)-(up?b[c].la:b[c].ha)>=1+r.r;')
s=s.replace('edge[k][j]=yes;', 'if(yes && separated != (i-c>=1+r.r))changedEdges++; edge[k][j]=yes && separated;')
s=s.replace('roll+=rewound;', 'if(all>0 && cent[all-1]==k-2)freshRewind+=rewound;roll+=rewound;')
s=s.replace('for(int r=0;r<8;r++)printf("规则','printf("末根新增分型且折栈回溯 %ld；几何合格边的跨度判别与中心替代值不同 %ld\\n",freshRewind,changedEdges);for(int r=0;r<8;r++)printf("规则')
Path('build/metrics.c').write_text(s)

