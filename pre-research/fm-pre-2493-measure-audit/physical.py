from pathlib import Path
s=Path('tmp_work/engine.inc').read_text().replace('inline bool passGate(', 'static const Stage* context=nullptr;\ninline bool passGate(')
s=s.replace('if (gate != 3 &&', 'if(gate==4) return xs[i].dir*(context->realEnd[j-1]-context->realStart[i])>=0;\n  if (gate != 3 &&')
Path('tmp_work/phys.inc').write_text(s)
s=Path('sensitivity.cpp').read_text().replace('"tmp_work/engine.inc"', '"phys.inc"')
s=s.replace('Cache sc; sc.init','context=&cur; Cache sc; sc.init')
s=s.replace('Result r;\n for', 'Result r;Stage origin=cur;\n for')
s=s.replace('if(policy && start!=end)', 'if(policy==3){start=origin.realStart[up.raw[k]];end=origin.realEnd[up.raw[k+1]-1];}\n    if(policy && start!=end)')
s=s.replace('Sum sum[9]', 'Sum sum[12]').replace('3,3,0,0};for(int v=0;v<8;v++)','3,3,0,0,4,4,0};for(int v=0;v<11;v++)').replace('v==7?2:0','v==7?2:v==10?3:0')
s=s.replace('sum[v+1].put(go(st,gs[v],v%2==0,v==6?1:v==7?2:v==10?3:0),base);','''{
 auto test=go(st,gs[v],v%2==0,v==6?1:v==7?2:v==10?3:0);
 if(v==10){auto dual=go(st,0,false,1); if(test.cuts!=dual.cuts || test.alt!=dual.alt || test.allrev!=dual.allrev) std::abort();}
 sum[v+1].put(test,base);}''')
s=s.replace('"localnet"}','"localnet","trueRevF","trueRevV","sourceLookup"}').replace('for(int i=0;i<9;i++)','for(int i=9;i<12;i++)').replace('for(int i=0;i<3;i++)batch','for(int i=0;i<1;i++)batch')
Path('tmp_work/phys.cpp').write_text(s)
