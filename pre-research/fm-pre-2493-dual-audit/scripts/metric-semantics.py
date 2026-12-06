from pathlib import Path
s=Path('scripts/measure_dual.cpp').read_text()
s=s.replace('  Agg c9[numThreads], nc[numThreads];','  Agg c9[numThreads], nc[numThreads];\n  int counts[4][2][7] = {};')
for k,r in enumerate(['c9','nc']):
 tag=f'        {r}[tid].add(tc, td, df);'
 s=s.replace(tag,tag+'''
        {
         auto &cnt=counts[tid][RK];
         std::vector<int> empty;
         const auto &a=tc.rawCuts.size()>1 ? tc.rawCuts[1] : empty;
         const auto &b=td.rawCuts.size()>1 ? td.rawCuts[1] : empty;
         cnt[0] += a!=b;
         cnt[1] += df.towerCutsDiffer && a==b;
         bool anyEnd=false, flagOnly=false;
         if(df.hasL1 && df.l1HasSeed){
          Cache cc,dd;
          cc.init(tc.stages[1].items,tc.stages[1].n);
          dd.init(td.stages[1].items,td.stages[1].n);
          int i=cc.firstSeedFrom(0);
          int e=cc.firstOnlineBreakOrExpand(i,false), f=dd.firstOnlineBreakOrExpand(i,false);
          anyEnd=(e<0?-1:e/2)!=(f<0?-1:f/2);
          flagOnly=!anyEnd && e!=f;
         }
         cnt[2]+=anyEnd;
         cnt[3]+=flagOnly;
         cnt[4]+=df.destroyedAnyWin || anyEnd;
         cnt[5]+=df.thirdDepAnyWin || anyEnd;
         cnt[6]+=df.destroyedAnyWin || df.onlineFalse;
        }
'''.replace('RK',str(k)))
s=s.replace('  Agg totC9, totNC;','''  for(int r=0;r<2;r++){std::cout << "口径(" << r << "):";for(int j=0;j<7;j++){int q=0;for(int i=0;i<numThreads;i++)q+=counts[i][r][j];std::cout<<" "<<q;} std::cout<<"\\n";}
  Agg totC9, totNC;''')
Path('build/metric-semantics.cpp').write_text(s)
