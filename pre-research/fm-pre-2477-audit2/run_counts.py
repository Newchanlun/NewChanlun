from pathlib import Path
import subprocess as s
f=Path('measure_2477.cpp').read_text()
# 保留作者的四条随机流与统计路径，另开计数器逐输入计最大深度和最早分歧层
f=f.replace('inline void processStage', '''int auditHist[11]{}; int auditFirst[11]{}; std::mutex auditLock;
thread_local int auditId=-1;
inline void processStage''')
f=f.replace('  if (towers[0].depth >= 1) {', '''  {
    std::lock_guard<std::mutex> guard(auditLock);
    int md=0, fd=100;
    for(int c=0;c<7;c++){md=std::max(md,towers[c].depth);int x=towers[0].firstDiffDepth(towers[c]);if(x>=0) fd=std::min(fd,x);}
    ++auditHist[md];
    if(fd<100){++auditFirst[fd];std::cout << "分歧输入 " << auditId << " 首层 " << fd << " 最大深度 " << md << "\\n";}
  }
  if (towers[0].depth >= 1) {''',1)
f=f.replace('processStage(base, partial[tid], true);','auditId=tid*25000+k; processStage(base, partial[tid], true);',1)
f=f.replace('processStage(sub, st, true);','auditId=start; processStage(sub, st, true);',1)
f=f.replace('  if (mode == "extra") {','''  if (mode == "audit") {
 auto report=[](){ for(int i=0;i<11;i++) std::cout<<"最大深度 "<<i<<" 条数 "<<auditHist[i]<<" 首分歧 "<<auditFirst[i]<<"\\n";};
 auto st=runRandomBatch(15,60,100000,2026120504ULL,4);printBatchReport("r60",st,0);report();
 std::fill_n(auditHist,11,0);std::fill_n(auditFirst,11,0);std::cout<<"BTC 后缀起点\\n";runBTCSuffixes("logs/btc-segs.txt");report();return 0;
 }
  if (mode == "extra") {''')
Path('build').mkdir(exist_ok=True)
Path('build/measure.cpp').write_text(f)
s.run(['c++','-O3','-std=c++17','build/measure.cpp','-o','build/measure'],check=True)
s.run(['nice','-n','10','build/measure','audit'],stdout=open('logs/counts.log','w'),check=True)
s.run(['nice','-n','10','build/measure','samples','logs/crosscheck_samples.txt'],check=True)
assert Path('logs/crosscheck_samples.txt').read_bytes()==Path('source_logs/crosscheck_samples.txt').read_bytes()
