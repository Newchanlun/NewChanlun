from pathlib import Path
import subprocess,re,shutil
root=Path(__file__).resolve().parents[1]
import sys
which=sys.argv[1]
if which=='D':
 text=(root/'checks/enum_2476.cpp.txt').read_text()
 # 保留原计数器，另行逐块计数；单线程避免与其他 Lean 任务争用。
 text=text.replace('struct TowerOut {','static unsigned long long blocks, failBlocks, doubleSeq;\nstruct TowerOut {')
 tgt='if (kind == 2 && !out.hasPath2)'
 text=text.replace(tgt,'if (kind == 2) { ++blocks; if (!a.hasConstructiveSubwindow(i,j)) ++failBlocks; if(out.hasPath2) ++doubleSeq; }\n      '+tgt)
 text=text.replace('runEnum(vmax, len, doD, st, 2);','blocks=failBlocks=doubleSeq=0; runEnum(vmax, len, doD, st, 1); lf << "逐块 " << vmax << " " << len << " " << blocks << " " << failBlocks << " " << doubleSeq << "\\n";')
 text=text.replace('{4,9,true}, {4,10,true}, {5,7,true}, {5,8,true}','{4,9,true}, {5,7,true}, {5,8,true}, {4,14,true}')
 text=text.replace('searchL1PairWitnesses(globalBestL1, 6);','')
else:
 text=(root/'checks/enum_2476_g.cpp.txt').read_text()
 text=re.sub(r'(int main\(\).*?vector<pair<int,int>> runs = )\{.*?\};',r'\1{{5,8},{4,10},{5,13},{4,14}};',text,flags=re.S)
 text=text.replace('runGEnum(vmax, len, st, 2);','runGEnum(vmax, len, st, 1);')
out=root/'build'/which;out.mkdir(exist_ok=True);cpp=out/'count.cpp';cpp.write_text(text)
subprocess.run(['clang++','-std=c++17','-O3',str(cpp),'-o',str(out/'count')],check=True)
cmd=[str(out/'count')]+(['--quick',str(root/'logs/D.log'),str(out/'samples.txt')] if which=='D' else [])
subprocess.run(cmd,cwd=out,check=True)
if which=='G':shutil.copy(out/'ENUM_2476_G.log',root/'logs/G.log')
