from pathlib import Path
import subprocess,json
src=Path('../fm-pre-2500-design/scripts/check_invariants_2500.cpp.txt').read_text()
src=src.replace('numThreads = 4','numThreads = 1').replace('perThread = 25000','perThread = 1').replace('      evaluate(stOld, stNew, R_C9, c9[tid]);','''      std::cout<<"P ";for(auto x:ps)std::cout<<x<<" ";std::cout<<"\\n";
      for(const auto& row:runOld(stOld,R_C9).rawCuts){std::cout<<"C ";for(auto x:row)std::cout<<x<<" ";std::cout<<"\\n";}
      evaluate(stOld, stNew, R_C9, c9[tid]);''')
Path('build/sample-first.cpp').write_text(src)
subprocess.run(['c++','-O2','-std=c++17','build/sample-first.cpp','-o','build/sample-first'],check=True)
lines=subprocess.check_output(['build/sample-first'],text=True).splitlines()
Path('logs/first-cpp.txt').write_text('\n'.join(lines)+'\n')
ps=list(map(int,lines[0].split()[1:])); cr=[list(map(int,l.split()[1:])) for l in lines if l.startswith('C ')]
market=[list(map(int,l.split())) for l in Path('../fm-pre-2493-dual-audit/logs/btc-segs.txt').read_text().splitlines()]
cases=[('random',[(a,b,min(a,b),max(a,b),1 if a<b else -1) for a,b in zip(ps,ps[1:])],cr),('btc',market,[[0,4,15,24,31,38,48,57,61,70,79,87,94,103,110,119],[0,79,103]])]
for mode in ('base','candidate'):
 text='''import Chan.Proofs.CanonicalTowerExistence
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
set_option maxRecDepth 12000
def probe (xs : List (Seg Nat)) (rows : List (List Nat)) : IO Unit := do
 let r : BlockRule.{0} := carryNineRule CarryNineParams.default
 let some (levels,top) := realize .firstSegment ⟨xs,List.range (xs.length+1)⟩ rows | throw (IO.userError "层还原失败")
 IO.println s!"cuts={rows} canonical={(levels.zipIdx.all (fun e => DeterministicBlocks r e.2 e.1.1.items e.1.2)) && (r.ends levels.length top.items [] 0).isEmpty}"
 for s in levels.map Prod.fst ++ [top] do
  let ys := s.items
  IO.println s!"seeds={(List.range ys.length).map (Center.CanSeedCenter ys)}"
  let mut cnt := 0
  for i in List.range ys.length do
   for j in List.range (ys.length+1) do
    if let some z := Center.window? ys i j then
     cnt := cnt+1
     IO.println s!"w={i},{j},{z.core.lo},{z.core.hi},{z.zone.hull.lo},{z.zone.hull.hi},{z.zZone.hull.lo},{z.zZone.hull.hi}"
  IO.println s!"windows={cnt}"
'''
 for k,tuples,rows in cases:
  seq=[]
  for i,(e,x,l,h,d) in enumerate(tuples):
   fst,last=(i,i+1) if k=='random' else (4*i,4*i+3)
   fs=[('.up' if d==1 else '.down'),f'⟨{l},{h},by decide⟩',f'⟨{fst},{last},by decide⟩']
   if mode=='candidate':fs.extend([str(e),str(x),'by decide','by decide'])
   seq.append('⟨'+','.join(fs)+'⟩')
  text+=f'def {k}Rows : List (Seg Nat) := [\n'+',\n'.join(seq)+']\n'
  text+=f'#eval probe {k}Rows {rows}\n'
 p=Path('scripts')/f'Sample{mode.capitalize()}.lean';p.write_text(text)
 with open(f'logs/lean-sample-{mode}.txt','w') as f:subprocess.run(['scripts/lean.sh',mode,'-D','warningAsError=true',str(p.resolve())],stdout=f,stderr=f,check=True)
a=Path('logs/lean-sample-base.txt').read_text();b=Path('logs/lean-sample-candidate.txt').read_text();assert a==b
print('逐项相同，包括全部成功窗与价格值');print('\n'.join(l for l in a.splitlines() if l.startswith(('cuts=','windows='))))
