from pathlib import Path
import re, collections, os, subprocess
root=Path.cwd(); fm=root/'checkout/formal_math'
ps=sorted(fm.glob('**/PenInvariants*.lean'))
fq=lambda p:'.'.join(p.relative_to(fm).with_suffix('').parts)
cmds=['import '+fq(p) for p in ps]
srcs={p:p.read_text() for p in ps}
decl={fq(p)+'.'+m[2]:m[1] for p,s in srcs.items() for m in re.finditer(r'^(theorem|def|abbrev|structure) ([\w\'?]+)',s,re.M)}
docs=[(p,s.count('\n',0,m.start())+1,m[0]) for p,s in srcs.items() for m in re.finditer(r'/(?:--|-!)[\s\S]*?\-/',s)]
refs=collections.Counter(tok for p,l,doc in docs for code in re.findall(r'`([^`]+)`',doc) for tok in re.findall(r'\b(?:Chan|ChanTest)(?:\.[\w\'?]+)+',code))
modules={n for n in refs if (fm/('/'.join(n.split('.'))+'.lean')).exists()}
print('全限定引用',len(refs),sum(refs.values()),'模块',len(modules),'声明',len(set(refs)-modules))
cmds.extend('import '+n for n in sorted(modules))
cmds.extend('#check @'+n for n in sorted(set(refs)-modules))
cmds+=['set_option pp.fullNames true','#print axioms '+n] if False else ['set_option pp.fullNames true']
cmds.extend('#print axioms '+n for n,k in decl.items() if k=='theorem')
for name in sorted(decl):
 if name.split('.')[-1].startswith(('r5_','item','inv1_','inv2_','inv_p','tu12_')):cmds.append('#check @'+name)
# 用盘点 4.2 原式为前提和目标分别验四次
cmds+=['open Chan.Defs.Base','section','universe u','variable {P : Type u} [LinearOrder P] (r : PenRule) (bars : List (MergedBar P)) (tie : PenTiePolicy)']
claim="""let allPivots := scanLocalFractals bars
    let edge := fun a b => decide (ValidPenPair r bars a b)
    let init := ((allPivots.foldl (penPivots.stepPivots edge) []).head?.map (fun c => (c.first.1 :: c.first.2).reverse)).getD []
    let out := penPivots.saturatePivots tie edge allPivots (2 * allPivots.length ^ 2 + 1) init
    penPivots.penRepair tie edge allPivots none out = none"""
for n in [x for x in decl if '.r5_' in x]:
 p=next(p for p in ps if n.startswith(fq(p)+'.'))
 text=srcs[p]; sig=text.split('theorem '+n.rsplit('.',1)[1],1)[1].split('.preferEarlier) :',1)[1].split(' = none :=',1)[0].strip()+' = none'
 cmds+=['example :\n    '+claim+' := by exact '+n+' r bars tie',
        'example (h :\n    '+claim+') :\n    '+sig+' := by exact h']
cmds+=['end','open ChanTest.PenInvariantsWitnesses','def topN (p : Nat) := (scanLocalFractals (mkPointBars [0,p,0])).head!',
       'def botF := (scanLocalFractals (mkPointBars [2,0,2])).head!',
       'def fr (x : LocalFractal Nat) : PenPivotCluster Nat := ⟨(x, []), []⟩',
       'example : penPivots.betterExtreme (topN 9) (topN 8) = true ∧ penPivots.betterExtreme (topN 9) (topN 9) = false ∧ penPivots.betterExtreme (topN 9) (topN 8) = true := by decide',
       'example : penPivots.rewindPivots (fun _ _ => false) (topN 9) [fr botF, fr (topN 8)] = none := by decide',
       'example : (exSaw7.length,exSaw13.length,exClimb14.length,exClimb24.length) = (7,13,14,24) := by decide']
# 从具体分型括号匹配，不依赖 Inhabited
cmds=[c.replace("(scanLocalFractals (mkPointBars [0,p,0])).head!", "(scanLocalFractals (mkPointBars [0,p+1,0])).head (by simp [mkPointBars, scanLocalFractals, scanFractalsFrom, classifyTriple, Chan.Defs.Order.Bar.strictUp, Chan.Defs.Order.Bar.strictDown, MergedBar.singleton])").replace("(scanLocalFractals (mkPointBars [2,0,2])).head!", "(scanLocalFractals (mkPointBars [2,0,2])).head (by decide)") for c in cmds]
# 具体顶的产生改用定值，内核直接计算非空
a=next(i for i,v in enumerate(cmds) if v.startswith('def topN'))
cmds[a:a+1]=['def top8 := (scanLocalFractals (mkPointBars [0,8,0])).head (by decide)','def top9 := (scanLocalFractals (mkPointBars [0,9,0])).head (by decide)']
cmds=[x.replace('(topN 9)','top9').replace('(topN 8)','top8') for x in cmds]
cmds += ['example : Chan.Proofs.PenInvariantsPolarity.StackPolInv .top [fr botF, fr top8] := by\n  refine ⟨by decide, ?_, by decide, by decide⟩\n  intro c hc m hm\n  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc\n  rcases hc with rfl | rfl <;> simp [fr] at hm <;> subst m <;> decide',
         'example : (repairTrace oldPenRule exSaw7 .preferLater).map (List.map (List.map LocalFractal.center)) = some [[1],[3],[5]] := by decide']
cmds += ['def fsG := scanLocalFractals r10GoodBars',"def vTop := fsG[1]'(by decide)","def xBot := fsG[2]'(by decide)",'def foreignTop := (scanLocalFractals (mkPointBars [0,0,0,0,0,0,0,99,0])).head (by decide)',
         'example : ValidPenPair newPenRule r10GoodBars vTop xBot ∧ vTop.first < foreignTop.first ∧ foreignTop.first < xBot.first ∧ foreignTop.kind = vTop.kind ∧ penPivots.betterExtreme foreignTop vTop = true := by decide',
         'example : ¬ ∃ m : Nat, 5 < m ∧ m ≤ 5 + 0 := by omega']
env=dict(os.environ,LEAN_PATH=':'.join(map(str,[root/'local-build',*Path('/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages').glob('*/.lake/build/lib/lean')])))
def run(name,cmds):
 f=root/(name+'.lean');f.write_text('\n'.join(cmds)+'\n')
 proc=subprocess.run([Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean',str(f)],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 (root/(name+'.log')).write_text(proc.stdout)
 return proc
proc=run('内核核验',cmds)
out=proc.stdout
axs={name:tuple(s.strip() for s in ax.split(',')) for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out,re.S)}
assert set(axs)=={n for n in decl if decl[n]=='theorem'}, set(axs)^set(decl)
print('声明',collections.Counter(decl.values()),'公理',collections.Counter(axs.values()),'退出',proc.returncode)
for line in out.splitlines():
 if 'error:' in line:print(line)
