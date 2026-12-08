from pathlib import Path
import re,json
D=Path(__file__).resolve().parent
records=[json.loads(s) for s in (D/'models.jsonl').read_text().splitlines()]
assert len(records)==73
out=['import Chan.Proofs.InterfaceLaws','open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path Chan.Proofs.InterfaceLaws','namespace Recheck','set_option maxRecDepth 8192','set_option maxHeartbeats 500000', '''
def evens {α : Type _} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t
''']
def parse(sig):
 parts=[]
 sig=sig.strip()
 while sig and sig[0] in '({':
  level=0
  for ind,c in enumerate(sig):
   if c in '({':level+=1
   elif c in ')}':level-=1
   if level==0:break
  names,typ=sig[1:ind].split(':',1)
  parts.extend((n,typ.strip()) for n in names.split())
  sig=sig[ind+1:].strip()
 assert sig.startswith(':'),sig
 return parts,sig[1:].strip()
sigs={name:parse(sig) for name,sig in re.findall(r'^theorem (\S+)\s+(.*?):= by\s+sorry',(D/'Fm20Stmts.lean').read_text(),re.M|re.S)}
ps={};sp={}
for r in records:
 ps[r['名']]=r['实例']
 if r['撤前提']:sp[r['名']]={a:b[1] for a,b in r['撤前提'].items()}
for name,obj in [('positives',ps),('separations',sp)]:
 (D/(name+'.json')).write_text(json.dumps(obj,ensure_ascii=False,indent=1)+'\n')
fold='fun a b => a.dir ≠ b.dir'
for rev in [False,True]:
 out+=['namespace '+('反序' if rev else '正序')]
 P='OrderDual (Fin 4)' if rev else 'Fin 4'
 out+=['abbrev Pr := '+P]
 if rev:out.append('local instance (n : Nat) : OfNat Pr n := ⟨OrderDual.toDual (OfNat.ofNat n : Fin 4)⟩')
 for ff,expr in [('嵌一','x.val + 1'),('嵌二','2 * x.val')]:
  if rev:expr='x.val + 3' if ff=='嵌一' else '1 + 2*x.val'
  q='OrderDual (Fin 8)' if rev else 'Fin 8'
  out += [f'def {ff} : OrderEmb Pr ({q}) := ⟨fun x => (⟨{expr}, by have := x.isLt; omega⟩ : Fin 8), by decide +kernel⟩']
 seen={}
 blocks=[]
 def seg(v):
  v=tuple(v)
  if v in seen:return seen[v]
  di,l,h,a,b,i,j=v
  def price(p):return str(3-p if rev else p)
  nm='段'+str(len(seen))
  seen[v]=nm
  out.append(f'def {nm} : Seg Pr := ⟨.{("up" if di else "down")}, ⟨{price(l)}, {price(h)}, by decide⟩, ⟨{i}, {j}, by decide⟩, {price(a)}, {price(b)}, by decide, by decide⟩')
  return nm
 for r in records:
  n,name=r['编号'],r['名']
  for case,m in [('原',r['实例'])]+[(a,b[1]) for a,b in r['撤前提'].items()]:
   for f in (['嵌一','嵌二'] if 'F' in r['域'] and case=='原' else ['嵌一']):
    blocks.append('namespace 检'+str(n)+case+f)
    vv=blocks.append
    def sl(v):return '['+', '.join(map(seg,v))+']'
    for tag,var in [('Z','z'),('Y',"z'")]:
     if tag in m:
      a,b,c,*t=m[tag]
      vv(f'def {var} : Center Pr := ⟨{m[tag+"起"]}, {seg(a)}, {seg(b)}, {seg(c)}, {sl(t)}, by decide +kernel, by decide +kernel⟩')
    if 'X' in m:vv('def xs : List (Seg Pr) := '+sl(m['X']))
    if 'B' in m:
     bl,bh=m['B'];vv(f'def b : Bar Pr := ⟨{3-bl if rev else bl}, {3-bh if rev else bh}, by decide⟩')
    if 'd' in m:vv('def d : Dir := .'+('up' if m['d'] else 'down'))
    for key,mn in [('k','k'),('K',"k'"),('i','i'),('j','j')]:
     if key in m:vv(f'def {mn} : Nat := {m[key]}')
    for key,mn in [('S',('l₁' if n==39 else ('leave' if 'V' in m else 's'))),('U','l₂'),('V','back')]:
     if key in m:vv(f'def {mn} : Seg Pr := '+seg(m[key]))
    bs,target=sigs[name]
    if any(vn=='f' for vn,_ in bs):vv('abbrev f := '+f)
    pairs=[(a,t) for a,t in bs if a.startswith('h')]
    if any(typ=='AltSeq P' for _,typ in bs):
     target=target.replace('s.items','xs');pairs=[(a,t.replace('s.items','xs')) for a,t in pairs]
     pairs.insert(0,('alternating','xs.IsChain (fun a b => a.dir ≠ b.dir)'))
    for a,t in pairs:
     removed=(case=='交替' and (a=='alternating' or n==17) or case=='窗口' and a=='h' or case=='原窗' and a=='h' or case=='后窗' and a=="h'")
     vv('example : '+('¬ ('+t+')' if removed else t)+' := by decide +kernel')
    if n in [21,22]:
     k=m['k'];assert k+1<len(m['X'])
     p='up' if n==21 else 'down'
     a,b=map(seg,m['X'][k:k+2])
     vv(f'example : z.thirdShapeAt .{p} xs k = true := by decide +kernel')
     target=target.split('↔',1)[1].replace('∃ leave back,','(')+')'
     target=re.sub(r'\bleave\b',a,target);target=re.sub(r'\bback\b',b,target)
    if n==26:target='(List.range k).all (fun j => !z.thirdShapeAt d xs j) = true'
    if n==36:target='z.destroyed xs = ([Dir.up, .down].any fun d => (List.range xs.length).any (z.thirdAt d xs))'
    if n==56:target='(List.range xs.length).any (fun k => match xs[k+1]? with | none => false | some back => decide ((k+1 = z.stop ∨ k = z.stop) ∧ (z.leavesUp back ∨ z.leavesDown back))) = true'
    vv('example : '+('¬ ('+target+')' if case!='原' else target)+' := by decide +kernel')
    vv('end 检'+str(n)+case+f)
 out+=blocks
 out+=['end '+('反序' if rev else '正序')]
out.append('end Recheck')
data='\n'.join(out)+'\n'
for a,b in [('反序','Rev'),('正序','Ord'),('段','seg'),('原窗','oldWin'),('后窗','newWin'),('窗口','win'),('交替','alt'),('检','caseN'),('原','orig'),('嵌一','embA'),('嵌二','embB')]: data=data.replace(a,b)
(D/'Replay.lean').write_text(data)

