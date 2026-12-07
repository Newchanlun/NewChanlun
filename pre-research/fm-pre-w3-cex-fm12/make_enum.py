import re
from pathlib import Path
D=Path(__file__).resolve().parent
src=(D/'Fm12Stmts.lean').read_text()
thms=list(re.finditer(r'(?ms)^theorem (\S+) (.*?) := by sorry',src))
assert len(thms)==51
# 列依赖次序；普通循环遍历全部值。置换、包含及映射像先生成可能满足前提的值。
domains=[
'a','a b c','a b','a','a b c','a b','a b','b','i',
'a b','a b','a','a b','a b','a b','a b','a b','a b','a b p','a b','a b c',
'a bs','a bs','a bs','a','a b','a bs perm','a bs subset','bs','a bs','a bs b','a c bs','a bs','a bs','a bs perm',
'A B','A B k','A B k','A B','A','A B','A B','A B','A B','f A Ap B Bp','A Ap B Bp',
'q a b','q a b','q a bs','q a bs','q a b']
prem={
2:['hab:a.contains b','hbc:b.contains c'],3:['hab:a.contains b','hba:b.contains a'],
5:['hab:a.strictUp b','hbc:b.strictUp c'],7:['h:a.strictUp b'],
14:['h:a.contains b'],15:['h:a.hi = b.lo'],17:['h:gapUp a b'],18:['h:gapUp a b'],
19:['h:overlaps a b'],20:['h:overlaps a b'],21:['h:overlaps a b','hac:a.contains c','hbc:b.contains c'],
27:['h:(a :: bs).Perm (c :: ds)'],28:['h:∀ x ∈ c :: ds, x ∈ a :: bs','hab:overlapsList a bs'],
31:['hb:b ∈ bs'],32:['hca:c.contains a','hcb:∀ b ∈ bs, c.contains b'],
35:['h:(a :: bs).Perm (c :: ds)'],37:['h:k.Holds a b'],
44:['h:relPos a b = .expansionUp ∨ relPos a b = .expansionDown'],
47:['h:a.contains b'],48:['h:overlaps a b'],49:['h:overlapsList a bs'],51:['h:gapUp (q.mapBar a) (q.mapBar b)']}
out=['module','import MapModels','meta import MapModels','meta import Mathlib.Logic.Equiv.Defs','meta import Mathlib.Order.OrderDual','open FM12 Chan.Defs.Order Chan.Defs.Path','set_option linter.unusedVariables false']
out.append('local instance {n : Nat} (s : OrderDual (Fin n) → Prop) [hs : DecidablePred s] : Decidable (∃ p, s p) := by\n  letI hd : DecidablePred (fun p : Fin n => s (OrderDual.toDual p)) := fun p => hs (OrderDual.toDual p)\n  exact inferInstanceAs (Decidable (∃ p : Fin n, s (OrderDual.toDual p)))')
for i,(m,domain) in enumerate(zip(thms,domains),1):
    args,concl=m[2].rsplit(') :',1) if ') :' in m[2] else (None,None)
    assert args and concl,(i,m[2])
    concl=' '.join(concl.split()).replace('relPosSwap','swap')
    pars=' (n : Nat)'
    if i==45: pars+=' (fs : List (OrderEmb (Fin n) (Fin (n+1))))'
    if i>=47: pars+=' (qs : List (Quantizer (Fin n) (Fin n)))'
    lines=[f'def test{i}{pars} : Nat × Nat := Id.run do',
           '  let ps := List.finRange n','  let bs0 := bars ps','  let cs := cores bs0','  let ls := lists bs0 3']
    if i==45: lines+=['  let targets := cores (bars (List.finRange (n+1)))']
    if i==46: lines+=['  let targets := cores (bars (ps.map OrderDual.toDual))']
    lines+=['  let mut live := 0','  let mut bad := 0']
    pad='  '
    for s in domain.split():
        if s in ['perm','subset']:
            if s=='perm': lines.append(pad+'for ys in ((permutations (a :: bs)).eraseDups) do')
            else: lines.append(pad+'for ys in (lists (a :: bs).eraseDups 4) do')
            pad+='  ';lines.append(pad+'if let c :: ds := ys then');pad+='  ';continue
        if s in ['Ap','Bp']:
            v=s[0].lower()
            fun='mapBarEmb f' if i==45 else 'dualBar'
            expr=f'targets.filter (fun t => decide (t.core = {fun} {v}.core ∧ t.hull = {fun} {v}.hull))'
            s=v+"'"
        else:
            expr={'p':'ps','bs':'ls','A':'cs','B':'cs','k':'labels','q':'qs','f':'fs','i':'bs0.map (fun v => (⟨(v.lo,v.hi),v.ordered⟩ : NonemptyInterval _))'}.get(s,'bs0')
            s='b' if s=='i' else s.lower()
        lines.append(pad+f'for {s} in {expr} do');pad+='  '
    for pre in prem.get(i,[]):
        h,cl=pre.split(':',1)
        lines.append(pad+f'if {h} : {cl} then');pad+='  '
    lines += [pad+'live := live + 1',pad+f'if !decide ({concl}) then bad := bad + 1','  return (live,bad)']
    out.extend(lines)
    calls=[f'test{i} {k}'+(f' f{k}' if i==45 else f' q{k}' if i>=47 else '') for k in range(1,5)]
    out.append('#eval ('+', '.join(calls)+')')
    rev=('\n'.join(lines).replace(f'def test{i}',f'def rev{i}').replace('Fin (n+1)','OrderDual (Fin (n+1))').replace('Fin n','OrderDual (Fin n)').replace('let ps := List.finRange n','let ps := (List.finRange n).map OrderDual.toDual').replace('cores (bars (List.finRange (n+1)))','cores (bars ((List.finRange (n+1)).map OrderDual.toDual))'))
    out.append(rev)
    calls=[f'rev{i} {k}'+(f' (f{k}.map dualF)' if i==45 else f' (q{k}.map dualQ)' if i>=47 else '') for k in range(1,5)]
    out.append('#eval ('+', '.join(calls)+')')
(D/'Enumerate.lean').write_text('\n'.join(out)+'\n')

