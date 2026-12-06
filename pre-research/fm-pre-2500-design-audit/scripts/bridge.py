from pathlib import Path
import shutil
R=Path(__file__).resolve().parents[1]
A='Chan/Defs/Alt/Basic.lean'; P='Chan/Defs/Signal/Phase.lean'
I='Chan/Proofs/InterfaceLaws.lean'; C='Chan/Proofs/CanonicalTowerExistence.lean'; F='Chan/Proofs/Fm10bExpandBranch.lean'; T='ChanTest/Fm10bChoiceCases.lean'; Q='ChanTest/Fm10bParity.lean'
def block(t,x,y,rep):
 a=t.index(x); b=t.index(y,a); return t[:a]+rep.rstrip()+'\n\n'+t[b:]
for mode,src,new in [('bridge-old','base',False),('bridge-new','candidate',True)]:
 d=R/mode
 if not d.exists(): shutil.copytree(R/src,d)
 def get(f):return (R/src/f).read_text()
 def put(f,t):
  if (d/f).read_text()!=t:(d/f).write_text(t)
 def add(f,ns,txt):put(f,get(f).replace('end '+ns+'\n',txt+'\nend '+ns+'\n'))
 add(A,'Chan.Defs.Alt','''
/-- 从显式段首尾价、包络及来源构造段。旧表示只保留方向、包络与来源。 -/
def Seg.ofBounds (d : Dir) (r : Bar P) (sp : Span) (_en _ex : P)
    (_he : r.lo ≤ _en ∧ _en ≤ r.hi) (_hx : r.lo ≤ _ex ∧ _ex ≤ r.hi) : Seg P :=
  '''+('⟨d,r,sp,_en,_ex,_he,_hx⟩' if new else '⟨d,r,sp⟩')+'\n')
 endpoint=get(T).split('def endpoints (s : Seg Nat) : Endpoints s :=',1)[1].split('/--',1)[0].strip()
 add(P,'Chan.Defs.Signal','''
/-- 为当前表示构造段的端点证书。 -/
def DirectedEndpoints.fromSeg (s : Seg P) : DirectedEndpoints s := '''+endpoint+'\n')
 t=(R/'candidate'/T).read_text()
 t=t.replace('⟨.up, r, ⟨i, i + 1, Nat.le_succ _⟩, r.lo, r.hi, ⟨le_rfl, r.ordered⟩, ⟨r.ordered, le_rfl⟩⟩','Seg.ofBounds .up r ⟨i,i+1,Nat.le_succ _⟩ r.lo r.hi ⟨le_rfl,r.ordered⟩ ⟨r.ordered,le_rfl⟩').replace('⟨.down, r, ⟨i, i + 1, Nat.le_succ _⟩, r.hi, r.lo, ⟨r.ordered, le_rfl⟩, ⟨le_rfl, r.ordered⟩⟩','Seg.ofBounds .down r ⟨i,i+1,Nat.le_succ _⟩ r.hi r.lo ⟨r.ordered,le_rfl⟩ ⟨le_rfl,r.ordered⟩')
 put(T,block(t,'/-- 将段的真实入口价','/-- 构造使用','/-- 依段的表示取端点证书。 -/\ndef endpoints (s : Seg Nat) : Endpoints s := DirectedEndpoints.fromSeg s'))
 t=(R/'candidate'/F).read_text()
 for side,en,ex in [('up','lo','hi'),('down','hi','lo')]:
  line=next(l for l in t.splitlines() if f'| .{side} => ⟨.{side}, r,' in l)
  pf='⟨le_rfl,r.ordered⟩ ⟨r.ordered,le_rfl⟩' if side=='up' else '⟨r.ordered,le_rfl⟩ ⟨le_rfl,r.ordered⟩'
  t=t.replace(line,f'  | .{side} => Seg.ofBounds .{side} r ⟨i,i+1,by omega⟩ r.{en} r.{ex} {pf}')
 put(F,t)
 t=get(C); a=t.index('    ⟨if a < b',t.index('def prices (')); b=t.index('/--',a)
 put(C,t[:a]+'''    Seg.ofBounds (if a < b then .up else .down)
      ⟨min a b,max a b,(min_le_left _ _).trans (le_max_left _ _)⟩ ⟨i,i+1,by omega⟩ a b
      ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩

'''+t[b:])
 t=(R/'base'/Q).read_text()
 put(Q,t.replace('⟨.up,⟨0,3,by decide⟩,⟨0,3,by decide⟩⟩','Seg.ofBounds .up ⟨0,3,by decide⟩ ⟨0,3,by decide⟩ 0 2 (by decide) (by decide)'))
 t=(R/'base'/I).read_text()
 for fun,hu in [('Seg.mapEmb','mapBarEmb_hullInterval'),('dualSeg','dualBar_hullInterval')]:
  t=t.replace(f'simp only [CoarseDirPolicy.dirOf, {fun}, Option.some.injEq]\n      rw [{hu}]',f'''have hh := {hu} {('f ' if fun=='Seg.mapEmb' else '')}a.range (tail.map Seg.range)
      have hl := List.getLast_map (f := {('Seg.mapEmb f' if fun=='Seg.mapEmb' else 'dualSeg (P := A)')}) (l := a :: tail) (by simp)
      simp only [List.map_cons] at hl
      have he := congrArg (fun s => (Chan.Defs.Signal.DirectedEndpoints.fromSeg s).exit) hl
      simp only [CoarseDirPolicy.dirOf, {fun}, Option.some.injEq, Seg.mk.injEq]
      solve_by_elim (maxDepth := 12) [And.intro, True.intro, rfl]''')
 t=block(t,'theorem seg_mapEmb_inj','theorem thirdShapeAt_mapEmb','''theorem seg_mapEmb_inj : Function.Injective (Seg.mapEmb f) := by
  have hf (x y : A) : f.apply x = f.apply y ↔ x = y :=
    ⟨fun h => le_antisymm ((f.le_iff _ _).1 (le_of_eq h)) ((f.le_iff _ _).1 (le_of_eq h.symm)), congrArg _⟩
  intro s t h
  cases s with | mk d r sp =>
  cases t with | mk d' r' sp' =>
  cases r; cases r'
  simpa [Seg.mapEmb, mapBarEmb, hf] using h''')
 t=block(t,'theorem dualSeg_inj','theorem thirdShapeAt_dual','''theorem dualSeg_inj : Function.Injective (dualSeg (P := A)) := by
  intro s t h
  cases s with | mk d r sp =>
  cases t with | mk d' r' sp' =>
  cases r; cases r'
  simp only [dualSeg, dualBar, Seg.mk.injEq, Bar.mk.injEq, dir_flip_inj] at h ⊢
  obtain ⟨hd, hr, hrest⟩ := h
  exact ⟨hd, ⟨congrArg (fun b => OrderDual.ofDual (Bar.hi b)) hr,
              congrArg (fun b => OrderDual.ofDual (Bar.lo b)) hr⟩, hrest⟩''')
 put(I,t)
 if new:
  W='ChanTest/Fm2500RealEndpoints.lean'
  put(W,get(W).replace('    unfold prices\n    rw [List.getElem_map, hget]', '    unfold prices Seg.ofBounds\n    rw [List.getElem_map, hget]'))
