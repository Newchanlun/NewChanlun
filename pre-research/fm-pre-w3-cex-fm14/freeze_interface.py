"""从实测声明生成可直接精化的接口视图。证明指向任务草稿，不向项目写入。"""
from pathlib import Path
import re
files={n:Path(n+'.lean').read_text() for n in ['Fm14Stmts','Charts','Design','Compression','Applications']}
def decl(file,name,kind):
    s=files[file]
    start=re.search(r'^'+kind+r' '+re.escape(name)+r'\b',s,re.M).start()
    s=s[start:]
    if kind=='theorem':
        args={'bar_natural_invariant':' Φ Ψ test hP hQ h','compress_sameOrderType':' bars',
              'small_model_reduction':' Φ φ hΦ hsmall','seg_model_exists':' xs',
              'seg_model_reduction':' shape Φ φ hΦ hsmall'}.get(name,'')
        return s.split(' := by',1)[0]+' :=\n  Fm14Review.'+name+args
    return s.split('\n\n',1)[0]
ds=[
 ('Fm14Stmts','SameOrderType','def'),('Charts','BarImage','def'),
 ('Charts','common_bar_model','theorem'),('Design','bar_natural_invariant','theorem'),
 ('Compression','compress_sameOrderType','theorem'),('Design','small_model_reduction','theorem'),
 ('Design','segShape','def'),('Design','segPrice','def'),('Design','SameSegOrderType','def'),
 ('Design','SegImage','def'),('Design','common_seg_model','theorem'),
 ('Design','seg_model_exists','theorem'),('Design','seg_model_reduction','theorem')]
body='module\npublic import Applications\n@[expose] public section\nnamespace Fm14Freeze\nopen Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt\nuniverse u v w\nvariable {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]\n\n'
for file,name,kind in ds:
    body+=decl(file,name,kind)+'\n\n'
body+='''abbrev HasBelow (xs : List (Bar P)) : Prop := ∃ p : P, ∀ b ∈ xs, p < b.lo

theorem nonnatural_witness :
    let xs : List (Bar (Fin 4)) := [⟨2, 2, by decide⟩]
    HasBelow xs ∧ ¬HasBelow (SmallModel.compress xs).cells := by decide

end Fm14Freeze
'''
Path('Freeze.lean').write_text(body)

