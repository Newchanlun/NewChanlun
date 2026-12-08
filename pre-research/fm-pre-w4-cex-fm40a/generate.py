from pathlib import Path
import re,json
root=Path(__file__).resolve().parent
text=(root/'Fm40aStmts.lean').read_text()
header=text.split('/-! ## 一')[0]
items=re.findall(r'^theorem (\w+)(.*?) := by\s+sorry',text,re.M|re.S)
assert len(items)==62
tactics=['rfl','decide','simp','omega','grind','aesop']
end='\nend Chan.Proofs.ProxyKernel\n'
for tac in tactics:
    s=header.replace('public import Chan.Proxy.Ema','public import Aesop\npublic import Chan.Proxy.Ema')
    for i,(name,stmt) in enumerate(items,1):
        s+=f'\n-- {i} {name}\nexample{stmt} := by\n  {tac}\n'
    (root/f'Probe_{tac}.lean').write_text(s+end)
# 从原签名直接取结论，封闭实例不调用草稿定理。
common="""
def px : ℕ → ℚ := fun t => ([1, -1, 2, 0, -2, 3] : List ℚ).getD t 0
def py : ℕ → ℚ := fun t => ([0, 1, 4, -1, 0, 2] : List ℚ).getD t 2
def pp : EmaParams := EmaParams.ofPeriod 3 .firstValue
def mp : MacdParams := ⟨1, 3, 3, by decide, .atZero 7, .priorState (-5), .firstValue⟩
def zp : ZeroAxisBoundData :=
  ⟨fun k => if k = 0 then 19 else 2, 1, 9, by decide, 2, 0, by decide, by intro i hi; simp⟩
def zq : ZeroAxisBoundData :=
  ⟨fun _ => 2, 0, 9, by decide, 2, 0, by decide, by intro i hi; simp⟩
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
"""
s=header+common
for i,(name,stmt) in enumerate(items,1):
    parts=re.split(r'\)\s*:\s*',stmt,maxsplit=1)
    conclusion=(parts[-1] if len(parts)>1 else stmt.strip()[1:]).strip()
    mp={'N':'(3 : ℕ+)','seed':'EmaSeed.firstValue','p':'pp','price':'px','t':'(2 : ℕ)','pre':'(7 : ℚ)','lo':'(-4 : ℚ)','hi':'(4 : ℚ)','c':'(2 : ℚ)','a':'(1 : ℚ)','v':'(2 : ℚ)','bars':'px','x':'px','s':'(0 : ℕ)','m':'(2 : ℕ)','e':'(4 : ℕ)','fast':'(1 : ℕ+)','slow':'(3 : ℕ+)','signal':'(3 : ℕ+)','sig':'(EmaSeed.atZero 7)','j':'(8 : ℕ)','d':'zp','δ':'(17 : ℚ)',"δ'":'(18 : ℚ)','h':'(by decide)'}
    if i==6:mp['p']='(EmaParams.ofPeriod 3 (.priorState 7))'
    if i==13:mp['p']='(EmaParams.ofPeriod 3 (.priorState (-3)))'
    if i==25:mp['x']='(fun k : ℕ => (k : ℚ))'
    if 30<=i<=42:mp['p']='mp'
    if i==38:mp['p']='({ mp with signal := 1 } : MacdParams)'
    if i==47:mp['j']='(9 : ℕ)'
    if 54<=i<=55:mp['seed']='(EmaSeed.atZero 12)'
    if 57<=i<=60:mp.update(fast='px',slow='py')
    if i==61:conclusion=conclusion.split(', ',1)[1]
    if i in [26,27,28,29,39,40,41,42,57]:mp.pop('t')
    if i==44:mp.pop('N')
    if i==48:mp.pop('j')
    # 一次替换，避免再次替换新值里的字段。
    conclusion=re.sub(r'(?<![\w.])(?:'+'|'.join(map(re.escape,sorted(mp,key=len,reverse=True)))+r')(?![\w\'])',lambda m:mp[m[0]],conclusion)
    s+=f'\n-- {i} {name}\nexample : {conclusion} := by decide +kernel\n'
s+="""
example : ¬ zq.SeedWithinDelta (.atZero 100) 100 := by decide +kernel
example : zq.SeedWithinDelta .firstValue 0 ∧ zq.dif .firstValue = 0 := by decide +kernel
example : zp.SeedWithinDelta (.atZero 12) 17 := by decide +kernel
example : zp.SeedWithinDelta (.priorState 12) 17 := by decide +kernel
"""
(root/'KernelChecks.lean').write_text(s+end)

