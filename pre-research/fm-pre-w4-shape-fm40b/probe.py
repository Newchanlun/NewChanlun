from pathlib import Path as P
import re,subprocess
p=P('/var/tmp/fm-pre-w4-shape-fm40b')
f=(p/'Fm40bStmts.lean').read_text()
names=['endpoint_trilemma','cutAdditive_all_singles_zero','single_scopes_agree_on_local','inside_profile','sumSingles_profile','incoming_profile','fixed_rest_profile','compensated_profile','incoming_at_first','incoming_same_value_iff','impulseZero_endpointDiff_linear','impulseIn_endpointDiff_linear','impulsePre_endpointDiff_linear','impulseZero_posVar_linear_on_common_branch','fromRest_positiveVariation_eq_peak_of_unimodal']
lines=['module','import Fm40bStmts','open Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Dynamics Chan.Proofs.StructImpulseBasics','set_option maxHeartbeats 60000']
starts=[]
for name in names:
    sig=re.search(r'^theorem '+name+r'\b([\s\S]*?) := by',f,re.M).group(1)
    for t in ['rfl','decide','simp','omega','grind','aesop']:
        starts.append((len(lines)+1,name,t))
        lines.extend(('example'+sig+' := by\n  '+t).splitlines())
q=p/'Probe.lean';q.write_text('\n'.join(lines)+'\n')
# 失败正是探针数据；确保没有导入错误或未定位的错误。
r=subprocess.run(['bash','vmlean.sh','lean',str(q)],cwd=p,text=True,capture_output=True)
log=r.stdout+r.stderr
errors=[int(i) for i in re.findall(r'Probe\.lean:(\d+):\d+: error:',log)]
assert errors and min(errors)>=starts[0][0]
(p/'probe-raw.log').write_text(log)
for j,(i,n,t) in enumerate(starts):
    hi=starts[j+1][0] if j+1<len(starts) else len(lines)+1
    print(n,t,'未关闭' if any(i<=v<hi for v in errors) else '一步关闭')
