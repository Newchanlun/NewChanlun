from pathlib import Path
import re
d=Path(__file__).resolve().parents[1]
r1=(d.parent/'fm-pre-verify-2610-r1'/'核验.md').read_text().split('## 阻塞项和替换文字')[1].split('## 收尾检查')[0]
pr=(d/'PR正文.md').read_text(); p=d/'checkout/formal_math'
targets={
'固定分解、相应配方':'Chan/Proofs/SecondPointCandidatesCausality.lean',
'及比较模式':'Chan/Proofs/SecondPointCandidatesCausality.lean',
'并固定两者各自':'Chan/Proofs/SecondPointCandidatesCausality.lean',
'同一回试配方与比较模式':'Chan/Proofs/SecondPointCandidatesCausality.lean',
'在 gapD':'ChanTest/Fm2597AuditCandidatesWitnesses.lean',
'仅将 dT6New':'ChanTest/Fm2597AuditCandidatesWitnesses.lean',
'仅将 dT7':'ChanTest/Fm2597AuditCandidatesWitnesses.lean',
'在 dT5':'ChanTest/Fm2597AuditCandidatesWitnesses.lean',
'fromLeave、fromEvent':'ChanTest/Fm2597AuditCandidatesWitnesses.lean',
'端点差力度配方':'ChanTest/Fm2597SmallToBigWitnesses.lean',
'恒返回 false':'ChanTest/Fm2597SmallToBigWitnesses.lean',
'主干分档入口为':'Chan/Proofs/SecondPointCandidatesDefs.lean',
'这是 #2597 未落地':'Chan/Proofs/SecondPointCandidatesDefs.lean',
'这是 #2597 对现行':'Chan/Proofs/SecondPointCandidatesDefs.lean',
'同题公开结果直接引用':'PR正文.md',
'下表列 78 条':'PR正文.md',
'导入三个研究模块':'PR正文.md',
'离开、连接方向读取器':'PR正文.md',
'至少在 searchLead':'ChanTest/Fm2597AuditCandidatesWitnesses.lean'}
for prefix,file in targets.items():
    [s]=[x for x in re.findall('“([^”]+)”',r1) if x.startswith(prefix)]
    text=pr if file=='PR正文.md' else (p/file).read_text()
    count=text.count(s); normalized=text.replace('`','').replace('\n','')
    print(prefix,file,'原样',count,'去反引号与换行',normalized.count(s))
    assert s in normalized
