"""从冻结提交摘取本轮丁实际用到的定义、定理、见证和原文。"""
import subprocess
HEAD='dacdab9ead1f96e4abd55bf39a8cc9207fd17d37'
sources = {
    'Chan/Defs/Level/CarryNine.lean':[(115,124),(144,154),(181,186)],
    'Chan/Defs/Level/Rule.lean':[(81,99),(162,168)],
    'Chan/Defs/Level/CleanSplit.lean':[(22,31),(93,115),(158,160)],
    'Chan/Proofs/CleanSplitRelations.lean':[(174,185),(963,978)],
    'ChanTest/CleanSplitWitnesses.lean':[(162,170),(199,210),(234,242),(374,382)],
    'Chan/Proofs/TowerCloseout.lean':[(34,44),(52,72)],
    'ChanTest/Closeout2320Regressions.lean':[(254,265),(730,740)],
    'Chan/Defs/Signal/Phase.lean':[(66,84),(108,128)],
    'Chan/Defs/Alt/Basic.lean':[(44,66)],
    'Chan/Defs/Level/Tower.lean':[(24,32),(66,80)],
    'Chan/Defs/Level/Canonical.lean':[(33,54),(57,104)],
    'Chan/Defs/Limits/Liveness.lean':[(52,64)],
    'Chan/Proofs/CanonicalTowerBase.lean':[(412,432)],
    'Chan/Proofs/DirectionReadersStructure.lean':[(974,984),(1086,1098)],
    'ChanTest/Fm2555MatrixAndExtraWitnesses.lean':[(141,153)],
    'Chan/Defs/Signal/Points.lean':[(35,53),(56,57),(73,86),(106,108),(116,128),(130,167)],
    'Chan/Defs/Center/Center.lean':[(122,143)],
    'Chan/Proofs/DivergenceLimitsExtremeRef.lean':[(750,764)],
    'ChanTest/Fm2556ExtremeRefWitnesses.lean':[(218,230)],
    'Chan/Defs/Dynamics/Divergence.lean':[(156,184),(284,306),(377,417)],
    'Chan/Proofs/DivergenceLimitsInternalBranch.lean':[(40,102),(267,271),(350,358)],
    'ChanTest/Fm2556InternalBranchWitnesses.lean':[(304,316),(490,513)],
    }
blogs = {'053-第53课.md':[(28,30),(36,36)],'072-第72课.md':[(42,42),(78,78)],'078-第78课.md':[(64,64),(198,206)],'101-第101课.md':[(20,22),(28,32),(38,42),(68,68)]}
def emit(path,ranges):
    data=subprocess.check_output(['git','-C','checkout','show',f'{HEAD}:{path}']).decode().splitlines()
    for i,j in ranges:
        print(f'{path}:{i} 至 {j}')
        for n in range(i,j+1):print(f'{n}: {data[n-1]}')
        print()
for p,v in sources.items():emit('formal_math/'+p,v)
for p,v in blogs.items():emit('docs/chanlun/text/blog/'+p,v)
