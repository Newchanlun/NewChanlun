from pathlib import Path
import re
fs=Path('checkout/formal_math')
seq={'Chan/Proofs/DirectionReadersCoupling':[(128,138),(154,164),(189,198),(225,236),(265,275)],'Chan/Proofs/DirectionReadersStructure':[(262,266),(383,390),(454,460),(547,552),(974,990),(1086,1095),(1111,1127),(1147,1151),(1159,1166),(1201,1206),(1220,1227)],'ChanTest/Fm2555CouplingWitnesses':[(55,61),(81,97),(114,125),(316,325)],'ChanTest/Fm2555StructureWitnesses':[(403,418),(423,435)],'ChanTest/Fm2555CasesWitnesses':[(68,81),(117,129),(192,205)],'ChanTest/Fm2555MatrixAndExtraWitnesses':[(49,54),(98,104),(141,156)],'ChanTest/Fm2555BridgeFramesWitnesses':[(129,145),(232,248)],'ChanTest/Fm2555JoinedFrameWitnesses':[(142,146),(164,168)],'Chan/Defs/Signal/Phase':[(58,78)],'Chan/Defs/Signal/Points':[(59,85),(198,224),(238,270)],'Chan/Defs/Dynamics/Divergence':[(110,117),(205,233),(260,265)]}
for stem,ranges in seq.items():
 p=fs/(stem+'.lean');lines=p.read_text().splitlines();print('\n'+str(p.relative_to('checkout')))
 for i,j in ranges:
  for k in range(i,min(j,len(lines))+1):print(f'{k}: {lines[k-1]}')
