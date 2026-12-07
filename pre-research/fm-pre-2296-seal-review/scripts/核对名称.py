from pathlib import Path as P
import re
s=P('scripts/families.md').read_text()+'\n'+P('scripts/rubric.md').read_text()
names=[]
for k in re.findall(r'`([A-Za-z][A-Za-z0-9._?]*)`',s):
 if k.startswith(('Chan.Proofs.','ChanTest.','Chan.Audit.Math.')) and k.count('.')>=3:names.append(k)
 elif k.startswith(('wit_','witness_','refute_','exW8c','priceDir?_','crossing_','divReturnsToCenterHyp_of','readPrice','canSeedCenter_eq','tower_valid_canonical_eq','sameLevel0_','sameLevelSearchLead0_first','sameLevelSearchLead1_first','noCap_first','sameLevelSearchLead_zero_')):
  ns=('ChanTest.DynamicsCrossingWitnesses' if k.startswith(('wit_active','wit_crossed','wit_trend')) else 'ChanTest.Fm2500RealEndpoints' if k.startswith('wit_') else 'ChanTest.CleanSplitWitnesses' if k.startswith(('witness_short','witness_nonclean','witness_interface')) else 'ChanTest.SameLevelSearchLeadWitnesses' if k.startswith('witness_') else 'Chan.Audit.Math.MainlinePenRefutations' if k.startswith(('refute_','exW8')) else 'Chan.Proofs.RealEndpoints' if k.startswith(('priceDir?_','canSeedCenter_eq','tower_valid_canonical_eq')) else 'Chan.Proofs.SameLevelSearchLead' if k.startswith('sameLevelSearchLead_zero_') else 'Chan.Proofs.DynamicsCrossing' if k.startswith(('crossing_','divReturnsToCenterHyp_of')) else 'Chan.Proofs.DirectionReadersReachability')
  names.append(ns+'.'+k)
pre=P('scripts/Probe.lean').read_text().split('set_option maxHeartbeats')[0]
P('scripts/见证全名.lean').write_text(pre+'\n'+''.join('#check @'+k+'\n' for k in sorted(set(names))))
