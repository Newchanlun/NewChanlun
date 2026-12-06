import ChanExplore.Step2477.CrossCheck
open ChanExplore.Step2477.CrossCheck ChanExplore.Step2477 Chan.Defs.Level
#eval [42,43,44].map fun i => (i, firstSeedFrom btcSegs i, (firstSeedFrom btcSegs i).map fun seed =>
  candParams.map fun p => (onlineScanHitCand? p.1 p.2.1 p.2.2 btcSegs seed false).map fun (t,h) => (t,h.z.stop,h.k,h.cutEnd))
