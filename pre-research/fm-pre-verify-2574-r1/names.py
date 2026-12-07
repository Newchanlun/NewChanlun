from pathlib import Path as P
import re
src=P('checkout/formal_math')
names=P('logs/fq.txt').read_text().splitlines()
# Derive from the imported baseline namespaces and definitions, including implicit field projections and constructors.
imports={'.'.join(n.split('.')[:3]) for n in names if n.startswith('Chan.Proofs.')} | {'.'.join(n.split('.')[:2]) for n in names if n.startswith('ChanTest.')}|{'Chan.Defs.Base.Pen','Chan.Defs.Base.Segment','Chan.Defs.Dynamics.Divergence','Chan.Defs.Signal.Points','Chan.Defs.Level.CarryNine','Chan.Defs.Level.SameLevelSearchLead','Chan.Defs.Limits.Liveness','ChanDyn.Thrust','ChanDyn.Well','Chan.Proxy.MaArea','Chan.Hypotheses.Dynamics'}
checks=['Option.none','Option.some','List.length','Chan.Proofs.DivergenceLimitsInternalBranch.InternalScopeMode.prevStop','Chan.Defs.Level.BlockRule.rank','Chan.Defs.Center.start','Chan.Defs.Center.stop']
P('check_refs.lean').write_text('\n'.join('import '+m for m in sorted(imports))+'\n'+'\n'.join('#check @'+n for n in names+checks)+'\n')
