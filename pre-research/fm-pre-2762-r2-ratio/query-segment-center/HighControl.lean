import Examples
namespace QSC.Markets
open Chan.Defs.Base ChanLab.Fin.Xidx QCert QCert.Selected
def highControl := change (at89 532) 93 737
def highProbe := do
  let l ← localLog? highControl
  let (_,n) ← tryLocal highControl l
  return (n,(select highControl).isSome,oldOK highControl)
#eval (localWord highControl,highProbe,extent (signature .main 0 (pens (times.map highControl))))
def highSame := signature .main 0 (pens (times.map highControl)) == other
#eval highSame
end QSC.Markets
