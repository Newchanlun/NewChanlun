import ChanExplore.SegMinAgree
open Chan.Defs.Base
open FM33.SegMin FM33.SegMin.Main FM33.SegMin.Agree
set_option pp.universes true
#check @segmentTrace
#check @segMin_rawValidAll
#check @segMin_stable
#check @segMin_deterministic
#check @segMin_wellformed
#check @segMinTrace
#check @segMinTrace_toSeg_extrema
#check @segMinTrace_eq_main_of_agreePath
#check @segMinTrace_eq_main_of_globalAgree
