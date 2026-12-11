module
public import Realized
public import Stages
public import Edges
public import Grid
public import Link

@[expose] public section
namespace Technical.Kernel
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Signal Chan.Defs.Level
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem pivots_eq : penPivots oldPenRule bars .preferEarlier = fs :=
  pivots_of_complete bars fs scan_eq anchor_eq noRepair

theorem pens_eq : pens quotes = ps0 :=
  (congrArg (fun bs => parsePens oldPenRule bs) norm_eq).trans
    ((parse_connect bars).trans ((congrArg connect pivots_eq).trans connect_eq))

theorem rawToCert : closed quotes = base :=
  alt_ext ((closed_items quotes).trans ((congrArg
    (fun ps => closedItems (segmentTrace .main ps 0)) pens_eq).trans
    ((congrArg closedItems trace_eq).trans projected)))

theorem parsed (J : StrengthJudge ℚ) :
    Realized.turnAt (closed quotes) 71 ∧ ¬ Realized.hasSignal (closed quotes) J 71 ∧
    Realized.hasSignal (closed quotes) J 52 ∧ Realized.hasSignal (closed quotes) J 123 :=
  Realized.parsedIf rawToCert J

#print axioms rawToCert
#print axioms parsed
end Technical.Kernel
