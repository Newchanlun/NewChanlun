import Probe
namespace Audit2555.Extra
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Research2555 Research2555.Reachability Research2555.Consistency Research2555.Structure Audit2555
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
def rs : List (DirReader Int) := [readOpen,readClose,readPrice,readOpenClose,readOpenPrice,readClosePrice,readAllThree]
def rOsc (d : Decomposition Int) (side : Dir) (cut : Nat) := rs.map fun r => oscillationPointWith r d side cut
def rConn (d : Decomposition Int) (side : Dir) (cut : Nat) :=
 (rs.map fun r => firstPointConn r d tj side cut) ++ [firstPoint_noConnDir d tj side cut]
theorem negativeCases :
 rOsc Research2555.Cases.decomp054_d0 .up 4 = List.replicate 7 false ∧
 rOsc Research2555.Cases.decomp054_d1 .down 4 = List.replicate 7 false ∧
 rConn Research2555.Cases.decomp033_cn .down 9 = List.replicate 8 false ∧ IsCanonical Research2555.Cases.tower033_cn = false := by decide +kernel
theorem sellAbsent :
 rOsc dSLSearch0 .down 3 = List.replicate 7 false ∧ rOsc dCN_cb_may_t .down 3 = List.replicate 7 false ∧
 dSLSearch0.steps.length = 3 ∧ dCN_cb_may_t.steps.length = 3 ∧
 readOpen dOscBlock 3 = some .down ∧ readClose dOscBlock 3 = some .down ∧ readPrice dOscBlock 3 = some .down ∧
 readOpen dOscConfirm 3 = some .up ∧ readClose dOscConfirm 3 = some .up ∧ readPrice dOscConfirm 3 = some .up := by decide +kernel
/-- 六行组合分别在同一对趋势例与同一对震荡例上对照，不把不同账本拼成一个信号。 -/
def line (a : DirReader Int) (b : DirReader Int) (noGate := false) : List Bool :=
 let fp := fun d c => if noGate then firstPoint_noConnDir d tj .up c else firstPointConn a d tj .up c
 [fp dFP33_def 9,fp dConnOpenOnly 10,oscillationPointWith b dOscBlock .up 3,confirmedOscBuyWith b readOpen dOscBlock 3,
 oscillationPointWith b dOscConfirm .up 3,confirmedOscBuyWith b readOpen dOscConfirm 3,oscillationPointWith b decompSL0Flat .up 3,oscillationPointWith b decompSL0Flat .down 3]
def six := [line readOpen readOpen,line readClose readClose,line readPrice readPrice,line readClose readClose true,
 line readClose readPrice true,line readClosePrice readClosePrice]
theorem table : six = [
 [false,true,true,false,false,false,true,false],[true,false,false,false,true,true,true,false],
 [true,true,true,false,true,true,false,false],[true,true,false,false,true,true,true,false],
 [true,true,true,false,true,true,false,false],[true,false,false,false,true,true,false,false]] := by decide +kernel
theorem f2Deep : tCN_sd_may_t.closingDir? 2 0 = some .down ∧
 readOpen dCN_sd_may_t 2 = some .up ∧ readClose dCN_sd_may_t 2 = some .down ∧
 readOpenPrice dOscBlock 2 = some .down := by decide +kernel
#print axioms table
#print axioms f2Deep
#eval six
#print axioms negativeCases
#print axioms sellAbsent
theorem independentHistory :
 dLeavePolQ.steps[0]?.map (fun s => (s.source.first,s.entry)) = some (0,500) ∧
 hPol[0]? = some 100 ∧
 Chan.Defs.Dynamics.MakesNewExtreme (hPol.take 55) .up ⟨14,30,by decide⟩ ⟨51,54,by decide⟩ = true ∧
 Chan.Defs.Dynamics.MakesNewExtreme (hPol.take 55) .down ⟨14,30,by decide⟩ ⟨51,54,by decide⟩ = false := by decide +kernel
#print axioms independentHistory
end Audit2555.Extra
