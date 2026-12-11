import LowerData
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace MixedLower
set_option maxHeartbeats 0
set_option maxRecDepth 22000
private theorem path90 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=true) (h3:f (alt 0 1 2)=true) (h4:f (alt 1 0 3)=true) (h5:f (alt 1 2 3)=true) (h6:f (alt 2 0 3)=true) (h7:f (alt 2 1 5)=true):observe f tree=90:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag90:tag 90=90:=by
  change observe (fun z=>native ((alt 0 1 12 ++ alt 2 1 2)++z)) tree=90
  apply path90
  all_goals decide +kernel
private theorem path91 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=true) (h3:f (alt 0 1 2)=true) (h4:f (alt 1 0 3)=true) (h5:f (alt 1 2 3)=true) (h6:f (alt 2 0 3)=false):observe f tree=91:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag91:tag 91=91:=by
  change observe (fun z=>native ((alt 0 2 12 ++ alt 0 1 2)++z)) tree=91
  apply path91
  all_goals decide +kernel
private theorem path92 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=true) (h3:f (alt 0 1 2)=true) (h4:f (alt 1 0 3)=false) (h5:f (alt 2 0 3)=false) (h6:f (alt 2 1 7)=false):observe f tree=92:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag92:tag 92=92:=by
  change observe (fun z=>native ((alt 0 2 12 ++ alt 1 0 2)++z)) tree=92
  apply path92
  all_goals decide +kernel
private theorem path93 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=true) (h3:f (alt 0 1 2)=true) (h4:f (alt 1 0 3)=true) (h5:f (alt 1 2 3)=false) (h6:f (alt 0 1 7)=false):observe f tree=93:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag93:tag 93=93:=by
  change observe (fun z=>native ((alt 1 0 3 ++ alt 2 0 11)++z)) tree=93
  apply path93
  all_goals decide +kernel
private theorem path94 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=true) (h4:f (alt 1 0 8)=false) (h5:f (alt 0 1 7)=false):observe f tree=94:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5]
theorem tag94:tag 94=94:=by
  change observe (fun z=>native ((alt 1 0 9 ++ alt 2 0 5)++z)) tree=94
  apply path94
  all_goals decide +kernel
private theorem path95 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=true) (h4:f (alt 2 0 6)=false) (h5:f (alt 1 0 5)=false) (h6:f (alt 2 1 7)=true):observe f tree=95:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag95:tag 95=95:=by
  change observe (fun z=>native ((alt 1 0 12 ++ alt 2 0 2)++z)) tree=95
  apply path95
  all_goals decide +kernel
private theorem path96 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=true) (h4:f (alt 1 2 5)=true) (h5:f (alt 0 1 10)=true) (h6:f (alt 0 1 11)=true) (h7:f (alt 1 0 11)=true):observe f tree=96:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag96:tag 96=96:=by
  change observe (fun z=>native ((alt 1 2 9 ++ alt 0 2 5)++z)) tree=96
  apply path96
  all_goals decide +kernel
private theorem path97 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=true) (h4:f (alt 1 2 5)=false) (h5:f (alt 2 1 4)=true) (h6:f (alt 0 2 5)=false):observe f tree=97:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag97:tag 97=97:=by
  change observe (fun z=>native ((alt 1 2 12 ++ alt 0 2 2)++z)) tree=97
  apply path97
  all_goals decide +kernel
private theorem path98 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=false) (h4:f (alt 1 0 3)=true) (h5:f (alt 1 0 5)=true) (h6:f (alt 2 1 4)=true) (h7:f (alt 2 1 7)=true):observe f tree=98:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag98:tag 98=98:=by
  change observe (fun z=>native ((alt 2 0 2 ++ alt 0 1 12)++z)) tree=98
  apply path98
  all_goals decide +kernel
private theorem path99 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=true) (h4:f (alt 2 0 6)=true) (h5:f (alt 0 2 6)=true) (h6:f (alt 1 0 5)=true):observe f tree=99:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag99:tag 99=99:=by
  change observe (fun z=>native ((alt 2 1 3 ++ alt 0 1 11)++z)) tree=99
  apply path99
  all_goals decide +kernel
private theorem path100 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=true) (h4:f [D,A]=true) (h5:f (alt 0 1 5)=true) (h6:f (alt 0 1 7)=true):observe f tree=100:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag100:tag 100=100:=by
  change observe (fun z=>native ((alt 2 1 10 ++ alt 0 1 4)++z)) tree=100
  apply path100
  all_goals decide +kernel
private theorem path101 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=true) (h4:f (alt 1 2 7)=false) (h5:f (alt 1 2 6)=false) (h6:f (alt 2 1 5)=false):observe f tree=101:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag101:tag 101=101:=by
  change observe (fun z=>native ((alt 0 1 3 ++ alt 2 1 12)++z)) tree=101
  apply path101
  all_goals decide +kernel
private theorem path102 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=false) (h4:f (alt 2 1 2)=true) (h5:f (alt 1 2 4)=false) (h6:f (alt 1 0 3)=true):observe f tree=102:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag102:tag 102=102:=by
  change observe (fun z=>native ((alt 0 1 6 ++ alt 2 1 9)++z)) tree=102
  apply path102
  all_goals decide +kernel
private theorem path103 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=true) (h3:f (alt 0 1 2)=true) (h4:f (alt 1 0 3)=false) (h5:f (alt 2 0 3)=true) (h6:f (alt 1 2 6)=true):observe f tree=103:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag103:tag 103=103:=by
  change observe (fun z=>native ((alt 0 1 12 ++ alt 2 1 3)++z)) tree=103
  apply path103
  all_goals decide +kernel
private theorem path104 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=false) (h4:f (alt 1 0 3)=false) (h5:f []=true) (h6:f [C1]=true) (h7:f (alt 0 1 2)=true):observe f tree=104:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag104:tag 104=104:=by
  change observe (fun z=>native ((alt 0 2 3 ++ alt 1 0 12)++z)) tree=104
  apply path104
  all_goals decide +kernel
end MixedLower
