import LowerData
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace MixedLower
set_option maxHeartbeats 0
set_option maxRecDepth 22000
private theorem path75 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=false) (h4:f (alt 0 1 7)=true) (h5:f (alt 0 1 8)=true) (h6:f (alt 1 0 8)=false):observe f tree=75:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag75:tag 75=75:=by
  change observe (fun z=>native ((alt 2 1 3 ++ alt 0 1 9)++z)) tree=75
  apply path75
  all_goals decide +kernel
private theorem path76 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=true) (h4:f (alt 1 2 5)=false) (h5:f (alt 2 1 4)=false) (h6:f (alt 1 2 3)=true):observe f tree=76:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag76:tag 76=76:=by
  change observe (fun z=>native ((alt 2 1 10 ++ alt 0 1 2)++z)) tree=76
  apply path76
  all_goals decide +kernel
private theorem path77 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=false) (h4:f (alt 2 1 2)=true) (h5:f (alt 1 2 4)=true) (h6:f (alt 2 1 4)=true):observe f tree=77:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag77:tag 77=77:=by
  change observe (fun z=>native ((alt 0 1 6 ++ alt 2 1 7)++z)) tree=77
  apply path77
  all_goals decide +kernel
private theorem path78 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=true) (h4:f (alt 2 0 6)=true) (h5:f (alt 0 2 6)=false) (h6:f (alt 1 2 6)=true):observe f tree=78:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag78:tag 78=78:=by
  change observe (fun z=>native ((alt 0 1 12 ++ alt 2 1 1)++z)) tree=78
  apply path78
  all_goals decide +kernel
private theorem path79 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=true) (h4:f (alt 2 0 6)=true) (h5:f (alt 0 2 6)=true) (h6:f (alt 1 0 5)=false):observe f tree=79:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag79:tag 79=79:=by
  change observe (fun z=>native ((alt 0 2 3 ++ alt 1 0 10)++z)) tree=79
  apply path79
  all_goals decide +kernel
private theorem path80 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=true) (h3:f (alt 0 1 2)=true) (h4:f (alt 1 0 3)=true) (h5:f (alt 1 2 3)=true) (h6:f (alt 2 0 3)=true) (h7:f (alt 2 1 5)=false):observe f tree=80:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag80:tag 80=80:=by
  change observe (fun z=>native ((alt 0 2 12 ++ alt 1 0 1)++z)) tree=80
  apply path80
  all_goals decide +kernel
private theorem path81 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=true) (h4:f (alt 2 0 6)=false) (h5:f (alt 1 0 5)=true) (h6:f (alt 1 2 3)=false):observe f tree=81:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag81:tag 81=81:=by
  change observe (fun z=>native ((alt 1 0 3 ++ alt 2 0 10)++z)) tree=81
  apply path81
  all_goals decide +kernel
private theorem path82 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=true) (h4:f (alt 1 0 8)=false) (h5:f (alt 0 1 7)=true) (h6:f (alt 2 0 8)=false) (h7:f (alt 2 1 12)=true):observe f tree=82:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag82:tag 82=82:=by
  change observe (fun z=>native ((alt 1 0 9 ++ alt 2 0 4)++z)) tree=82
  apply path82
  all_goals decide +kernel
private theorem path83 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=true) (h3:f (alt 0 1 2)=true) (h4:f (alt 1 0 3)=false) (h5:f (alt 2 0 3)=true) (h6:f (alt 1 2 6)=false):observe f tree=83:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag83:tag 83=83:=by
  change observe (fun z=>native ((alt 1 2 3 ++ alt 0 2 10)++z)) tree=83
  apply path83
  all_goals decide +kernel
private theorem path84 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=false) (h3:f (alt 1 2 10)=false) (h4:f (alt 1 2 8)=false) (h5:f (alt 0 2 8)=false) (h6:f (alt 0 1 12)=true):observe f tree=84:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag84:tag 84=84:=by
  change observe (fun z=>native ((alt 1 2 9 ++ alt 0 2 4)++z)) tree=84
  apply path84
  all_goals decide +kernel
private theorem path85 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=true) (h4:f (alt 1 2 5)=false) (h5:f (alt 2 1 4)=true) (h6:f (alt 0 2 5)=true):observe f tree=85:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag85:tag 85=85:=by
  change observe (fun z=>native ((alt 1 2 12 ++ alt 0 2 1)++z)) tree=85
  apply path85
  all_goals decide +kernel
private theorem path86 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=false) (h4:f (alt 0 1 7)=false) (h5:f (alt 1 2 5)=true) (h6:f (alt 0 1 6)=true) (h7:f (alt 2 1 7)=false):observe f tree=86:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag86:tag 86=86:=by
  change observe (fun z=>native ((alt 2 0 3 ++ alt 0 1 10)++z)) tree=86
  apply path86
  all_goals decide +kernel
private theorem path87 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=false) (h4:f (alt 1 0 3)=true) (h5:f (alt 1 0 5)=true) (h6:f (alt 2 1 4)=false):observe f tree=87:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag87:tag 87=87:=by
  change observe (fun z=>native ((alt 2 0 7 ++ alt 0 1 6)++z)) tree=87
  apply path87
  all_goals decide +kernel
private theorem path88 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=true) (h4:f (alt 1 2 7)=false) (h5:f (alt 1 2 6)=false) (h6:f (alt 2 1 5)=true):observe f tree=88:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag88:tag 88=88:=by
  change observe (fun z=>native ((alt 0 1 3 ++ alt 2 1 11)++z)) tree=88
  apply path88
  all_goals decide +kernel
private theorem path89 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=false) (h4:f (alt 2 1 2)=true) (h5:f (alt 1 2 4)=true) (h6:f (alt 2 1 4)=false):observe f tree=89:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag89:tag 89=89:=by
  change observe (fun z=>native ((alt 0 1 6 ++ alt 2 1 8)++z)) tree=89
  apply path89
  all_goals decide +kernel
end MixedLower
