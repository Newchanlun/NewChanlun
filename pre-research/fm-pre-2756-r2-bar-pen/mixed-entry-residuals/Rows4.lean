import LowerData
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace MixedLower
set_option maxHeartbeats 0
set_option maxRecDepth 22000
private theorem path60 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=true) (h4:f (alt 2 0 6)=false) (h5:f (alt 1 0 5)=true) (h6:f (alt 1 2 3)=true):observe f tree=60:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag60:tag 60=60:=by
  change observe (fun z=>native ((alt 1 0 3 ++ alt 2 0 8)++z)) tree=60
  apply path60
  all_goals decide +kernel
private theorem path61 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=true) (h4:f (alt 1 0 8)=true) (h5:f (alt 0 1 9)=true) (h6:f (alt 2 1 12)=true):observe f tree=61:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag61:tag 61=61:=by
  change observe (fun z=>native ((alt 1 0 9 ++ alt 2 0 2)++z)) tree=61
  apply path61
  all_goals decide +kernel
private theorem path62 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=false) (h4:f (alt 0 1 7)=false) (h5:f (alt 1 2 5)=true) (h6:f (alt 0 1 6)=false):observe f tree=62:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag62:tag 62=62:=by
  change observe (fun z=>native ((alt 1 2 3 ++ alt 0 1 8)++z)) tree=62
  apply path62
  all_goals decide +kernel
private theorem path63 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=true) (h4:f (alt 2 0 6)=true) (h5:f (alt 0 2 6)=false) (h6:f (alt 1 2 6)=false):observe f tree=63:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag63:tag 63=63:=by
  change observe (fun z=>native ((alt 1 2 3 ++ alt 0 2 8)++z)) tree=63
  apply path63
  all_goals decide +kernel
private theorem path64 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=false) (h3:f (alt 1 2 10)=false) (h4:f (alt 1 2 8)=true) (h5:f (alt 1 0 11)=true) (h6:f (alt 0 1 12)=true):observe f tree=64:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag64:tag 64=64:=by
  change observe (fun z=>native ((alt 1 2 9 ++ alt 0 2 2)++z)) tree=64
  apply path64
  all_goals decide +kernel
private theorem path65 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=false) (h4:f (alt 0 1 7)=true) (h5:f (alt 0 1 8)=true) (h6:f (alt 1 0 8)=true):observe f tree=65:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag65:tag 65=65:=by
  change observe (fun z=>native ((alt 2 0 3 ++ alt 0 1 8)++z)) tree=65
  apply path65
  all_goals decide +kernel
private theorem path66 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=true) (h4:f (alt 1 2 7)=true) (h5:f (alt 1 2 8)=false) (h6:f (alt 0 1 7)=false) (h7:f (alt 2 1 7)=false):observe f tree=66:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag66:tag 66=66:=by
  change observe (fun z=>native ((alt 2 0 7 ++ alt 0 1 4)++z)) tree=66
  apply path66
  all_goals decide +kernel
private theorem path67 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=false) (h4:f (alt 1 2 10)=false) (h5:f (alt 0 1 9)=false) (h6:f (alt 0 1 7)=false):observe f tree=67:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag67:tag 67=67:=by
  change observe (fun z=>native ((alt 2 0 9 ++ alt 1 2 2)++z)) tree=67
  apply path67
  all_goals decide +kernel
private theorem path68 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=true) (h4:f (alt 1 2 7)=true) (h5:f (alt 1 2 8)=false) (h6:f (alt 0 1 7)=false) (h7:f (alt 2 1 7)=true):observe f tree=68:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag68:tag 68=68:=by
  change observe (fun z=>native ((alt 0 1 3 ++ alt 2 1 9)++z)) tree=68
  apply path68
  all_goals decide +kernel
private theorem path69 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=true) (h4:f (alt 1 2 7)=false) (h5:f (alt 1 2 6)=true) (h6:f (alt 2 1 6)=false):observe f tree=69:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag69:tag 69=69:=by
  change observe (fun z=>native ((alt 0 1 6 ++ alt 2 1 6)++z)) tree=69
  apply path69
  all_goals decide +kernel
private theorem path70 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=false) (h4:f (alt 0 1 7)=false) (h5:f (alt 1 2 5)=false):observe f tree=70:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5]
theorem tag70:tag 70=70:=by
  change observe (fun z=>native ((alt 1 0 3 ++ alt 2 0 9)++z)) tree=70
  apply path70
  all_goals decide +kernel
private theorem path71 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=true) (h4:f (alt 1 0 8)=false) (h5:f (alt 0 1 7)=true) (h6:f (alt 2 0 8)=true):observe f tree=71:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag71:tag 71=71:=by
  change observe (fun z=>native ((alt 1 0 9 ++ alt 2 0 3)++z)) tree=71
  apply path71
  all_goals decide +kernel
private theorem path72 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=true) (h4:f (alt 2 0 6)=false) (h5:f (alt 1 0 5)=false) (h6:f (alt 2 1 7)=false):observe f tree=72:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag72:tag 72=72:=by
  change observe (fun z=>native ((alt 1 2 3 ++ alt 0 2 9)++z)) tree=72
  apply path72
  all_goals decide +kernel
private theorem path73 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=false) (h3:f (alt 1 2 10)=false) (h4:f (alt 1 2 8)=false) (h5:f (alt 0 2 8)=true) (h6:f (alt 1 0 11)=true):observe f tree=73:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag73:tag 73=73:=by
  change observe (fun z=>native ((alt 1 2 9 ++ alt 0 2 3)++z)) tree=73
  apply path73
  all_goals decide +kernel
private theorem path74 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=false) (h4:f (alt 0 1 7)=false) (h5:f (alt 1 2 5)=true) (h6:f (alt 0 1 6)=true) (h7:f (alt 2 1 7)=true):observe f tree=74:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag74:tag 74=74:=by
  change observe (fun z=>native ((alt 2 0 2 ++ alt 0 1 10)++z)) tree=74
  apply path74
  all_goals decide +kernel
end MixedLower
