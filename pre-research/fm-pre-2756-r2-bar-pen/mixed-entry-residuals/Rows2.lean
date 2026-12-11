import LowerData
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace MixedLower
set_option maxHeartbeats 0
set_option maxRecDepth 22000
private theorem path30 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=false) (h4:f (alt 0 1 12)=false) (h5:f (alt 2 1 13)=true) (h6:f (alt 2 1 15)=false):observe f tree=30:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag30:tag 30=30:=by
  change observe (fun z=>native ((alt 0 2 6 ++ alt 1 0 1)++z)) tree=30
  apply path30
  all_goals decide +kernel
private theorem path31 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=true) (h4:f (alt 1 0 8)=true) (h5:f (alt 0 1 9)=true) (h6:f (alt 2 1 12)=false):observe f tree=31:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag31:tag 31=31:=by
  change observe (fun z=>native ((alt 1 0 3 ++ alt 2 0 4)++z)) tree=31
  apply path31
  all_goals decide +kernel
private theorem path32 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=false) (h3:f (alt 1 2 10)=false) (h4:f (alt 1 2 8)=true) (h5:f (alt 1 0 11)=false) (h6:f (alt 2 1 9)=false):observe f tree=32:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag32:tag 32=32:=by
  change observe (fun z=>native ((alt 1 2 3 ++ alt 0 1 4)++z)) tree=32
  apply path32
  all_goals decide +kernel
private theorem path33 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=false) (h3:f (alt 1 2 10)=false) (h4:f (alt 1 2 8)=true) (h5:f (alt 1 0 11)=true) (h6:f (alt 0 1 12)=false):observe f tree=33:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag33:tag 33=33:=by
  change observe (fun z=>native ((alt 1 2 3 ++ alt 0 2 4)++z)) tree=33
  apply path33
  all_goals decide +kernel
private theorem path34 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=false) (h4:f (alt 0 1 12)=false) (h5:f (alt 2 1 13)=false) (h6:f (alt 1 2 12)=false):observe f tree=34:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag34:tag 34=34:=by
  change observe (fun z=>native ((alt 0 1 3 ++ alt 2 1 5)++z)) tree=34
  apply path34
  all_goals decide +kernel
private theorem path35 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=false) (h4:f (alt 1 2 10)=true) (h5:f (alt 0 1 7)=true) (h6:f (alt 1 0 8)=true) (h7:f (alt 0 1 9)=false):observe f tree=35:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag35:tag 35=35:=by
  change observe (fun z=>native ((alt 0 1 6 ++ alt 2 1 2)++z)) tree=35
  apply path35
  all_goals decide +kernel
private theorem path36 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=false) (h4:f (alt 1 2 10)=true) (h5:f (alt 0 1 7)=true) (h6:f (alt 1 0 8)=false):observe f tree=36:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag36:tag 36=36:=by
  change observe (fun z=>native ((alt 1 0 3 ++ alt 2 0 5)++z)) tree=36
  apply path36
  all_goals decide +kernel
private theorem path37 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=false) (h3:f (alt 1 2 10)=false) (h4:f (alt 1 2 8)=false) (h5:f (alt 0 2 8)=true) (h6:f (alt 1 0 11)=false):observe f tree=37:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag37:tag 37=37:=by
  change observe (fun z=>native ((alt 1 2 3 ++ alt 0 2 5)++z)) tree=37
  apply path37
  all_goals decide +kernel
private theorem path38 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=false) (h3:f (alt 1 2 10)=true) (h4:f (alt 0 1 12)=false) (h5:f (alt 0 2 12)=true) (h6:f (alt 0 1 11)=false):observe f tree=38:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag38:tag 38=38:=by
  change observe (fun z=>native ((alt 2 0 2 ++ alt 0 1 6)++z)) tree=38
  apply path38
  all_goals decide +kernel
private theorem path39 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=false) (h3:f (alt 1 2 10)=true) (h4:f (alt 0 1 12)=true) (h5:f (alt 0 1 13)=false) (h6:f (alt 1 0 12)=false):observe f tree=39:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag39:tag 39=39:=by
  change observe (fun z=>native ((alt 2 1 3 ++ alt 0 1 5)++z)) tree=39
  apply path39
  all_goals decide +kernel
private theorem path40 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=false) (h3:f (alt 1 2 10)=true) (h4:f (alt 0 1 12)=false) (h5:f (alt 0 2 12)=false) (h6:f (alt 2 1 11)=false):observe f tree=40:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag40:tag 40=40:=by
  change observe (fun z=>native ((alt 0 1 3 ++ alt 2 1 6)++z)) tree=40
  apply path40
  all_goals decide +kernel
private theorem path41 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=false) (h4:f (alt 1 2 10)=false) (h5:f (alt 0 1 9)=false) (h6:f (alt 0 1 7)=true):observe f tree=41:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag41:tag 41=41:=by
  change observe (fun z=>native ((alt 0 1 6 ++ alt 2 1 3)++z)) tree=41
  apply path41
  all_goals decide +kernel
private theorem path42 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=true) (h4:f (alt 1 2 7)=true) (h5:f (alt 1 2 8)=false) (h6:f (alt 0 1 7)=true):observe f tree=42:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag42:tag 42=42:=by
  change observe (fun z=>native ((alt 0 2 3 ++ alt 1 0 6)++z)) tree=42
  apply path42
  all_goals decide +kernel
private theorem path43 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=true) (h4:f (alt 1 0 8)=false) (h5:f (alt 0 1 7)=true) (h6:f (alt 2 0 8)=false) (h7:f (alt 2 1 12)=false):observe f tree=43:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag43:tag 43=43:=by
  change observe (fun z=>native ((alt 1 0 3 ++ alt 2 0 6)++z)) tree=43
  apply path43
  all_goals decide +kernel
private theorem path44 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=false) (h4:f (alt 0 1 7)=true) (h5:f (alt 0 1 8)=false) (h6:f (alt 1 0 7)=true):observe f tree=44:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag44:tag 44=44:=by
  change observe (fun z=>native ((alt 1 2 3 ++ alt 0 1 6)++z)) tree=44
  apply path44
  all_goals decide +kernel
end MixedLower
