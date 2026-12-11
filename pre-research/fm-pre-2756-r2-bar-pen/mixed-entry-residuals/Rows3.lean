import LowerData
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace MixedLower
set_option maxHeartbeats 0
set_option maxRecDepth 22000
private theorem path45 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=false) (h3:f (alt 1 2 10)=false) (h4:f (alt 1 2 8)=false) (h5:f (alt 0 2 8)=false) (h6:f (alt 0 1 12)=false):observe f tree=45:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag45:tag 45=45:=by
  change observe (fun z=>native ((alt 1 2 3 ++ alt 0 2 6)++z)) tree=45
  apply path45
  all_goals decide +kernel
private theorem path46 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=true) (h4:f (alt 1 0 8)=true) (h5:f (alt 0 1 9)=false) (h6:f (alt 2 0 8)=false):observe f tree=46:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag46:tag 46=46:=by
  change observe (fun z=>native ((alt 2 0 7 ++ alt 0 1 2)++z)) tree=46
  apply path46
  all_goals decide +kernel
private theorem path47 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=false) (h4:f (alt 1 2 10)=false) (h5:f (alt 0 1 9)=true) (h6:f (alt 1 0 8)=false):observe f tree=47:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag47:tag 47=47:=by
  change observe (fun z=>native ((alt 0 1 3 ++ alt 2 1 7)++z)) tree=47
  apply path47
  all_goals decide +kernel
private theorem path48 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=true) (h4:f (alt 1 2 7)=true) (h5:f (alt 1 2 8)=true) (h6:f (alt 2 1 8)=false):observe f tree=48:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag48:tag 48=48:=by
  change observe (fun z=>native ((alt 0 1 6 ++ alt 2 1 4)++z)) tree=48
  apply path48
  all_goals decide +kernel
private theorem path49 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=true) (h4:f (alt 1 2 5)=true) (h5:f (alt 0 1 10)=false) (h6:f (alt 1 0 9)=true):observe f tree=49:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag49:tag 49=49:=by
  change observe (fun z=>native ((alt 0 2 8 ++ alt 0 1 2)++z)) tree=49
  apply path49
  all_goals decide +kernel
private theorem path50 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=false) (h4:f (alt 1 2 10)=true) (h5:f (alt 0 1 7)=false) (h6:f (alt 2 1 10)=true):observe f tree=50:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag50:tag 50=50:=by
  change observe (fun z=>native ((alt 1 0 3 ++ alt 2 0 7)++z)) tree=50
  apply path50
  all_goals decide +kernel
private theorem path51 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=true) (h4:f (alt 1 2 5)=true) (h5:f (alt 0 1 10)=true) (h6:f (alt 0 1 11)=true) (h7:f (alt 1 0 11)=false):observe f tree=51:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag51:tag 51=51:=by
  change observe (fun z=>native ((alt 1 2 3 ++ alt 0 2 7)++z)) tree=51
  apply path51
  all_goals decide +kernel
private theorem path52 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=true) (h4:f (alt 1 0 8)=true) (h5:f (alt 0 1 9)=false) (h6:f (alt 2 0 8)=true):observe f tree=52:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag52:tag 52=52:=by
  change observe (fun z=>native ((alt 2 0 2 ++ alt 0 1 8)++z)) tree=52
  apply path52
  all_goals decide +kernel
private theorem path53 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=false) (h4:f (alt 1 2 10)=true) (h5:f (alt 0 1 7)=false) (h6:f (alt 2 1 10)=false):observe f tree=53:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag53:tag 53=53:=by
  change observe (fun z=>native ((alt 2 0 9 ++ alt 1 2 1)++z)) tree=53
  apply path53
  all_goals decide +kernel
private theorem path54 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=false) (h4:f (alt 1 2 10)=false) (h5:f (alt 0 1 9)=true) (h6:f (alt 1 0 8)=true):observe f tree=54:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag54:tag 54=54:=by
  change observe (fun z=>native ((alt 2 1 3 ++ alt 0 1 7)++z)) tree=54
  apply path54
  all_goals decide +kernel
private theorem path55 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=true) (h4:f (alt 1 2 5)=true) (h5:f (alt 0 1 10)=true) (h6:f (alt 0 1 11)=false):observe f tree=55:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag55:tag 55=55:=by
  change observe (fun z=>native ((alt 2 1 4 ++ alt 0 1 6)++z)) tree=55
  apply path55
  all_goals decide +kernel
private theorem path56 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=true) (h4:f (alt 1 2 7)=true) (h5:f (alt 1 2 8)=true) (h6:f (alt 2 1 8)=true):observe f tree=56:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag56:tag 56=56:=by
  change observe (fun z=>native ((alt 0 1 3 ++ alt 2 1 8)++z)) tree=56
  apply path56
  all_goals decide +kernel
private theorem path57 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=true) (h4:f (alt 1 2 7)=false) (h5:f (alt 1 2 6)=true) (h6:f (alt 2 1 6)=true):observe f tree=57:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag57:tag 57=57:=by
  change observe (fun z=>native ((alt 0 1 6 ++ alt 2 1 5)++z)) tree=57
  apply path57
  all_goals decide +kernel
private theorem path58 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=false) (h4:f (alt 0 1 7)=true) (h5:f (alt 0 1 8)=false) (h6:f (alt 1 0 7)=false):observe f tree=58:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag58:tag 58=58:=by
  change observe (fun z=>native ((alt 0 2 3 ++ alt 1 0 8)++z)) tree=58
  apply path58
  all_goals decide +kernel
private theorem path59 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=true) (h4:f (alt 1 2 5)=true) (h5:f (alt 0 1 10)=false) (h6:f (alt 1 0 9)=false):observe f tree=59:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag59:tag 59=59:=by
  change observe (fun z=>native ((alt 0 2 9 ++ alt 1 0 2)++z)) tree=59
  apply path59
  all_goals decide +kernel
end MixedLower
