import LowerData
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace MixedLower
set_option maxHeartbeats 0
set_option maxRecDepth 22000
private theorem path15 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=true) (h4:f (alt 2 1 14)=true) (h5:f (alt 0 1 14)=false) (h6:f (alt 2 0 13)=true):observe f tree=15:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag15:tag 15=15:=by
  change observe (fun z=>native ((alt 0 1 3 ++ alt 2 1 2)++z)) tree=15
  apply path15
  all_goals decide +kernel
private theorem path16 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=false) (h4:f (alt 0 1 12)=true) (h5:f (alt 1 2 13)=false) (h6:f (alt 0 2 13)=true):observe f tree=16:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag16:tag 16=16:=by
  change observe (fun z=>native ((alt 0 2 3 ++ alt 1 0 2)++z)) tree=16
  apply path16
  all_goals decide +kernel
private theorem path17 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=false) (h3:f (alt 1 2 10)=true) (h4:f (alt 0 1 12)=true) (h5:f (alt 0 1 13)=true) (h6:f (alt 0 1 15)=true):observe f tree=17:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag17:tag 17=17:=by
  change observe (fun z=>native ((alt 1 0 3 ++ alt 2 0 2)++z)) tree=17
  apply path17
  all_goals decide +kernel
private theorem path18 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=false) (h4:f (alt 0 1 12)=false) (h5:f (alt 2 1 13)=true) (h6:f (alt 2 1 15)=true) (h7:f (alt 1 2 16)=true):observe f tree=18:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag18:tag 18=18:=by
  change observe (fun z=>native ((alt 1 2 3 ++ alt 0 1 2)++z)) tree=18
  apply path18
  all_goals decide +kernel
private theorem path19 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=false) (h4:f (alt 0 1 12)=false) (h5:f (alt 2 1 13)=true) (h6:f (alt 2 1 15)=true) (h7:f (alt 1 2 16)=false):observe f tree=19:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag19:tag 19=19:=by
  change observe (fun z=>native ((alt 1 2 3 ++ alt 0 2 2)++z)) tree=19
  apply path19
  all_goals decide +kernel
private theorem path20 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=false) (h3:f (alt 1 2 10)=true) (h4:f (alt 0 1 12)=true) (h5:f (alt 0 1 13)=true) (h6:f (alt 0 1 15)=false):observe f tree=20:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag20:tag 20=20:=by
  change observe (fun z=>native ((alt 2 0 3 ++ alt 0 1 2)++z)) tree=20
  apply path20
  all_goals decide +kernel
private theorem path21 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=false) (h4:f (alt 0 1 12)=true) (h5:f (alt 1 2 13)=false) (h6:f (alt 0 2 13)=false):observe f tree=21:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag21:tag 21=21:=by
  change observe (fun z=>native ((alt 2 0 3 ++ alt 1 2 2)++z)) tree=21
  apply path21
  all_goals decide +kernel
private theorem path22 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=false) (h4:f (alt 0 1 12)=true) (h5:f (alt 1 2 13)=true) (h6:f (alt 2 0 13)=true):observe f tree=22:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag22:tag 22=22:=by
  change observe (fun z=>native ((alt 0 1 3 ++ alt 2 1 3)++z)) tree=22
  apply path22
  all_goals decide +kernel
private theorem path23 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=false) (h3:f (alt 1 2 10)=true) (h4:f (alt 0 1 12)=false) (h5:f (alt 0 2 12)=false) (h6:f (alt 2 1 11)=true):observe f tree=23:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag23:tag 23=23:=by
  change observe (fun z=>native ((alt 0 2 2 ++ alt 0 1 4)++z)) tree=23
  apply path23
  all_goals decide +kernel
private theorem path24 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=true) (h3:f (alt 1 2 11)=false) (h4:f (alt 1 2 10)=true) (h5:f (alt 0 1 7)=true) (h6:f (alt 1 0 8)=true) (h7:f (alt 0 1 9)=true):observe f tree=24:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag24:tag 24=24:=by
  change observe (fun z=>native ((alt 1 0 3 ++ alt 2 0 3)++z)) tree=24
  apply path24
  all_goals decide +kernel
private theorem path25 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=false) (h3:f (alt 1 2 10)=false) (h4:f (alt 1 2 8)=true) (h5:f (alt 1 0 11)=false) (h6:f (alt 2 1 9)=true):observe f tree=25:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag25:tag 25=25:=by
  change observe (fun z=>native ((alt 1 2 3 ++ alt 0 2 3)++z)) tree=25
  apply path25
  all_goals decide +kernel
private theorem path26 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=false) (h3:f (alt 1 2 10)=true) (h4:f (alt 0 1 12)=true) (h5:f (alt 0 1 13)=false) (h6:f (alt 1 0 12)=true):observe f tree=26:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag26:tag 26=26:=by
  change observe (fun z=>native ((alt 2 0 2 ++ alt 0 1 4)++z)) tree=26
  apply path26
  all_goals decide +kernel
private theorem path27 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=false) (h3:f (alt 1 2 10)=true) (h4:f (alt 0 1 12)=false) (h5:f (alt 0 2 12)=true) (h6:f (alt 0 1 11)=true):observe f tree=27:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag27:tag 27=27:=by
  change observe (fun z=>native ((alt 2 0 3 ++ alt 1 2 3)++z)) tree=27
  apply path27
  all_goals decide +kernel
private theorem path28 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=true) (h4:f (alt 2 1 14)=false) (h5:f (alt 1 2 13)=false) (h6:f (alt 0 2 13)=true):observe f tree=28:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag28:tag 28=28:=by
  change observe (fun z=>native ((alt 2 1 3 ++ alt 0 1 3)++z)) tree=28
  apply path28
  all_goals decide +kernel
private theorem path29 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=false) (h4:f (alt 0 1 12)=false) (h5:f (alt 2 1 13)=false) (h6:f (alt 1 2 12)=true):observe f tree=29:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag29:tag 29=29:=by
  change observe (fun z=>native ((alt 0 1 3 ++ alt 2 1 4)++z)) tree=29
  apply path29
  all_goals decide +kernel
end MixedLower
