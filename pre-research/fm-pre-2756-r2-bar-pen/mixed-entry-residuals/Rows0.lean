import LowerData
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace MixedLower
set_option maxHeartbeats 0
set_option maxRecDepth 22000
private theorem path0 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=false) (h4:f (alt 1 0 3)=false) (h5:f []=false) (h6:f [wide,A]=true):observe f tree=0:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag0:tag 0=0:=by
  change observe (fun z=>native ((alt 0 2 3 ++ alt 0 1 16)++z)) tree=0
  apply path0
  all_goals decide +kernel
private theorem path1 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=false) (h4:f (alt 1 0 3)=false) (h5:f []=true) (h6:f [C1]=true) (h7:f (alt 0 1 2)=false):observe f tree=1:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag1:tag 1=1:=by
  change observe (fun z=>native ((alt 0 2 9 ++ alt 0 1 10)++z)) tree=1
  apply path1
  all_goals decide +kernel
private theorem path2 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=false) (h4:f (alt 1 0 3)=true) (h5:f (alt 1 0 5)=false) (h6:f (alt 1 2 3)=true):observe f tree=2:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag2:tag 2=2:=by
  change observe (fun z=>native ((alt 0 2 11 ++ alt 0 1 8)++z)) tree=2
  apply path2
  all_goals decide +kernel
private theorem path3 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=false) (h4:f [B01]=false) (h5:f [wide,R2.TernObs.Market.E]=false) (h6:f [D,A]=true):observe f tree=3:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag3:tag 3=3:=by
  change observe (fun z=>native ((alt 1 2 3 ++ alt 0 1 16)++z)) tree=3
  apply path3
  all_goals decide +kernel
private theorem path4 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=true) (h4:f [D,A]=false) (h5:f [wide,A]=false) (h6:f (alt 0 1 3)=true) (h7:f (alt 0 1 5)=true):observe f tree=4:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag4:tag 4=4:=by
  change observe (fun z=>native ((alt 1 2 11 ++ alt 0 1 8)++z)) tree=4
  apply path4
  all_goals decide +kernel
private theorem path5 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=false) (h4:f [B01]=true) (h5:f [R2.TernObs.Market.E]=true) (h6:f [A]=false):observe f tree=5:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag5:tag 5=5:=by
  change observe (fun z=>native ((alt 2 0 3 ++ alt 0 1 16)++z)) tree=5
  apply path5
  all_goals decide +kernel
private theorem path6 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=true) (h4:f [D,A]=true) (h5:f (alt 0 1 5)=false) (h6:f (alt 0 1 3)=false):observe f tree=6:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag6:tag 6=6:=by
  change observe (fun z=>native ((alt 2 0 5 ++ alt 0 1 14)++z)) tree=6
  apply path6
  all_goals decide +kernel
private theorem path7 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=false) (h4:f [B01]=false) (h5:f [wide,R2.TernObs.Market.E]=false) (h6:f [D,A]=false):observe f tree=7:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag7:tag 7=7:=by
  change observe (fun z=>native ((alt 2 0 7 ++ alt 0 1 12)++z)) tree=7
  apply path7
  all_goals decide +kernel
private theorem path8 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=true) (h4:f (alt 2 1 14)=true) (h5:f (alt 0 1 14)=true) (h6:f (alt 1 0 15)=false):observe f tree=8:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag8:tag 8=8:=by
  change observe (fun z=>native ((alt 0 1 3 ++ alt 2 1 1)++z)) tree=8
  apply path8
  all_goals decide +kernel
private theorem path9 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=true) (h4:f (alt 2 1 14)=true) (h5:f (alt 0 1 14)=false) (h6:f (alt 2 0 13)=false):observe f tree=9:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag9:tag 9=9:=by
  change observe (fun z=>native ((alt 0 2 2 ++ alt 0 1 2)++z)) tree=9
  apply path9
  all_goals decide +kernel
private theorem path10 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=true) (h4:f (alt 2 1 14)=false) (h5:f (alt 1 2 13)=false) (h6:f (alt 0 2 13)=false):observe f tree=10:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag10:tag 10=10:=by
  change observe (fun z=>native ((alt 1 0 3 ++ alt 2 0 1)++z)) tree=10
  apply path10
  all_goals decide +kernel
private theorem path11 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=false) (h4:f (alt 0 1 12)=true) (h5:f (alt 1 2 13)=true) (h6:f (alt 2 0 13)=false):observe f tree=11:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag11:tag 11=11:=by
  change observe (fun z=>native ((alt 1 2 3 ++ alt 0 2 1)++z)) tree=11
  apply path11
  all_goals decide +kernel
private theorem path12 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=true) (h4:f (alt 2 1 14)=false) (h5:f (alt 1 2 13)=true) (h6:f (alt 0 2 13)=true):observe f tree=12:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag12:tag 12=12:=by
  change observe (fun z=>native ((alt 2 0 2 ++ alt 0 1 2)++z)) tree=12
  apply path12
  all_goals decide +kernel
private theorem path13 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=true) (h4:f (alt 2 1 14)=false) (h5:f (alt 1 2 13)=true) (h6:f (alt 0 2 13)=false):observe f tree=13:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag13:tag 13=13:=by
  change observe (fun z=>native ((alt 2 0 3 ++ alt 1 2 1)++z)) tree=13
  apply path13
  all_goals decide +kernel
private theorem path14 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=true) (h2:f (alt 2 1 12)=true) (h3:f (alt 1 0 13)=true) (h4:f (alt 2 1 14)=true) (h5:f (alt 0 1 14)=true) (h6:f (alt 1 0 15)=true):observe f tree=14:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag14:tag 14=14:=by
  change observe (fun z=>native ((alt 2 1 3 ++ alt 0 1 1)++z)) tree=14
  apply path14
  all_goals decide +kernel
end MixedLower
