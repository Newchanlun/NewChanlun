import LowerData
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace MixedLower
set_option maxHeartbeats 0
set_option maxRecDepth 22000
private theorem path105 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=true) (h3:f (alt 0 1 2)=false) (h4:f [B01,R2.TernObs.Market.E]=true) (h5:f (alt 2 1 3)=true) (h6:f (alt 2 1 7)=false):observe f tree=105:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag105:tag 105=105:=by
  change observe (fun z=>native ((alt 0 2 12 ++ alt 1 0 3)++z)) tree=105
  apply path105
  all_goals decide +kernel
private theorem path106 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=true) (h4:f [D,A]=false) (h5:f [wide,A]=true) (h6:f (alt 1 0 6)=false):observe f tree=106:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag106:tag 106=106:=by
  change observe (fun z=>native ((alt 1 0 3 ++ alt 2 0 12)++z)) tree=106
  apply path106
  all_goals decide +kernel
private theorem path107 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=true) (h3:f (alt 0 1 2)=false) (h4:f [B01,R2.TernObs.Market.E]=false) (h5:f (alt 1 2 6)=false) (h6:f (alt 1 2 2)=true):observe f tree=107:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag107:tag 107=107:=by
  change observe (fun z=>native ((alt 1 2 3 ++ alt 0 2 12)++z)) tree=107
  apply path107
  all_goals decide +kernel
private theorem path108 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=true) (h3:f (alt 0 1 9)=true) (h4:f (alt 1 2 5)=false) (h5:f (alt 2 1 4)=false) (h6:f (alt 1 2 3)=false):observe f tree=108:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag108:tag 108=108:=by
  change observe (fun z=>native ((alt 1 2 12 ++ alt 0 2 3)++z)) tree=108
  apply path108
  all_goals decide +kernel
private theorem path109 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=false) (h4:f (alt 1 0 3)=true) (h5:f (alt 1 0 5)=true) (h6:f (alt 2 1 4)=true) (h7:f (alt 2 1 7)=false):observe f tree=109:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag109:tag 109=109:=by
  change observe (fun z=>native ((alt 2 0 3 ++ alt 0 1 12)++z)) tree=109
  apply path109
  all_goals decide +kernel
private theorem path110 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=true) (h4:f [D,A]=true) (h5:f (alt 0 1 5)=true) (h6:f (alt 0 1 7)=false):observe f tree=110:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag110:tag 110=110:=by
  change observe (fun z=>native ((alt 2 0 12 ++ alt 1 2 3)++z)) tree=110
  apply path110
  all_goals decide +kernel
private theorem path111 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=true) (h4:f [D,A]=true) (h5:f (alt 0 1 5)=false) (h6:f (alt 0 1 3)=true):observe f tree=111:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag111:tag 111=111:=by
  change observe (fun z=>native ((alt 2 0 13 ++ alt 0 1 2)++z)) tree=111
  apply path111
  all_goals decide +kernel
private theorem path112 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=false) (h4:f (alt 2 1 2)=true) (h5:f (alt 1 2 4)=false) (h6:f (alt 1 0 3)=false):observe f tree=112:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag112:tag 112=112:=by
  change observe (fun z=>native ((alt 0 1 3 ++ alt 2 1 13)++z)) tree=112
  apply path112
  all_goals decide +kernel
private theorem path113 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=false) (h4:f (alt 2 1 2)=false) (h5:f []=true) (h6:f [A]=true):observe f tree=113:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag113:tag 113=113:=by
  change observe (fun z=>native ((alt 0 1 6 ++ alt 2 1 10)++z)) tree=113
  apply path113
  all_goals decide +kernel
private theorem path114 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=true) (h3:f (alt 0 1 2)=false) (h4:f [B01,R2.TernObs.Market.E]=true) (h5:f (alt 2 1 3)=true) (h6:f (alt 2 1 7)=true):observe f tree=114:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag114:tag 114=114:=by
  change observe (fun z=>native ((alt 0 1 12 ++ alt 2 1 4)++z)) tree=114
  apply path114
  all_goals decide +kernel
private theorem path115 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=false) (h4:f [B01]=true) (h5:f [R2.TernObs.Market.E]=false) (h6:f [C1]=false):observe f tree=115:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag115:tag 115=115:=by
  change observe (fun z=>native ((alt 0 2 12 ++ alt 1 0 4)++z)) tree=115
  apply path115
  all_goals decide +kernel
private theorem path116 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=false) (h4:f [B01]=false) (h5:f [wide,R2.TernObs.Market.E]=true) (h6:f []=true):observe f tree=116:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag116:tag 116=116:=by
  change observe (fun z=>native ((alt 1 0 3 ++ alt 2 0 13)++z)) tree=116
  apply path116
  all_goals decide +kernel
private theorem path117 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=true) (h3:f (alt 0 1 2)=true) (h4:f (alt 1 0 3)=false) (h5:f (alt 2 0 3)=false) (h6:f (alt 2 1 7)=true):observe f tree=117:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag117:tag 117=117:=by
  change observe (fun z=>native ((alt 1 0 12 ++ alt 2 0 4)++z)) tree=117
  apply path117
  all_goals decide +kernel
private theorem path118 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=true) (h3:f (alt 0 1 2)=true) (h4:f (alt 1 0 3)=true) (h5:f (alt 1 2 3)=false) (h6:f (alt 0 1 7)=true):observe f tree=118:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag118:tag 118=118:=by
  change observe (fun z=>native ((alt 1 2 12 ++ alt 0 2 4)++z)) tree=118
  apply path118
  all_goals decide +kernel
private theorem path119 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=false) (h4:f (alt 1 0 3)=true) (h5:f (alt 1 0 5)=false) (h6:f (alt 1 2 3)=false):observe f tree=119:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag119:tag 119=119:=by
  change observe (fun z=>native ((alt 2 1 3 ++ alt 0 1 13)++z)) tree=119
  apply path119
  all_goals decide +kernel
end MixedLower
