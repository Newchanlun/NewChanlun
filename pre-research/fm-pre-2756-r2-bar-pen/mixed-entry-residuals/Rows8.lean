import LowerData
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace MixedLower
set_option maxHeartbeats 0
set_option maxRecDepth 22000
private theorem path120 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=true) (h3:f (alt 0 1 2)=false) (h4:f [B01,R2.TernObs.Market.E]=true) (h5:f (alt 2 1 3)=false):observe f tree=120:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5]
theorem tag120:tag 120=120:=by
  change observe (fun z=>native ((alt 0 1 3 ++ alt 2 1 14)++z)) tree=120
  apply path120
  all_goals decide +kernel
private theorem path121 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=false) (h4:f (alt 2 1 2)=false) (h5:f []=true) (h6:f [A]=false):observe f tree=121:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag121:tag 121=121:=by
  change observe (fun z=>native ((alt 0 1 6 ++ alt 2 1 11)++z)) tree=121
  apply path121
  all_goals decide +kernel
private theorem path122 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=true) (h3:f (alt 0 1 2)=false) (h4:f [B01,R2.TernObs.Market.E]=false) (h5:f (alt 1 2 6)=true) (h6:f [wide,R2.TernObs.Market.E]=true):observe f tree=122:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag122:tag 122=122:=by
  change observe (fun z=>native ((alt 0 1 12 ++ alt 2 1 5)++z)) tree=122
  apply path122
  all_goals decide +kernel
private theorem path123 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=false) (h4:f (alt 1 0 3)=false) (h5:f []=true) (h6:f [C1]=false):observe f tree=123:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag123:tag 123=123:=by
  change observe (fun z=>native ((alt 0 2 3 ++ alt 1 0 14)++z)) tree=123
  apply path123
  all_goals decide +kernel
private theorem path124 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=true) (h4:f [D,A]=false) (h5:f [wide,A]=true) (h6:f (alt 1 0 6)=true):observe f tree=124:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag124:tag 124=124:=by
  change observe (fun z=>native ((alt 1 2 12 ++ alt 0 2 5)++z)) tree=124
  apply path124
  all_goals decide +kernel
private theorem path125 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=true) (h4:f [D,A]=false) (h5:f [wide,A]=false) (h6:f (alt 0 1 3)=false):observe f tree=125:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag125:tag 125=125:=by
  change observe (fun z=>native ((alt 2 0 13 ++ alt 0 1 4)++z)) tree=125
  apply path125
  all_goals decide +kernel
private theorem path126 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=true) (h4:f [D,A]=false) (h5:f [wide,A]=false) (h6:f (alt 0 1 3)=true) (h7:f (alt 0 1 5)=false):observe f tree=126:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6,h7]
theorem tag126:tag 126=126:=by
  change observe (fun z=>native ((alt 2 0 15 ++ alt 0 1 2)++z)) tree=126
  apply path126
  all_goals decide +kernel
private theorem path127 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=true) (h3:f (alt 0 1 2)=false) (h4:f [B01,R2.TernObs.Market.E]=false) (h5:f (alt 1 2 6)=false) (h6:f (alt 1 2 2)=false):observe f tree=127:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag127:tag 127=127:=by
  change observe (fun z=>native ((alt 0 1 3 ++ alt 2 1 15)++z)) tree=127
  apply path127
  all_goals decide +kernel
private theorem path128 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=false) (h4:f (alt 2 1 2)=false) (h5:f []=false) (h6:f [wide,R2.TernObs.Market.E]=true):observe f tree=128:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag128:tag 128=128:=by
  change observe (fun z=>native ((alt 0 1 6 ++ alt 2 1 12)++z)) tree=128
  apply path128
  all_goals decide +kernel
private theorem path129 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=true) (h3:f (alt 0 1 2)=false) (h4:f [B01,R2.TernObs.Market.E]=false) (h5:f (alt 1 2 6)=true) (h6:f [wide,R2.TernObs.Market.E]=false):observe f tree=129:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag129:tag 129=129:=by
  change observe (fun z=>native ((alt 0 1 12 ++ alt 2 1 6)++z)) tree=129
  apply path129
  all_goals decide +kernel
private theorem path130 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=false) (h4:f [B01]=true) (h5:f [R2.TernObs.Market.E]=true) (h6:f [A]=true):observe f tree=130:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag130:tag 130=130:=by
  change observe (fun z=>native ((alt 2 1 3 ++ alt 0 1 15)++z)) tree=130
  apply path130
  all_goals decide +kernel
private theorem path131 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=false) (h4:f [B01]=true) (h5:f [R2.TernObs.Market.E]=false) (h6:f [C1]=true):observe f tree=131:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag131:tag 131=131:=by
  change observe (fun z=>native ((alt 0 1 3 ++ alt 2 1 16)++z)) tree=131
  apply path131
  all_goals decide +kernel
private theorem path132 (f:List B→Bool) (h0:f (alt 2 0 7)=true) (h1:f (alt 1 0 10)=false) (h2:f (alt 2 1 9)=false) (h3:f (alt 1 2 5)=false) (h4:f (alt 2 1 2)=false) (h5:f []=false) (h6:f [wide,R2.TernObs.Market.E]=false):observe f tree=132:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag132:tag 132=132:=by
  change observe (fun z=>native ((alt 0 1 6 ++ alt 2 1 13)++z)) tree=132
  apply path132
  all_goals decide +kernel
private theorem path133 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=true) (h2:f (alt 1 0 6)=false) (h3:f (alt 0 1 5)=false) (h4:f (alt 1 0 3)=false) (h5:f []=false) (h6:f [wide,A]=false):observe f tree=133:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag133:tag 133=133:=by
  change observe (fun z=>native ((alt 0 2 3 ++ alt 1 0 16)++z)) tree=133
  apply path133
  all_goals decide +kernel
private theorem path134 (f:List B→Bool) (h0:f (alt 2 0 7)=false) (h1:f (alt 0 2 4)=false) (h2:f (alt 2 1 2)=false) (h3:f (alt 1 0 3)=false) (h4:f [B01]=false) (h5:f [wide,R2.TernObs.Market.E]=true) (h6:f []=false):observe f tree=134:=by
  simp [tree,observe,h0,h1,h2,h3,h4,h5,h6]
theorem tag134:tag 134=134:=by
  change observe (fun z=>native ((alt 0 1 6 ++ alt 2 1 14)++z)) tree=134
  apply path134
  all_goals decide +kernel
end MixedLower
