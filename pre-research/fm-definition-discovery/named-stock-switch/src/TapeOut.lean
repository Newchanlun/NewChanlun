import Identity
namespace Switch
open Joint FundFills
def sym : Stock → String | .a=>"甲" | .b=>"乙" | .c=>"丙" | .d=>"丁"
def orderText (o : Option Order) := match o with
  | none=>"—" | some t=>s!"{if t.side=Side.buy then "买" else "卖"}{t.left}@{t.limit}"
def permitText : Option Permit → String | none=>"—" | some r=>s!"{r.seen}:{sym r.src}→{sym r.dst}"
def role : Job → String
  | .oldPair q=>s!"原配对:{q}" | .sellOld r=>"卖旧:"++permitText (some r) | .buyNew r=>"买新:"++permitText (some r)
def flatRecord (x : Slice) := s!"{sym x.name}:{role x.job}:现金{x.state.book.cash}/转出{x.state.book.withdrawn}"
def tsv (xs : List String) := String.intercalate "\t" xs
def printOne (label desk : String) (q : Nat) (p : Quotes) (d : Liquidity) (v : Lane) :=
  let s:=v.now.name;let a:=execute p d v;let b:=a.now.state.book;let o:=v.now.state.live
  let depth:=o.map (fun t=>d s t.side)
  tsv [label,toString q,desk,sym s,role v.now.job,toString v.now.submittedAt,toString (p s),
    orderText o,depth.elim "—" toString,toString (hit p d v),orderText a.now.state.live,
    toString b.cash,toString (inv a .a),toString (inv a .d),toString b.principal,toString b.bought,
    toString b.received,toString b.fees,permitText a.pending,toString (budget a),String.intercalate ";" (a.past.map flatRecord)]
def printPair (label : String) (q : Nat) (d : Liquidity) (x : Pair Lane) :=
  let p:=prices q;let f:=prepare q p x.fast;let s:=prepare q p x.slow
  [printOne label "快" q p d f,printOne label "慢" q p (consume p d f) s]
structure Tick where
  q : Nat
  d : Liquidity
  notice : Option Permit
def replay (label : String) (c : ℚ) (events : List Tick) :=
  let before:=reverseOld (prices 1105) (carried .addFast c)
  (events.foldl (fun acc t =>
    let x:=want t.q t.notice acc.1
    (step t.q (prices t.q) t.d x,acc.2++printPair label t.q t.d x))
    (before,([]:List String))).2
def run (label : String) (c : ℚ) (r : Option Permit) (ab : Nat) (next : List Tick) :=
  replay label c (⟨1105,depths ab 1 0 0,r⟩::next)
def ordinary (aSell dBuy : Nat) : List Tick :=
  [⟨1106,depths 2 aSell 0 0,none⟩,⟨1107,depths 2 2 dBuy 0,none⟩]
def dump :=
  [tsv ["试验","笔","重","当前证券","操作及授权来源","委托发出笔","当前价","原生委托","该证券该侧可用量","实成","余单",
    "可用现金","持甲","持丁","当前证券账本金","本账买额","本账卖额","本账费用","排队许可","本重守恒量","只读旧账(最新在前)"]] ++
  run "两次换股" 142 (some ad) 1 (ordinary 2 2++[⟨1108,ample,none⟩,⟨1109,ample,some da⟩,⟨1110,ample,none⟩,⟨1111,ample,none⟩]) ++
  run "只发现未授权" 142 none 1 (ordinary 2 2) ++
  run "备付117" 117 (some ad) 1 (ordinary 2 2) ++ run "备付116" 116 (some ad) 1 (ordinary 2 2) ++
  run "旧卖深度1" 142 (some ad) 1 (ordinary 1 2++[⟨1108,ample,none⟩]) ++
  run "丁买深度1" 142 (some ad) 1 (ordinary 2 1++[⟨1108,ample,none⟩]) ++
  run "两股同时申买" 142 (some ad) 0 [⟨1106,depths 0 1 0 0,none⟩,⟨1107,depths 1 0 1 0,none⟩,
    ⟨1108,ample,none⟩,⟨1109,ample,none⟩] ++
  run "旧限价继续" 142 (some ad) 1 (ordinary 2 1++[⟨1108,depths 2 2 0 2,none⟩,⟨1109,ample,some da⟩])
def quoteRow (q : Nat) := tsv (toString q :: [Node.root,.group .west,.group .east,.single .a,.single .b,.single .c,.single .d].map
  (fun n=>toString (quote n (q-1))))
end Switch
def main (args : List String) : IO Unit := do
  match args with
  | [fills,prices] =>
    IO.FS.writeFile fills (String.intercalate "\n" Switch.dump++"\n")
    IO.FS.writeFile prices (String.intercalate "\n" ("笔\t指数\t西板\t东板\t甲\t乙\t丙\t丁"::
      (List.range 1111).map (fun j=>Switch.quoteRow (j+1)))++"\n")
  | _=>throw (IO.userError "指定实收账和报价两个 TSV 输出路径")
