module

public import ChanLab.Proved.JointLots.Lots

/-! 行与列分别找见证时，所有子集的分数都能实现，仍可能拼不成一张表。 -/

@[expose] public section

namespace ChanLab.JointLots
abbrev Line := List Nat
abbrev Options := List Line
abbrev Table := List Options

/-- 一条线的所有合规拆法。不借用另一条线的任何见证。 -/
def vectors : List (Nat × Nat) → Nat → Options
  | [], q => if q == 0 then [[]] else []
  | (s,d)::tail, q =>
    (List.range ((min d q)/s+1)).flatMap fun k =>
      (vectors tail (q-s*k)).map (s*k :: ·)

def selected (mask : Nat) (xs : Line) :=
  (xs.zipIdx.map fun (x,i) => if mask.testBit i then x else 0).sum

def attainable (mask : Nat) : Table → Nat → Bool
  | [], want => want == 0
  | r::rs, want => r.any fun v =>
    let a := selected mask v
    a ≤ want && attainable mask rs (want-a)

def cuts (v : Table) (q : Line) : Bool :=
  (List.range (2^q.length)).all fun mask => attainable mask v (selected mask q)

/-- 每种整行上每格的值都有相应整列支持；反向同查即不需再删值。 -/
def supported (r c : Table) : Bool :=
  r.zipIdx.all fun (opts,i) => opts.all fun v =>
    v.zipIdx.all fun (x,j) => (c[j]?.getD []).any fun w => w[i]? == some x

/-- rows 在此处取 (步长, 目标股数)，不是手数。fixed 为真时另查每格的双向支持。 -/
def project (rows : List (Nat × Nat)) (ds : Line) (fixed : Bool) : Bool :=
  let rr := rows.map fun (s,q) => vectors (ds.map fun d => (s,d)) q
  let cc := ds.map fun d => vectors rows d
  cuts rr ds && cuts cc (rows.map Prod.snd) &&
    (!fixed || (supported rr cc && supported cc rr))

theorem saturated :
    project [(2,2),(3,12),(4,12)] [5,6,6,9] false = true ∧
    ¬ Pack [5,6,6,9] 0 1 4 3 :=
  ⟨by decide +kernel,cut_pass_but_no_pack⟩

/-- 末行 (1,1) 只记录闲置的一股，实需仍为二股手四手、三股手一手。 -/
theorem stationary :
    project [(2,2),(2,6),(3,3),(1,1)] [3,3,3,3] true = true ∧
    ¬ Pack [3,3,3,3] 0 4 1 0 :=
  ⟨by decide +kernel,support_but_no_pack⟩

end ChanLab.JointLots
