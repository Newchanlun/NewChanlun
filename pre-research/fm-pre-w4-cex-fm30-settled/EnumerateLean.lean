import Chan.Proofs.Fm30SettledStmts

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path Chan.Proofs.KlineBasics

def allBars (n : Nat) : List (Bar (Fin n)) :=
  (List.finRange n).flatMap fun lo =>
    (List.finRange n).filterMap fun hi =>
      if h : lo ≤ hi then some ⟨lo, hi, h⟩ else none

structure Stats where
  hist : Nat := 0
  uniqViol : Nat := 0
  s1Cmp : Nat := 0
  s1BothSomeEq : Nat := 0
  s1BothSomeEqStrict : Nat := 0
  s1BothNone : Nat := 0
  s1PrefSomeFullNone : Nat := 0
  s1PrefNoneFullSome : Nat := 0
  s1BothSomeNeq : Nat := 0
  s2Dis : Nat := 0
  s3Chk : Nat := 0
  s3Fail : Nat := 0
  s4Chk : Nat := 0
  s4B1Fail : Nat := 0
  s4B2Fail : Nat := 0
  s4B3Fail : Nat := 0
  deriving Repr

def checkHist {n : Nat} (p : InitIncludePolicy) (h : History (Bar (Fin n))) (st : Stats) : Stats :=
  let out := klineNormalize p h
  let settled := out.dropLast
  let hlen := h.length
  let lasts := settled.map (fun a => a.source.last)
  let uniqOk := (List.range lasts.length).all fun k =>
    if _ : k + 1 < lasts.length then
      lasts[k]! < lasts[k + 1]!
    else true
  let st := { st with hist := st.hist + 1, uniqViol := st.uniqViol + (if uniqOk then 0 else 1) }

  let prefSettled : Array (List (MergedBar (Fin n))) :=
    Array.ofFn (n := hlen + 1) fun k => (klineNormalize p (h.take k.val)).dropLast

  let st := (List.range (hlen - 1)).foldl (init := st) fun acc i =>
    let lhs := fm30SettledRangeAtEnd p (h.take (i + 2)) i
    let rhs := fm30SettledRangeAtEnd p h i
    let strict := i + 2 < hlen
    match lhs, rhs with
    | none, none =>
      { acc with s1Cmp := acc.s1Cmp + 1, s1BothNone := acc.s1BothNone + 1 }
    | some v1, some v2 =>
      if v1 == v2 then
        { acc with
          s1Cmp := acc.s1Cmp + 1
          s1BothSomeEq := acc.s1BothSomeEq + 1
          s1BothSomeEqStrict := acc.s1BothSomeEqStrict + (if strict then 1 else 0) }
      else
        { acc with s1Cmp := acc.s1Cmp + 1, s1BothSomeNeq := acc.s1BothSomeNeq + 1 }
    | some _, none =>
      { acc with s1Cmp := acc.s1Cmp + 1, s1PrefSomeFullNone := acc.s1PrefSomeFullNone + 1 }
    | none, some _ =>
      { acc with s1Cmp := acc.s1Cmp + 1, s1PrefNoneFullSome := acc.s1PrefNoneFullSome + 1 }

  let st := (List.range hlen).foldl (init := st) fun acc i =>
    let lhs := fm30SettledRangeAtEnd p (h.take (i + 1)) i
    let rhs := fm30SettledRangeAtEnd p h i
    if lhs == rhs then acc else { acc with s2Dis := acc.s2Dis + 1 }

  let st := (List.range (hlen + 1)).foldl (init := st) fun acc k =>
    let xsSettled := prefSettled[k]!
    xsSettled.zipIdx.foldl (init := acc) fun acc2 (a, j) =>
      let ok := settled[j]? == some a
      { acc2 with s3Chk := acc2.s3Chk + 1, s3Fail := acc2.s3Fail + (if ok then 0 else 1) }

  let st := settled.zipIdx.foldl (init := st) fun acc (a, j) =>
    let b1 := a.source.last + 1 < hlen
    let p1 := prefSettled[min (a.source.last + 1) hlen]!
    let b2 := p1[j]?.isNone
    let p2 := prefSettled[min (a.source.last + 2) hlen]!
    let b3 := p2[j]? == some a
    { acc with
      s4Chk := acc.s4Chk + 1
      s4B1Fail := acc.s4B1Fail + (if b1 then 0 else 1)
      s4B2Fail := acc.s4B2Fail + (if b2 then 0 else 1)
      s4B3Fail := acc.s4B3Fail + (if b3 then 0 else 1) }

  st

partial def enumAux {n : Nat} (p : InitIncludePolicy) (bars : List (Bar (Fin n)))
    (maxLen : Nat) (cur : List (Bar (Fin n))) (st : Stats) : Stats :=
  let st := checkHist p cur st
  if cur.length == maxLen then st
  else
    bars.foldl (init := st) fun acc b =>
      enumAux p bars maxLen (cur ++ [b]) acc

def runCase (n maxLen : Nat) (p : InitIncludePolicy) (pName : String) : IO Unit := do
  let bars := allBars n
  let st := enumAux p bars maxLen [] {}
  IO.println s!"Fin {n} len<={maxLen} policy={pName}: hist={st.hist} uniqViol={st.uniqViol} s1Cmp={st.s1Cmp} (bothSome={st.s1BothSomeEq}, strictSome={st.s1BothSomeEqStrict}, bothNone={st.s1BothNone}, pSomeFNone={st.s1PrefSomeFullNone}, pNoneFSome={st.s1PrefNoneFullSome}, neq={st.s1BothSomeNeq}) s2Dis={st.s2Dis} s3Chk={st.s3Chk} s3Fail={st.s3Fail} s4Chk={st.s4Chk} s4Fail=({st.s4B1Fail},{st.s4B2Fail},{st.s4B3Fail})"

def main : IO Unit := do
  let policies : List (InitIncludePolicy × String) := [(⟨.up⟩, "up"), (⟨.down⟩, "down")]
  let configs : List (Nat × Nat) := [(0, 5), (1, 5), (2, 6), (3, 5), (4, 4)]
  for (n, ml) in configs do
    for (p, pn) in policies do
      runCase n ml p pn
