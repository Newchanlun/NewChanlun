import Local
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Level
open Chan.Proofs.CenterBasics Chan.Proofs.Fm10bExpandBranch
open Chan.Audit.Separation.Fm60bLegacyTally
namespace R2.Event60
variable {P : Type _} [LinearOrder P]
def triple (h:ScanHit P) := (h.k,h.side,classifyHit h.z h.k)
theorem classified (z:Center P) (i:Nat) : classifyHit z i=.formal ↔ z.start+3≤i ∧ i≤z.stop := by
 unfold classifyHit;split_ifs <;> simp_all
private theorem expandRange (a n:Nat) : (List.range (n+1)).map (a+·) =
 a::(List.range n).map (fun i=>a+1+i) := by
 rw [List.range_succ_eq_map,List.map_cons,List.map_map]
 simp only [Nat.add_zero,Function.comp_def,List.cons.injEq,true_and]
 congr 1;funext i;omega

theorem twoSlots {xs:List (Seg P)} {z:Center P} {s:Seg P}
 (cov:xs.extract z.start z.stop=z.cover) (hn:xs[z.stop]?=some s) (ne:¬z.extendsWith s) (k:Nat) (d:Dir) :
 (((List.range (xs.length-(z.stop-1))).map (z.stop-1+·)).findSome? (step xs z)).map triple=some (k,d,.formal)
 ↔ z.departureIndex? d xs=some k := by
 let a:=z.stop-1
 let b:=z.stop
 have sg0:=sg z
 have ab:a+1=b:=by dsimp [a,b];omega
 have bound:b<xs.length:=(List.getElem?_eq_some_iff.mp hn).1
 have hh:xs.length-a=(xs.length-a-2)+2:=by omega
 let tail:=(List.range (xs.length-a-2)).map (fun i=>b+1+i)
 have spl:(List.range (xs.length-a)).map (a+·)=a::b::tail:=by
   conv_lhs=>rw [hh,expandRange,ab,expandRange]
 have sa:∀ e,(step xs z a).map (·.side)=some e ↔ z.thirdShapeAt e xs a=true :=
   slot cov hn ne (Or.inl ab)
 have sb:∀ e,(step xs z b).map (·.side)=some e ↔ z.thirdShapeAt e xs b=true :=
   slot cov hn ne (Or.inr rfl)
 have noneTail : ¬ ((tail.findSome? (step xs z)).map triple=some (k,d,.formal)) := by
   intro ht;obtain ⟨h,hf,eq⟩:=Option.map_eq_some_iff.mp ht
   obtain ⟨i,hi,hs⟩:=List.exists_of_findSome?_eq_some hf
   obtain ⟨j,_,rfl⟩:=List.mem_map.mp hi
   have ix:=stepId hs
   have hc:classifyHit h.z h.k=.formal:=congrArg (fun p=>p.2.2) eq
   obtain ⟨_,hb⟩:= (classified _ _).mp hc
   rw [ix.1,ix.2] at hb;dsimp [b] at hb;omega
 have dep : z.departureIndex? d xs=some k ↔
     z.start+3≤k ∧ ((k=a ∧ z.thirdShapeAt d xs a=true) ∨
      (k=b ∧ z.thirdShapeAt d xs a=false ∧ z.thirdShapeAt d xs b=true)) := by
   rw [departureIndex?_eq_some_iff,thirdAt_iff]
   constructor
   · rintro ⟨hle,sh,h|⟨h,prev⟩⟩
     · have ka:k=a:=by dsimp [a];omega
       exact ⟨hle,Or.inl ⟨ka,ka ▸ sh⟩⟩
     · exact ⟨hle,Or.inr ⟨h,prev,by simpa [b,←h] using sh⟩⟩
   · rintro ⟨hle,⟨rfl,hp⟩|⟨rfl,prev,hp⟩⟩
     · exact ⟨hle,hp,Or.inl ab⟩
     · exact ⟨hle,hp,Or.inr ⟨rfl,prev⟩⟩
 change ((List.findSome? _ ((List.range (xs.length-a)).map (a+·))).map triple)=_ ↔ _
 rw [spl,dep,List.findSome?_cons]
 cases ha:step xs z a with
 | some u=>
   have ha':z.thirdShapeAt u.side xs a=true := (sa _).mp (by rw [ha];rfl)
   have ca:=stepId ha
   have sd:z.thirdShapeAt d xs a=true ↔ u.side=d := by rw [←sa,ha];simp
   change some (triple u)=some _ ↔ _
   simp only [Option.some.injEq,triple,Prod.mk.injEq,ca,classified]
   constructor
   · rintro ⟨rfl,he,ge,_⟩;exact ⟨ge,Or.inl ⟨rfl,sd.mpr he⟩⟩
   · rintro ⟨ge,⟨rfl,h⟩|⟨rfl,prev,h⟩⟩
     · exact ⟨rfl,sd.mp h,ge,by dsimp [a];omega⟩
     · have e:=sameSide ha' h
       rw [sd.mpr e] at prev;contradiction
 | none=>
   have na:z.thirdShapeAt d xs a=false := by
     cases he:z.thirdShapeAt d xs a with
     | false=>rfl
     | true=>have bad:=(sa d).mpr he;rw [ha] at bad;contradiction
   change (List.findSome? _ (b::tail)).map triple=_ ↔ _
   rw [List.findSome?_cons]
   cases hb:step xs z b with
   | some v=>
     have cb:=stepId hb
     have sd:z.thirdShapeAt d xs b=true ↔ v.side=d := by rw [←sb,hb];simp
     change some (triple v)=some _ ↔ _
     simp only [Option.some.injEq,triple,Prod.mk.injEq,cb,classified,na,Bool.false_eq_true, and_false,false_or,true_and,sd]
     dsimp [b] at *;constructor
     · rintro ⟨rfl,e,_⟩;exact ⟨sg0,rfl,e⟩
     · rintro ⟨_,rfl,e⟩;exact ⟨rfl,e,sg0,le_rfl⟩
   | none=>
     have nb:z.thirdShapeAt d xs b=false := by
       cases he:z.thirdShapeAt d xs b with
       | false=>rfl
       | true=>have bad:=(sb d).mpr he;rw [hb] at bad;contradiction
     simpa only [na,nb,Bool.false_eq_true,and_false,or_false,iff_false] using noneTail
private theorem window_start_stop {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (hw : Center.window? xs i j = some z) :
    z.start = i ∧ z.stop = j ∧ j ≤ xs.length ∧ xs.extract z.start z.stop = z.cover := by
  unfold Center.window? at hw
  split at hw
  · simp at hw
  · rename_i hle
    have hj : j ≤ xs.length := Nat.not_lt.mp hle
    cases he : xs.extract i j with
    | nil => simp [he] at hw
    | cons a r1 =>
      cases r1 with
      | nil => simp [he] at hw
      | cons b r2 =>
        cases r2 with
        | nil => simp [he] at hw
        | cons c tail =>
          rw [he] at hw; dsimp only at hw
          split at hw
          · rename_i hseed
            split at hw
            · rename_i hext
              cases hw
              have hlen : (a :: b :: c :: tail).length = j - i := by
                have hex : (xs.extract i j).length = min j xs.length - i := by
                  simp [List.extract]; omega
                rw [← he, hex, Nat.min_eq_left hj]
              have hst : (Center.mk i a b c tail hseed hext).stop = j := by
                simp only [Center.stop, Center.cover, List.length_cons] at hlen ⊢
                omega
              exact ⟨rfl, hst, hj, by simpa [hst, Center.cover] using he⟩
            · simp at hw
          · simp at hw

theorem legacy_formal_iff_departure (xs : List (Seg P)) (n k : Nat) (d : Dir) :
    ((legacyScanHit? xs n).map fun h => (h.k,h.side,classifyHit h.z h.k))=some (k,d,.formal) ↔
      ((Center.window? xs n (n+extRun xs n)).bind fun z => z.departureIndex? d xs)=some k := by
 unfold legacyScanHit?
 change ((do
    let z ← Center.window? xs n (n+extRun xs n)
    let s ← xs[z.stop]?
    if decide (z.extendsWith s) then none else
       ((List.range (xs.length-(z.stop-1))).map (z.stop-1+·)).findSome? (step xs z)).map triple)=_ ↔ _
 cases hw:Center.window? xs n (n+extRun xs n) with
 | none=>simp
 | some z=>
   have cov:xs.extract z.start z.stop=z.cover:=(window_start_stop hw).2.2.2
   simp only [Bind.bind,Option.bind]
   cases hn:xs[z.stop]? with
   | none=>
     simp only [Option.map_none,reduceCtorEq,false_iff]
     intro h;obtain ⟨s,hs,_⟩:=shapeNear (thirdAt_imp_thirdShapeAt ((departureIndex?_eq_some_iff _ _ _ _).mp h))
     rw [hn] at hs;contradiction
   | some s=>
     by_cases he:z.extendsWith s
     · simp [he];intro h
       obtain ⟨t,ht,ht'⟩:=shapeNear (thirdAt_imp_thirdShapeAt ((departureIndex?_eq_some_iff _ _ _ _).mp h))
       rw [hn] at ht;cases ht
       have lo:=(Chan.Proofs.OrderIntervals.overlaps_iff_lo_le_hi _ _).mp he
       cases d with
       | up=>exact (not_lt_of_ge lo.2) ht'
       | down=>exact (not_lt_of_ge lo.1) ht'
     · simpa [he] using twoSlots cov hn he k d
#print axioms legacy_formal_iff_departure
end R2.Event60
