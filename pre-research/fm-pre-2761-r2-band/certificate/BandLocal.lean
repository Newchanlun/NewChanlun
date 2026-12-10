import BandDefs
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.InterfaceLaws Chan.Proofs.CanonicalTower ChanLab.Tower R2.CanonDeep R2.RowZero
namespace R2.BandCert
variable {P : Type} [LinearOrder P]
/-- 留下半开块右端的后一段，以保普通 coreBroken 的读数。 -/
theorem classPrefix {xs ys : List (Seg P)} {j i : Nat} {past : List Nat} (hp:xs<+:ys)
 (hj:j<xs.length) : carryClass prm ys past i j=carryClass prm xs past i j := by
 have hlen:=hp.length_le
 have atj:ys[j]?=xs[j]? := by obtain ⟨z,rfl⟩:=hp;exact List.getElem?_append_left hj
 unfold carryClass;rw [seedEq,seedEq]
 cases hs:firstSeedFrom xs i with
 | none =>
   cases ht:firstSeedFrom ys i with
   | none=>rfl
   | some s=>
     have hl:j<s+3:=by
       by_contra! hz
       have eh:=seed_back hp ht (by omega);rw [hs] at eh;contradiction
     simp [hl]
 | some s=>
   rw [firstSeedFrom_prefix hp hs]
   simp only [Option.bind_eq_bind,Option.bind_some]
   have hx:¬ j>xs.length:=by omega
   have hy:¬ j>ys.length:=by omega
   simp only [hx,hy,decide_false,Bool.false_or]
   by_cases hc:s+9≤j
   · rw [window?_prefix hp (show s+9≤xs.length by omega)]
     unfold nineEnd?
     rw [nineAt_prefix hp (show s+9≤xs.length by omega),earlyTimingPullback_prefix hp hj.le,
       extract_prefix hp hj.le,window?_prefix hp hj.le,atj]
   · simp only [hc,decide_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
     rw [earlyTimingPullback_prefix hp hj.le,extract_prefix hp hj.le,window?_prefix hp hj.le,atj]

theorem scorePrefix {xs ys : List (Seg P)} {j i : Nat} {p : List Nat} (hp:xs<+:ys) (hj:j<xs.length) :
 carryScore prm ys p i j = carryScore prm xs p i j := by
 unfold carryScore;rw [classPrefix hp hj]
 have hh:(List.range j).any (fun t=>carryClass prm ys p i t == some 1)=
     (List.range j).any (fun t=>carryClass prm xs p i t == some 1):=by
   apply Bool.eq_iff_iff.mpr
   simp only [List.any_eq_true]
   constructor <;> rintro ⟨t,ht,he⟩ <;> refine ⟨t,ht,?_⟩
   · rw [←classPrefix hp (show t<xs.length by have:=List.mem_range.mp ht;omega)];exact he
   · rw [classPrefix hp (show t<xs.length by have:=List.mem_range.mp ht;omega)];exact he
 rw [hh]

/-- 比较带宽证书用的是起点处截窗的完整 rank/确认函数，而非 19 段等待界。 -/
theorem localPair (xs : List (Seg P)) (p : List Nat) (i j : Nat)
 (hi:i≤j) (hj:j≤xs.length) (h19:j-i≤19) :
 (carryScore prm xs p i j,rule.confirmed 0 xs p i j)=
 (carryScore prm (win xs i 20) p 0 (j-i),rule.confirmed 0 (win xs i 20) [] 0 (j-i)) := by
 have ei:(xs.take i).length=i:=by simp;omega
 have ej:(xs.take i).length+(j-i)=j:=by omega
 have ei':(xs.take i).length+0=i:=by omega
 have a:=scorePre (xs.take i) (xs.drop i) p 0 (j-i)
 have b:=confirm_shift (xs.take i) (xs.drop i) p 0 (j-i)
 rw [List.take_append_drop,ei',ej] at a b
 rw [a,b]
 unfold win
 by_cases hl:(xs.drop i).length≤20
 · rw [List.take_of_length_le hl]
 · have ht:j-i<((xs.drop i).take 20).length:=by rw [List.length_take, Nat.min_eq_left (by omega)];omega
   rw [scorePrefix (List.take_prefix _ _) ht,confirm_local (List.take_prefix _ _) ht.le]

theorem outside (z:Zigzag P) (p:List Nat) (i j:Nat)
 (hn:¬(i≤j ∧ j≤z.val.items.length ∧ j-i≤19)) :
 (carryScore prm z.val.items p i j,rule.confirmed 0 z.val.items p i j)=(none,false) := by
 have hc : rule.confirmed 0 z.val.items p i j=false:=by
   cases h:rule.confirmed 0 z.val.items p i j with
   | false=>rfl
   | true=>exfalso;exact hn ⟨(bounds h).1.le,(bounds h).2,by have:=bounded h;omega⟩
 rw [hc]
 cases hs:carryScore prm z.val.items p i j with
 | none=>rfl
 | some sc=>
   have hh:=carryNine_contracts prm 0 z.val.items p i j (by change (carryScore prm _ _ _ _).isSome = true;simp [hs])
   have n:=carryScore_le_two hs
   exfalso;apply hn;refine ⟨hh.1.le,hh.2,?_⟩
   have eq:sc=0 ∨ sc=1 ∨ sc=2:=by omega
   rcases eq with e|e|e <;> subst sc
   · have a:=zigzag_ordinary_block_length_le_nine z hs;omega
   · exact (zigzag_upgrade_block_length_le_19 z ((carryScore_upgrade_iff _ _ _ _ _).mp (.inl hs))).2
   · exact (zigzag_upgrade_block_length_le_19 z ((carryScore_upgrade_iff _ _ _ _ _).mp (.inr hs))).2
end R2.BandCert
