import Original
open ChanLab.Fin.Xidx
namespace Multi.Fast
set_option maxRecDepth 160000
set_option maxHeartbeats 0
private theorem orig (v : List ℚ) (xs : List ℤ) (hv : v.length=242) (h : v = xs.map money) (i : Tick) :
    v.get (i.cast hv.symm) = money (src xs i) := by
  have hx : i.val < xs.length := by rw [h,List.length_map] at hv; rw [hv]; exact i.isLt
  change v[i.val]'_ = money (xs.getD i.val 0)
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx,Option.getD_some]
  subst v; rw [List.getElem_map]
theorem tapeAt (w : ℚ) (i : Tick) : tape w i = w*money (src rawP i)+(1-w)*money (src rawQ i) := by
  unfold tape atP atQ; rw [orig _ _ (sync .a).1 origP,orig _ _ (sync .a).2.1 origQ]
private theorem readMix (w : ℚ) (xs : List ℤ) (len : xs.length=242)
    (eqs : xs.map money = rawP.zipWith (fun x y => w*money x+(1-w)*money y) rawQ) (i : Tick) :
    money (src xs i)=tape w i := by
  have ex := congrArg (fun l : List ℚ => l[i.val]?) eqs
  have hx : i.val < xs.length := len.symm ▸ i.isLt
  have hp : i.val < rawP.length := i.isLt
  have hq : i.val < rawQ.length := i.isLt
  simp only [List.getElem?_map,List.getElem?_zipWith,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hp,
    List.getElem?_eq_getElem hq,Option.map_some] at ex
  rw [tapeAt]; simpa only [src,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hp,
    List.getElem?_eq_getElem hq,Option.getD_some] using Option.some.inj ex
theorem halfEq : ∀ i : Tick, money (src half i) = tape (1/2) i := readMix (1/2) half rfl (by decide +kernel)
theorem leftEq : ∀ i : Tick, money (src left i) = tape (7/20) i := readMix (7/20) left rfl (by decide +kernel)
theorem rightEq : ∀ i : Tick, money (src right i) = tape (3/5) i := readMix (3/5) right rfl (by decide +kernel)
theorem avgEq : ∀ i : Tick, money (src avg i) = tape (19/40) i := readMix (19/40) avg rfl (by decide +kernel)
end Multi.Fast
