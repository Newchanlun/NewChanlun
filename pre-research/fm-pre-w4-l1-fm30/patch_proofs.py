#!/usr/bin/env python3
import re
from pathlib import Path

p = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm30/KlineBasics.lean")
text = p.read_text(encoding="utf-8")

def replace_exact(src: str, old: str, new: str, label: str) -> str:
    assert old in src, f"Missing target for {label}"
    assert src.count(old) == 1, f"Non-unique target for {label}: {src.count(old)}"
    return src.replace(old, new, 1)

# 1. normTurn line 59
text = replace_exact(
    text,
    "  · simp [normAligns, hu.2, hu]",
    "  · simp only [normAligns, hu.2, ↓reduceIte]\n    exact hu",
    "normTurn",
)

# 2. loopState_dirInv line 173
text = replace_exact(
    text,
    "    · rename_i hn\n      apply ih\n      simpa [dirInv, MergedBar.singleton] using normTurn a (.singleton b i) hn",
    "    · rename_i hn\n      apply ih\n      by_cases hu : a.range.hi < b.hi <;>\n        simpa [dirInv, MergedBar.singleton, hu] using normTurn a (.singleton b i) hn",
    "loopState_dirInv",
)

# 3. loop_of_inclusionFree line 191-195
text = replace_exact(
    text,
    """  | cons y ys ih =>
    obtain ⟨hxy, htail⟩ := List.isChain_cons_cons.mp h
    simp only [klineNormalize.loop, MergedBar.singleton, hxy, ↓reduceIte]
    rw [ih (k + 1) _ (MergedBar.singleton x k :: doneRev) y htail]
    simp [List.zipIdx_cons, List.append_assoc]""",
    """  | cons y ys ih =>
    obtain ⟨hxy, htail⟩ := List.isChain_cons_cons.mp h
    have hxy' : ¬ hasInclusion (MergedBar.singleton x k).range y := hxy
    simp only [klineNormalize.loop, hxy', ↓reduceIte]
    rw [ih (k + 1) _ (MergedBar.singleton x k :: doneRev) y htail]
    simp [List.zipIdx_cons, List.append_assoc]""",
    "loop_of_inclusionFree",
)

# 4. map_range_singleton_zipIdx
text = replace_exact(
    text,
    """  | cons x xs ih =>
    simp [List.zipIdx_cons, MergedBar.singleton, ih]""",
    """  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.map_cons, MergedBar.singleton, ih]""",
    "map_range_singleton_zipIdx",
)

# 5. loop_rawCount_sum unused Nat.add_comm
text = replace_exact(
    text,
    "    simp [klineNormalize.loop, List.map_reverse, List.sum_reverse, Nat.add_comm]",
    "    simp [klineNormalize.loop, List.map_reverse, List.sum_reverse]",
    "loop_rawCount_sum",
)

# 6. loop_head_source
text = replace_exact(
    text,
    """      | cons d ds =>
        have hne : (d :: ds).reverse ≠ [] := by simp
        simp only [List.reverse_cons, List.head?_append_of_ne_nil _ hne] at hh
        exact h0 h (by simpa [List.reverse_cons, List.head?_append_of_ne_nil _ hne] using hh)
    · apply ih (i + 1) _ (a :: doneRev) (.singleton b i) rfl
      intro h hh
      have hne : (a :: doneRev).reverse ≠ [] := by simp
      simp only [List.reverse_cons, List.head?_append_of_ne_nil _ hne] at hh
      exact h0 h hh""",
    """      | cons d ds =>
        have hne : (d :: ds).reverse ≠ [] := by simp
        rw [List.reverse_cons, List.head?_append_of_ne_nil hne] at hh
        exact h0 h (by rwa [List.reverse_cons, List.head?_append_of_ne_nil hne])
    · apply ih (i + 1) _ (a :: doneRev) (.singleton b i) rfl
      intro h hh
      have hne : (a :: doneRev).reverse ≠ [] := by simp
      rw [List.reverse_cons, List.head?_append_of_ne_nil hne] at hh
      exact h0 h hh""",
    "loop_head_source",
)

# 7. barValid_mergePair
text = replace_exact(
    text,
    """  cases d with
  | up =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [mergePair, MergedBar.singleton, hf]
      split <;> [exact hfi; exact hlo1]
    · simp only [mergePair, MergedBar.singleton, hl]
      split <;> [exact Nat.le_refl _; exact Nat.le_trans hlo2 (Nat.le_of_lt hord)]
    · simp only [mergePair, MergedBar.singleton]
      split
      · rename_i hlt
        exact ⟨b, hb, (max_eq_right hlt.le).symm⟩
      · rename_i hge
        exact ⟨blo, hblo1, hblo2.trans (max_eq_left (le_of_not_gt hge)).symm⟩
    · simp only [mergePair, MergedBar.singleton, hf]
      split <;> [exact hfi; exact hhi1]
    · simp only [mergePair, MergedBar.singleton, hl]
      split <;> [exact Nat.le_refl _; exact Nat.le_trans hhi2 (Nat.le_of_lt hord)]
    · simp only [mergePair, MergedBar.singleton]
      split
      · rename_i hlt
        exact ⟨b, hb, (max_eq_right hlt.le).symm⟩
      · rename_i hge
        exact ⟨bhi, hbhi1, hbhi2.trans (max_eq_left (le_of_not_gt hge)).symm⟩
  | down =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [mergePair, MergedBar.singleton, hf]
      split <;> [exact hfi; exact hlo1]
    · simp only [mergePair, MergedBar.singleton, hl]
      split <;> [exact Nat.le_refl _; exact Nat.le_trans hlo2 (Nat.le_of_lt hord)]
    · simp only [mergePair, MergedBar.singleton]
      split
      · rename_i hlt
        exact ⟨b, hb, (min_eq_right hlt.le).symm⟩
      · rename_i hge
        exact ⟨blo, hblo1, hblo2.trans (min_eq_left (le_of_not_gt hge)).symm⟩
    · simp only [mergePair, MergedBar.singleton, hf]
      split <;> [exact hfi; exact hhi1]
    · simp only [mergePair, MergedBar.singleton, hl]
      split <;> [exact Nat.le_refl _; exact Nat.le_trans hhi2 (Nat.le_of_lt hord)]
    · simp only [mergePair, MergedBar.singleton]
      split
      · rename_i hlt
        exact ⟨b, hb, (min_eq_right hlt.le).symm⟩
      · rename_i hge
        exact ⟨bhi, hbhi1, hbhi2.trans (min_eq_left (le_of_not_gt hge)).symm⟩""",
    """  cases d with
  | up =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf]; dsimp only [mergePair, MergedBar.singleton]
      split <;> [exact hfi; exact hlo1]
    · rw [hl]; dsimp only [mergePair, MergedBar.singleton]
      split <;> [exact Nat.le_refl _; exact Nat.le_trans hlo2 (Nat.le_of_lt hord)]
    · dsimp only [mergePair, MergedBar.singleton]
      split
      · rename_i hlt
        exact ⟨b, hb, (max_eq_right hlt.le).symm⟩
      · rename_i hge
        exact ⟨blo, hblo1, hblo2.trans (max_eq_left (le_of_not_gt hge)).symm⟩
    · rw [hf]; dsimp only [mergePair, MergedBar.singleton]
      split <;> [exact hfi; exact hhi1]
    · rw [hl]; dsimp only [mergePair, MergedBar.singleton]
      split <;> [exact Nat.le_refl _; exact Nat.le_trans hhi2 (Nat.le_of_lt hord)]
    · dsimp only [mergePair, MergedBar.singleton]
      split
      · rename_i hlt
        exact ⟨b, hb, (max_eq_right hlt.le).symm⟩
      · rename_i hge
        exact ⟨bhi, hbhi1, hbhi2.trans (max_eq_left (le_of_not_gt hge)).symm⟩
  | down =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf]; dsimp only [mergePair, MergedBar.singleton]
      split <;> [exact hfi; exact hlo1]
    · rw [hl]; dsimp only [mergePair, MergedBar.singleton]
      split <;> [exact Nat.le_refl _; exact Nat.le_trans hlo2 (Nat.le_of_lt hord)]
    · dsimp only [mergePair, MergedBar.singleton]
      split
      · rename_i hlt
        exact ⟨b, hb, (min_eq_right hlt.le).symm⟩
      · rename_i hge
        exact ⟨blo, hblo1, hblo2.trans (min_eq_left (le_of_not_gt hge)).symm⟩
    · rw [hf]; dsimp only [mergePair, MergedBar.singleton]
      split <;> [exact hfi; exact hhi1]
    · rw [hl]; dsimp only [mergePair, MergedBar.singleton]
      split <;> [exact Nat.le_refl _; exact Nat.le_trans hhi2 (Nat.le_of_lt hord)]
    · dsimp only [mergePair, MergedBar.singleton]
      split
      · rename_i hlt
        exact ⟨b, hb, (min_eq_right hlt.le).symm⟩
      · rename_i hge
        exact ⟨bhi, hbhi1, hbhi2.trans (min_eq_left (le_of_not_gt hge)).symm⟩""",
    "barValid_mergePair",
)

# 8. loop_mapEmb + mergePair_mapEmb_aux
text = replace_exact(
    text,
    """private theorem loop_mapEmb (f : OrderEmb P Q) (i : Nat) (dir : Dir)
    (doneRev : List (MergedBar P)) (a : MergedBar P) (xs : List (Bar P)) :
    klineNormalize.loop i dir (doneRev.map (mapMergedBar f)) (mapMergedBar f a)
        (xs.map (mapBarEmb f)) =
      (klineNormalize.loop i dir doneRev a xs).map (mapMergedBar f) := by
  induction xs generalizing i dir doneRev a with
  | nil =>
    simp [klineNormalize.loop, List.map_reverse]
  | cons b bs ih =>
    have hsm : StrictMono f.apply := Chan.Proofs.SymmetryBasics.emb_strictMono f
    have hinc : hasInclusion (mapBarEmb f a.range) (mapBarEmb f b) ↔ hasInclusion a.range b := by
      simp only [hasInclusion, Chan.Proofs.SymmetryBasics.mapBarEmb_contains]
    have hlt : (mapBarEmb f a.range).hi < (mapBarEmb f b).hi ↔ a.range.hi < b.hi :=
      hsm.lt_iff_lt
    have hmp : mergePair dir (mapMergedBar f a) (MergedBar.singleton (mapBarEmb f b) i) =
        mapMergedBar f (mergePair dir a (MergedBar.singleton b i)) := by
      have hmono : Monotone f.apply := hsm.monotone
      cases dir with
      | up =>
        simp only [mergePair, mapMergedBar, mapBarEmb, MergedBar.singleton,
          hmono.map_max, hsm.lt_iff_lt]
        split <;> split <;> rfl
      | down =>
        simp only [mergePair, mapMergedBar, mapBarEmb, MergedBar.singleton,
          hmono.map_min, hsm.lt_iff_lt]
        split <;> split <;> rfl
    simp only [List.map_cons, klineNormalize.loop, mapMergedBar]
    by_cases hc : hasInclusion a.range b
    · have hc' : hasInclusion (mapBarEmb f a.range) (mapBarEmb f b) := hinc.mpr hc
      simp only [hc, hc', ↓reduceIte]
      simpa only [mapMergedBar, hmp] using ih (i + 1) dir doneRev (mergePair dir a (.singleton b i))
    · have hc' : ¬ hasInclusion (mapBarEmb f a.range) (mapBarEmb f b) := mt hinc.mp hc
      simp only [hc, hc', ↓reduceIte, hlt]
      exact ih (i + 1) (if a.range.hi < b.hi then .up else .down) (a :: doneRev) (.singleton b i)""",
    """private theorem mergePair_mapEmb_aux (f : OrderEmb P Q) (d : Dir) (a b : MergedBar P) :
    mergePair d (mapMergedBar f a) (mapMergedBar f b) = mapMergedBar f (mergePair d a b) := by
  have hsm : StrictMono f.apply := Chan.Proofs.SymmetryBasics.emb_strictMono f
  have hmono : Monotone f.apply := hsm.monotone
  cases d with
  | up =>
    simp only [mergePair, mapMergedBar, mapBarEmb, hmono.map_max, hsm.lt_iff_lt]
  | down =>
    simp only [mergePair, mapMergedBar, mapBarEmb, hmono.map_min, hsm.lt_iff_lt]

private theorem loop_mapEmb (f : OrderEmb P Q) (i : Nat) (dir : Dir)
    (doneRev : List (MergedBar P)) (a : MergedBar P) (xs : List (Bar P)) :
    klineNormalize.loop i dir (doneRev.map (mapMergedBar f)) (mapMergedBar f a)
        (xs.map (mapBarEmb f)) =
      (klineNormalize.loop i dir doneRev a xs).map (mapMergedBar f) := by
  induction xs generalizing i dir doneRev a with
  | nil =>
    simp [klineNormalize.loop, List.map_reverse]
  | cons b bs ih =>
    have hsm : StrictMono f.apply := Chan.Proofs.SymmetryBasics.emb_strictMono f
    have hinc : hasInclusion (mapMergedBar f a).range (mapBarEmb f b) ↔ hasInclusion a.range b := by
      simp only [mapMergedBar, hasInclusion, Chan.Proofs.SymmetryBasics.mapBarEmb_contains]
    have hlt : (mapMergedBar f a).range.hi < (mapBarEmb f b).hi ↔ a.range.hi < b.hi :=
      hsm.lt_iff_lt
    have hmp : mergePair dir (mapMergedBar f a) (MergedBar.singleton (mapBarEmb f b) i) =
        mapMergedBar f (mergePair dir a (MergedBar.singleton b i)) :=
      mergePair_mapEmb_aux f dir a (MergedBar.singleton b i)
    simp only [List.map_cons, klineNormalize.loop]
    by_cases hc : hasInclusion a.range b
    · have hc' : hasInclusion (mapMergedBar f a).range (mapBarEmb f b) := hinc.mpr hc
      simp only [hc, hc', ↓reduceIte, hmp]
      exact ih (i + 1) dir doneRev (mergePair dir a (.singleton b i))
    · have hc' : ¬ hasInclusion (mapMergedBar f a).range (mapBarEmb f b) := mt hinc.mp hc
      simp only [hc, hc', ↓reduceIte, hlt]
      exact ih (i + 1) (if a.range.hi < b.hi then .up else .down) (a :: doneRev) (.singleton b i)""",
    "loop_mapEmb",
)

# 9. klineNormalize_idempotent_range
text = replace_exact(
    text,
    """  have hchain : ((klineNormalize p xs).map (·.range)).IsChain (fun a b => ¬ hasInclusion a b) :=
    List.isChain_map.mpr (klineNormalize_inclusionFree p xs)""",
    """  have hchain : ((klineNormalize p xs).map (·.range)).IsChain (fun a b => ¬ hasInclusion a b) := by
    simpa [List.isChain_map] using klineNormalize_inclusionFree p xs""",
    "klineNormalize_idempotent_range",
)

# 10. klineNormalize_eq_nil_iff
text = replace_exact(
    text,
    """    · intro h
      have hge := loop_length_ge 1 policy.initial [] (.singleton x 0) rest
      simp [klineNormalize, h] at hge""",
    """    · intro h
      have hge := loop_length_ge 1 policy.initial [] (.singleton x 0) rest
      change klineNormalize.loop 1 policy.initial [] (.singleton x 0) rest = [] at h
      rw [h] at hge
      simp at hge""",
    "klineNormalize_eq_nil_iff",
)

# 11. klineNormalize_append_last_source_first
text = replace_exact(
    text,
    """    have hhi : st.2.2.2.source.last + 1 = st.1 := by
      have h1 := loopState_last_source 1 policy.initial [] (.singleton x 0) rest rfl
      have h2 := loopState_fst 1 policy.initial [] (.singleton x 0) rest
      omega""",
    """    have hhi : st.2.2.2.source.last + 1 = st.1 := by
      have h1 : st.2.2.2.source.last + 1 = 1 + rest.length :=
        loopState_last_source 1 policy.initial [] (.singleton x 0) rest rfl
      have h2 : st.1 = 1 + rest.length :=
        loopState_fst 1 policy.initial [] (.singleton x 0) rest
      omega""",
    "klineNormalize_append_last_source_first",
)

# 12. mergePair_mapEmb
text = replace_exact(
    text,
    """theorem mergePair_mapEmb (f : OrderEmb P Q) (d : Dir) (a b : MergedBar P) :
    mergePair d (mapMergedBar f a) (mapMergedBar f b) = mapMergedBar f (mergePair d a b) := by
  have hsm : StrictMono f.apply := Chan.Proofs.SymmetryBasics.emb_strictMono f
  have hmono : Monotone f.apply := hsm.monotone
  cases d with
  | up =>
    simp only [mergePair, mapMergedBar, mapBarEmb, hmono.map_max, hsm.lt_iff_lt]
    split <;> split <;> rfl
  | down =>
    simp only [mergePair, mapMergedBar, mapBarEmb, hmono.map_min, hsm.lt_iff_lt]
    split <;> split <;> rfl""",
    """theorem mergePair_mapEmb (f : OrderEmb P Q) (d : Dir) (a b : MergedBar P) :
    mergePair d (mapMergedBar f a) (mapMergedBar f b) = mapMergedBar f (mergePair d a b) :=
  mergePair_mapEmb_aux f d a b""",
    "mergePair_mapEmb",
)

p.write_text(text, encoding="utf-8")
print("Patched KlineBasics.lean cleanly.")
