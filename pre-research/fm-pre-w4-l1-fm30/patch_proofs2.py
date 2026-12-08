#!/usr/bin/env python3
from pathlib import Path

p = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm30/KlineBasics.lean")
text = p.read_text(encoding="utf-8")

def replace_exact(src: str, old: str, new: str, label: str) -> str:
    assert old in src, f"Missing target for {label}"
    assert src.count(old) == 1, f"Non-unique target for {label}: {src.count(old)}"
    return src.replace(old, new, 1)

text = replace_exact(
    text,
    "    simp only [List.zipIdx_cons, List.map_cons, MergedBar.singleton, ih]",
    "    simp only [List.zipIdx_cons, List.map_cons, ih]\n    rfl",
    "map_range_singleton_zipIdx",
)

text = replace_exact(
    text,
    """        rw [List.reverse_cons, List.head?_append_of_ne_nil hne] at hh
        exact h0 h (by rwa [List.reverse_cons, List.head?_append_of_ne_nil hne])
    · apply ih (i + 1) _ (a :: doneRev) (.singleton b i) rfl
      intro h hh
      have hne : (a :: doneRev).reverse ≠ [] := by simp
      rw [List.reverse_cons, List.head?_append_of_ne_nil hne] at hh""",
    """        rw [List.reverse_cons, List.head?_append_of_ne_nil _ hne] at hh
        exact h0 h (by rwa [List.reverse_cons, List.head?_append_of_ne_nil _ hne])
    · apply ih (i + 1) _ (a :: doneRev) (.singleton b i) rfl
      intro h hh
      have hne : (a :: doneRev).reverse ≠ [] := by simp
      rw [List.reverse_cons, List.head?_append_of_ne_nil _ hne] at hh""",
    "loop_head_source",
)

text = replace_exact(
    text,
    "    simpa [List.isChain_map] using klineNormalize_inclusionFree p xs",
    "    simpa only [List.isChain_map] using klineNormalize_inclusionFree p xs",
    "klineNormalize_idempotent_range",
)

p.write_text(text, encoding="utf-8")
print("Patched final 3 items cleanly.")
