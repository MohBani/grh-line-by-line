-- Excerpt of grh-compact New/Heights/Heights.lean:59 at commit 72fead1, modified as described in REFERENCE.md.
import New.Heights.Heights

open Filter Finset IntermediateField Module Real AdjoinSimple
variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}

lemma HeightLe.excerpt_pow (h : HeightLe c y) (n : ℕ) : HeightLe (n * c) (y ^ n) := by
  simpa using prod (s := Iio n) fun _ _ ↦ h
