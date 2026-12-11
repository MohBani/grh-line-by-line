-- Excerpt of grh-compact New/Heights/Heights.lean:54 at commit 72fead1, modified as described in REFERENCE.md.
import New.Heights.Heights

open Filter Finset IntermediateField Module Real AdjoinSimple
variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}

lemma HeightLe.excerpt_prod {ι s} {c y : ι → _} (h : ∀ i ∈ s, HeightLe (c i) (y i)) : HeightLe (∑ i ∈ s,
  c i) (∏ i ∈ s, y i) := by induction s using cons_induction <;> simp_all [mul, @of_le _ _ 0]
