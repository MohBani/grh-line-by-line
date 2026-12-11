-- Excerpt of grh-compact New/Heights/Heights.lean:36 at commit 72fead1, modified as described in REFERENCE.md.
import New.Heights.Heights

open Filter Finset IntermediateField Module Real AdjoinSimple
variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}

lemma HeightLe.excerpt_mono (h : HeightLe c y) (hc : c ≤ c') (hy : ∀ ι :
  PrimePadicIso, ‖ι.2 (y' ι)‖ ≤ ‖ι.2 (y ι)‖) : HeightLe c' y' := h.imp fun _ ↦ by gcongr; aesop
