-- Excerpt of grh-compact New/Rows/RowVolume.lean:62 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.RowVolume

open Finset Fint LinearMap Module
variable {U V} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] {P} (D : Data P)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For a representation f of the group algebra and a good tuple of labels c
(`Data.goodTupleFamilies`), the image of the idempotent of c lies in the image of `Data.e₀`. -/
theorem Data.excerpt_range_tupleIdem_le {f : _ →ₐ[ℂ] End ℂ U} {c} (h : c ∈ D.goodTupleFamilies) :
    (f (tupleIdem _ c)).range ≤ (f D.e₀).range := by
  erw [← tupleIdem_orthogonal.mul_sum_of_mem h, D.isCentralProj_e₀.2.commute, map_mul]
  apply range_comp_le_range

