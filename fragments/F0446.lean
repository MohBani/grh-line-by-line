-- Excerpt of grh-compact New/DiscreteSeries/BesselExistence.lean:59 at commit 72fead1, modified as described in REFERENCE.md.
import New.DiscreteSeries.BesselExistence

open Matrix
open Fin Subgroup Complex ComplexConjugate Filling Finset IsHermInvolution MatMul MeasureTheory
  Norms.L2Operator
variable (𝔰 : Shape)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem Shape.excerpt_besselGraphMeasure_isMulRightInvariant : 𝔰.besselGraphMeasure.IsMulRightInvariant :=
  ⟨(reindex_equiv 𝔰.besselGraphChart).1.2 fun t ↦ ((𝔰.besselGraphChart.measurable.measurePreserving
  _).of_semiconj (((measurePreserving_conj_bessel mem_besselU besselS_le_normalizer_besselU
  (mem_unitriGroup_of_mem_floorGroup (toBesselH_mem t.2⁻¹))).mul_right _ t.1).prod
  (measurePreserving_mul_right _ t.2)) (by intro; ext1; simp; group) (by fun_prop)).2⟩

