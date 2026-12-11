-- Excerpt of grh-compact New/RealPlace/CellNeighbourhood.lean:165 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.CellNeighbourhood

open Fin Module Complex Finset HasGaussianIntegral Haar MatMul Matrix MeasureTheory Sum
  Norms.L2Operator
set_option synthInstance.maxSize 999
attribute [local simp] forall_fin_succ' coe_embedH inclMatrix_gram_eq_zero
  inclMatrix_gram_mul_eq_zero inclMatrix_gram_eq_one inclMatrix_gram_mul_eq_self actOnCols
  sectionFrame sectionMatrix val_unipotentOf_coe
open Real Fintype Metric

lemma excerpt_euclidean_enorm_sq_eq_sum {I} [Fintype I] (u : EuclideanSpace ℂ I) : ‖u‖ₑ ^ 2 =
  ∑ i, ‖u i‖ₑ ^ 2 := by simp [enorm, u.nnnorm_eq, ← ENNReal.coe_pow]
