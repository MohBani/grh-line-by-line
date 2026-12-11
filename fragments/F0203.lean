-- Excerpt of grh-compact New/DiscreteSeries/BesselExistence.lean:83 at commit 72fead1, modified as described in REFERENCE.md.
import New.DiscreteSeries.BesselExistence

open Matrix
open Fin Subgroup Complex ComplexConjugate Filling Finset IsHermInvolution MatMul MeasureTheory
  Norms.L2Operator
variable (𝔰 : Shape)
variable {𝔰} (s : 𝔰.besselGraph) {x : 𝔰.G₁} {ε} [p : Frame 𝔰 ε]
attribute [local simp] FI.level forall_fin_succ' BlockTriangular inclMatrix val_toBesselH_apply_coe

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let s = (g, h) lie in `Shape.besselGraph`, that is g ∈ h𝖴 with h in U(κ) embedded in G₁. Then
tr(Mg) = tr(Mh) for every M that is block upper triangular for the levels `FI.level`. -/
lemma excerpt_besselGraph_trace_mul_sub_eq_zero {M : Matrix _ _ ℂ} (h : M.BlockTriangular FI.level) :
    trace (M * (s.1.1.1.1 - (embedH s.1.2).1.1)) = 0 := by
  erw [← mul_inv_cancel_left _ s.1.1, ← mul_sub_one, ← mul_assoc]
  exact sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ mul_eq_zero.2 ((lt_or_ge ..).imp (h.mul (by
    simp; lia) ·) (sub_eq_zero.2 ∘ mem_besselU.1 s.2 j i))
