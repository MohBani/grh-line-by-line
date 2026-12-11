-- Excerpt of grh-compact New/Rows/RowVolume.lean:15 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.RowVolume

open Finset Fint LinearMap Module
variable {U V} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] {P} (D : Data P)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let u: U → V be a linear map of finite-dimensional complex Hilbert spaces and S an
endomorphism of U with ⟨ux, uy⟩ = a⟨x, Sy⟩ for all x, y. Then det(u*u) = a^D·det S, D = dim
U. -/
theorem excerpt_normDet_sq_eq_pow_mul_det [Module.Finite ℂ U]
    (u : U →ₗ[ℂ] V) (S : End ℂ U) {a} (h : ∀ x y, inner ℂ (u x) (u y) =
  a * inner ℂ x (S y)) : u.normDet ^ 2 = a ^ finrank ℂ U * S.det := by
  rw [← det_smul]; convert u.normDet_sq; simp
  ext; simp [ext_iff_inner_left ℂ, adjoint_inner_right, inner_smul_right, h]

