-- Excerpt of grh-compact New/Curve/TightFrameExists.lean:59 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.TightFrameExists

open ComplexConjugate Finset Ideal NeZero Polynomial ZMod
variable {P : Parameters} {s} {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]
variable (P s)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- The powers ζ^i, 0 ≤ i < N₁, of the primitive N₁-th root of unity ζ in E, each taken k times,
form a tight frame of length kN₁ in the sense of `IsTightFrame`. -/
theorem Parameters.excerpt_isTightFrame_zeta_pow k :
  IsTightFrame (fun i : Fin (N₁ P s) ↦ P.ζ s ^ i.1) (fun _ ↦ k) (k * P.N₁ s) :=
  ⟨fun _ ↦ mul_mem inv_α_mem (algebraMap_mem_Ô.2 ((zetaInt ..).2.pow _)), fun σ τ ↦ by
  split <;> simp [*, starRingEnd_apply, ← map_star_complex, -inv_pow, ← mul_pow, ↓← mul_sum,
    ← sum_range, isPrimitiveRoot_zeta.ne_zero out]
  erw [geom_sum_eq fun h ↦ ‹¬_›
    (Function.LeftInverse.injective mk_Φ congr($((isPrimitiveRoot_zeta.powerBasis P.K).algHom_ext
    (eq_of_mul_inv_eq_one h)).1))]; simp [mul_pow, ← map_pow, isPrimitiveRoot_zeta.1]⟩

