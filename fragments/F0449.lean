-- Excerpt of grh-compact New/Curve/TightFrameExists.lean:52 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.TightFrameExists

open ComplexConjugate Finset Ideal NeZero Polynomial ZMod
variable {P : Parameters} {s} {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]
attribute [local simp] Parameters.adeleExtension_alpha
variable (P s)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem Parameters.excerpt_norm_iota_periodFactor_eq_one (h : ¬p ∣ P.N₁ s) : ‖ιₚ
  (P.periodFactor s)‖ = 1 := by simp [norm_iota_periodFactor 1, apply_ite, -RingHom.coe_comp,
  (norm_ringOfIntegers_le ..).eq_of_not_lt (h ∘ (FinPlace.natCast_mem_iff_dvd _
  (natCast_mem_placeOfEmb _)).1 ∘ mem_of_dvd _ relDifferentGen_dvd_N₁ ∘ (mem_placeOfEmb ..).2)]

