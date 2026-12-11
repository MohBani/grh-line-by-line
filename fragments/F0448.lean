-- Excerpt of grh-compact New/Curve/TightFrameExists.lean:36 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.TightFrameExists

open ComplexConjugate Finset Ideal NeZero Polynomial ZMod
variable {P : Parameters} {s} {p : ℕ} [Fact p.Prime] [ι : PadicPlace p]
attribute [local simp] Parameters.adeleExtension_alpha

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For every ring map ι : ℂ → ℂ_p and every place τ, |ι(s₁)|, s₁ = `Parameters.periodFactor`,
is the inverse of the absolute
value of the component of the idele α along the embedding x ↦ ι(τ(x̄)) of E into ℂ_p. -/
theorem Parameters.excerpt_norm_iota_periodFactor τ : ‖ιₚ (P.periodFactor s)‖ = ‖adeleExtension
  (weightEmbedding ιₚ τ) (P.α s).1‖⁻¹ := by
  have A u := (isEquiv_placeOfEmb (weightEmbedding ιₚ 1)).eq_iff.2
    (@valuation_map_relDifferentGen P s (galOfPlaceInt u) (MulAction.injective _) _)
  rw [← pow_left_inj₀ _ _ (ne (Fintype.card (P.Φ s))), ← norm_pow, ← map_pow] <;> simp_all
    [periodFactor, div_pow, P.cmCurve.chowla_selberg.choose_spec, NNReal.eq_iff,
    WeilData.norm_map_chiFin, vacuumRoot, apply_ite, @starRingEnd_apply (P.E s), ← phi_mul,
    (show Φ · (P.c₀InE s).val = _ from phi_algebraMap ..)]

