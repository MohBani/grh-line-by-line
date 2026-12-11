-- Excerpt of grh-compact New/Rows/Carrier.lean:159 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.Carrier

open Subgroup Fintype IsLevel MatMul Matrix MeasureTheory Space WeilData Ideal.Quotient
variable {E n b : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype b] {𝔪}
attribute [local simp] carrierForm Modulus.disjoint_places_star Modulus.liftFn_one Space.lift
  name_boxIndicator carrierXi modDatum letterMinor stackedDetProd pairedDetProd matchedPoly
  pairTheta pairWeil
variable (E) {m : ℕ} [NeZero m]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let |m| = 2e > 0. Given c, some C works for all α of weight −c, tame for (𝔪, χ): some γ has
|γ|² = C/`lValueProd`(α⁻¹υ^e, e) and γ·Σ_h θ^{I_m,I_m}_{α,α}[χ∘det, ∏_τ det^{c_τ}](g, h) =
1 for all g (class sum, level K₀).

A class sum of a theta kernel as Hecke values. -/
theorem excerpt_stdClassSum_det_modKernel_eq (he : Even m) (c : _ → ℕ) : ∃ C, ∀ {𝔪 α χ},
  IsTameFor 𝔪 α (-c ·) χ → ∃ γ, ‖γ‖ ^ 2 = C / lValueProd
  𝔪.places (α⁻¹ * upsilonU1 ^ (m / 2)) (m / 2) ∧ ∀ g, γ * stdClassSum (Kf E (Fin m))
  (modKernelI (stdSpace ..) α α 𝔪 (χ ·.det) (∏ τ, letterMinor τ id id ^ c τ) g) = 1 := by
  choose C H using explicit_matching (stdSpace E (Fin m)) (.sumEmpty Empty Empty) (stdSpace ..)
    (.emptySum ..) (.emptySum ..)
    (.sumEmpty ..) rfl (d := m / 2) (by simp; grind) (by simp; grind [NeZero]) (Fin <| c ·)
  refine' ⟨_, (H · (by simp) |>.imp' (· / ∫ _, 1 ∂quotMeasure (stdSpace E Empty)) fun γ ↦ .imp (by
    simpa [div_pow, ·] using div_right_comm ..) fun H g ↦ _)⟩
  field [measureReal_univ_ne_zero]
  convert! H 0 (partner_block _ _ 1) .. <;> simp [modKernel, vacElem_apply_eq_prod_lineTheta,
    @Subsingleton.eq_one (G ..), stackedDet,
    ← det_reindex_self (.emptySum ..), det_apply, ← Pi.one_def, funext_iff, prod_empty]

