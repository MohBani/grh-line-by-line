-- Excerpt of grh-compact New/Columns/ChainValuation.lean:44 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.ChainValuation

seal Finset.univ Finset.sum Finset.prod
open Module Finset Fintype Matrix MvPolynomial NumberField Representation Space Submodule Valued
variable {E : Type} (n : Type) [Field E] [CMType E] [WeilData E] [Fintype n] (α : AutChar E) (c :
  NumberField.InfinitePlace E → ℕ) (𝔪 : Modulus E) (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ)
variable {n α c 𝔪 ψ}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- If α has tame part ψ trivial off 𝔪, then `detPeriod` is the class sum at level K₀ of g ↦
Σ_y `detKernel`(1₁)(gỹ), over y in GL_n(O_E/𝔪), with ỹ the lift `liftMod` and 1₁ the
indicator of the unit matrix. -/
theorem excerpt_detPeriod_eq_stdClassSum_sum [h : α.HasWeight (-c ·) ψ] (hψ : ∀ w ∉ 𝔪.places, ψ w = 1) :
    detPeriod n α c 𝔪 ψ = stdClassSum (Kf E n) fun g ↦ ∑ y : GL n 𝔪.ResRing,
  detKernel n α c 𝔪 (Pi.single 1 1) (g * liftMod y) := by rw [detPeriod, pi_eq_sum_univ fun _ ↦ _,
  ← sum_of_injective _ Units.val_injective _ _ _ (by tauto)] <;> simp +contextual +unfoldPartialApp
  [detKernel, ← modKernelBilin_apply, ↓modKernel_mul_Kf_right, h.apply_det_eq_charOfTamePart hψ,
  -coe_units_inv, ← IsUnit.eq_1, MulChar.map_nonunit, isUnit_iff_isUnit_det]

