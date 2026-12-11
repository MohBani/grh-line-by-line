-- Excerpt of grh-compact New/Columns/ChainValuation.lean:35 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.ChainValuation

open Module Finset Fintype Matrix MvPolynomial NumberField Representation Space Submodule Valued
variable {E : Type} (n : Type) [Field E] [CMType E] [WeilData E] [Fintype n] (α : AutChar E) (c :
  NumberField.InfinitePlace E → ℕ) (𝔪 : Modulus E) (ψ : (w : FinPlace E) → MulChar (ResField w) ℂ)
variable {n α c 𝔪 ψ}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For a character α of weight −c, the function `detKernel` attached to α, c, 𝔪 and Ψ on the
finite adelic points of U(I_n) is invariant under left multiplication by rational points. -/
theorem excerpt_detKernel_embFin_mul [h : α.HasWeight (-c ·) ψ] Ψ γ g : detKernel n α c 𝔪 Ψ (stdEmbFin γ * g)
  = detKernel n α c 𝔪 Ψ g := by simpa [stackedDetProd, stackedDet, ← det_submatrix_equiv_self (.symm
  (.emptySum ..)), ← modKernelBilin_apply, ← RingHom.map_det, ← RingHom.mapMatrix_apply,
  prod_ne_zero_iff] using! (twoSidedSubst_stackedDetProd
  (ι := (Fin <| c ·)) (.emptySum Empty n) 0 .. ▸ modKernel_embFin_mul h h _ _ _ 1 .. :)

