-- Excerpt of grh-compact New/Forms/AuxiliaryPair.lean:55 at commit 72fead1, modified as described in REFERENCE.md.
import New.Forms.AuxiliaryPair

open Finset Kf MatMul Matrix MulChar Fintype PolyRep
variable {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] [WeilData E] (O : AuxPair E n n')
attribute [-simp] Sum.elim_inl Sum.elim_inr

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let k, k' lie in K₀ for W, V, with k' reducing to diag(k, 1) at M, 1 at Q, times j in
`auxLevel` (first block 1 at M). Then (k, k') multiplies Υ by ∏_M ψ_w(det k)⁻¹ ∏_Q ψ_w(det
j₀₀)⁻¹. -/
lemma AuxPair.excerpt_pairWeil_upsilon k k' j (h : reduceFamily _ k' = firstBlockHom _ O.incl
  (reduceFamily O.chosenPlace k) * j.1) : O.pairThetaKernel.ω (k, k') O.auxDatum.1 =
  ((∏ i, O.ψ _ (reduceFamily O.chosenPlace k i).1.det)⁻¹ * O.auxLevelChar j) • O.auxDatum := by
  simp_rw [auxDatum, ← modDatum_vacVector, pairWeil_modDatum_Kf, modDatum_vacVector, ← map_inv _ k',
    ← _root_.smul_apply, ← map_smul]
  erw [map_inv _ j⁻¹]; congr 3 with
  simp [inv_apply_eq_inv', submatrix_mul_of_mem_rangeParabolic _ (inv_mem (j.2 (.inr _) ⟨⟩)),
    resDetDatum, firstBlockHom, -coe_units_inv, ↓reductionK₀_map_modulusResidue,
    submatrix_mul (e₂ := id), ↓Matrix.map_mul, by simpa [reduceFamily, funext_iff] using h,
    auxLevelChar, O.hasWeight.hasWeight_rankTwist.apply_det_eq_prod O.apart.1 O.tame_eq_one]
  congr! 1; simp [inv_mul_eq_iff_eq_mul_of_invertible, mem_stabilizer_col_iff.1 (j.2 (.inl _) ⟨⟩)]
  congr! 1; erw [extendGL_mul_inclMatrix, Matrix.mul_left_inj_of_invertible]
  simp [field, prod_eq_zero_iff, apply_eq_zero_iff]; tauto
