-- Excerpt of grh-compact New/DiscreteSeries/TwoFactorSetup.lean:102 at commit 72fead1, modified as described in REFERENCE.md.
import New.DiscreteSeries.TwoFactorSetup

noncomputable section
open Finset Matrix Norms.Frobenius Complex ComplexConjugate Set ComplexOrder Int HCParam Sgn
variable {n m X S : Type} [Fintype n] [Fintype m] [Fintype X] [Group S] {ε} (l : @HCParam n ε) {η}
  (k : @HCParam m η) (j : S →* USign ε × USign η) (τ : X → m) (B : ℝ) {M} (e : X ⊕ Fin M ≃ n) (φ :
  S → ℂ) {u : Matrix X X ℂ}
attribute [local simp] diagonal_apply phase Matrix.mul_apply
variable {l k j τ B e φ}
open MatMul

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_norm_dsCoeff_pow_four_le {h} [hg : l.HasLargeGap h] (g : USign ε) : ‖l.dsCoeff g‖ ^ 4 ≤
  (1 + ‖g.1.1 - blockDiagPart ε g‖ ^ 2)⁻¹ ^ h := by
  have b (X : Matrix n n ℂ) (H := X.posSemidef_conjTranspose_mul_self) (e := H.eigenvalues_nonneg) :
      1 + ‖X‖ ^ 2 ≤ ‖(Xᴴ * X).charpoly.eval (-1)‖ := by
    rw [← ofReal_re (_ ^ 2), ← trace_star_mul_self_eq_norm_sq]; simpa [H.1.charpoly_eq,
      Polynomial.eval_prod, ← neg_add',
      -neg_add_rev, *, H.1.trace_eq_sum_eigenvalues, add_nonneg, ← re_eq_norm.2] using
      univ.induction_on (by simp) (by simp_intro a s ..; nlinarith [e a, s.sum_nonneg' e])
  grw [b, eval_charpoly, (?_ : _ - _ = -((blockDiagPart ε g)ᴴ * blockDiagPart ε g)), pow_mul _ 2 2,
    det_neg, (le_div_iff₀ _).2 (norm_dsCoeff_sq_mul_det_pow_le_one hg (by bound) g)] <;> simp [sq,
    mul_pow, ↓map_neg]
  linear_combination (norm := (simp [blockDiagPart_eq, IsHermInvolution.mul_self,
    IsHermInvolution.isHermitian.eq]; module)) congr(blockDiagPart ε ($(g.2) * signMatrix ε))

end
