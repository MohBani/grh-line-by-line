-- Excerpt of grh-compact New/Exchange/DeterminantVectors.lean:53 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.DeterminantVectors

noncomputable section
open Matrix MeasureTheory Complex WeilData Space Splitting MvPolynomial Finset Fintype MatMul
  Heisenberg IsVacuum MixedModel Prod
attribute [local simp] div_mul_eq_mul_div slice_vac sum_prod_type fst_sum realVec Splitting.frameAt
  realMatrix negCount zpow_add₀ mul_div mul_pow prod_ne_zero_iff div_pow pairSign
  mul_eq_one_iff_eq_inv integral_smul_const blockDiagonal div_eq_iff
variable {E} [Field E] [CMType E] [WeilData E] {n n' r r'} [Fintype n] [Fintype n'] [Fintype r]
  [Fintype r'] (s : n → ℤˣ) (t : r → ℤˣ) (k) (m : _ → ℕ) (c) (F : Matrix n r (𝔸 E))
variable {s t k m} {s' t'} {W : Space E n s} {W' : Space E n' s'} {V : Space E r t}
  {V' : Space E r' t'} (A : W'.Splitting W Unit) (X :
  V'.Splitting V Unit) [IsBaseAdapted A] [IsBaseAdapted X] {D : W.Splitting W' r}
omit [Fintype n] in

lemma excerpt_posProj_eq : posProj s =
  (2⁻¹ : ℂ) • (1 + signMatrix s) := by rw [signMatrix_eq_posProj_sub]; module

end
