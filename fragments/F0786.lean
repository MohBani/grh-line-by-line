-- Excerpt of grh-compact New/Exchange/SquareLawFourier.lean:142 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.SquareLawFourier

noncomputable section
open Matrix MeasureTheory Space G MatMul Finset BigOperators Equiv Fintype Function MulChar
  IsPartner
section
variable {E} [Field E] [CMType E] {n a} [Fintype n] [Fintype a] {s t}
  (W W₁ : Space E n s) (V V₁ : Space E a t)
variable {R : Type} [CommRing R] [Fintype R] {a b N n : Type} [Fintype a] [Fintype b] [Fintype N]
  [Fintype n] (χ : MulChar R ℂ) (e : b ⊕ a ≃ n)
attribute [local simp] inv_mul_eq_iff_eq_mul_of_invertible Matrix.mul_apply
  mul_inv_eq_iff_eq_mul_of_invertible apply_eq_zero_iff inv_apply_eq_inv' NNRat.smul_def
  Units.val_inj div_eq_inv_mul dotProduct inclMatrix mem_intGL mul_assoc neg_eq_iff_eq_neg nextDatum
  sum_eq_sum_fromCols
omit [Fintype a] in

lemma excerpt_exists_eq_of_graphKernel_ne_zero x y : graphKernel χ e x y ≠ 0 → ∃ k,
  (invLastRows e k, firstCols e k) = (x, y) := by simp [graphKernel, Function.extend]

end
end
