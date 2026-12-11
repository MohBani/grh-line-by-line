-- Excerpt of grh-compact New/Exchange/SquareLawFourier.lean:97 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.SquareLawFourier

noncomputable section
open Matrix MeasureTheory Space G MatMul Finset BigOperators Equiv Fintype Function MulChar
  IsPartner
section
variable {E} [Field E] [CMType E] {n a} [Fintype n] [Fintype a] {s t}
  (W W₁ : Space E n s) (V V₁ : Space E a t)
variable {R : Type} [CommRing R] [Fintype R] {a b N n : Type} [Fintype a] [Fintype b] [Fintype N]
  [Fintype n] (χ : MulChar R ℂ) (e : b ⊕ a ≃ n)
omit [Fintype R] in

lemma excerpt_injective_gl_inv_mul_mul (f : GL a R) (g : GL b R) : Injective (f⁻¹.1 * · * g.1 : Matrix a b
  R → _) := (mul_left_injective_of_invertible _).comp (mul_right_injective_of_invertible _)

end
end
