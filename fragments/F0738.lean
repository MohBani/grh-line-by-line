-- Excerpt of grh-compact New/Exchange/SquareLawFourier.lean:89 at commit 72fead1, modified as described in REFERENCE.md.
import New.Exchange.SquareLawFourier

noncomputable section
open Matrix MeasureTheory Space G MatMul Finset BigOperators Equiv Fintype Function MulChar
  IsPartner
section
variable {E} [Field E] [CMType E] {n a} [Fintype n] [Fintype a] {s t}
  (W W₁ : Space E n s) (V V₁ : Space E a t)
variable {R : Type} [CommRing R] [Fintype R] {a b N n : Type} [Fintype a] [Fintype b] [Fintype N]
  [Fintype n] (χ : MulChar R ℂ) (e : b ⊕ a ≃ n)
omit [CommRing R] in

lemma excerpt_sum_eq_sum_fromRows (f : Matrix (N ⊕ n) a R → ℂ) :
    ∑ w, f w = ∑ y, ∑ z, f (fromRows y z) := (sumPiEquivProdPi _).symm.sum_comp f ▸ sum_prod_type _

end
end
