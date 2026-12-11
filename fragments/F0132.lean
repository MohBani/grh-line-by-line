-- Excerpt of grh-compact New/Selmer/FitTwists.lean:59 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.FitTwists

open Module Complex Fint LinearMap Matrix MonoidHom Submodule LevelPlaces.LevelForm ComplexOrder Gf
  Representation
variable {E r n} [Field E] [CMType E] [WeilData E] [Fintype r] [Fintype n] {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ) (O : AuxPair E r n) {w} (hw : _ ≠ w) (hS :
  w ∉ O.places.conjClosure) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV) {e₀' :
  MonoidAlgebra ℂ (O.ChosenGL r)} {Z' : Submodule ℂ O.FormV}
section
omit [WeilData E]

lemma AuxPair.excerpt_isOfFinOrder_prod_psi_det (g : O.ChosenGL r) :
  IsOfFinOrder (∏ i, O.ψ _ (g i).1.det) :=
  (CommMonoid.torsion _).prod_mem fun _ _ ↦ isOfFinOrder _ (by simp [IsUnit.isOfFinOrder])

end
