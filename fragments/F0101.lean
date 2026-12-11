-- Excerpt of grh-compact New/Selmer/FitTwists.lean:187 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.FitTwists

open Module Complex Fint LinearMap Matrix MonoidHom Submodule LevelPlaces.LevelForm ComplexOrder Gf
  Representation
variable {E r n} [Field E] [CMType E] [WeilData E] [Fintype r] [Fintype n] {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ) (O : AuxPair E r n) {w} (hw : _ ≠ w) (hS :
  w ∉ O.places.conjClosure) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV) {e₀' :
  MonoidAlgebra ℂ (O.ChosenGL r)} {Z' : Submodule ℂ O.FormV}
variable {P} (D : Data P) {s} (V : Space D.E D.RowIndex s) {p y} {w : _}
variable [Module.Finite ℂ (D.principalForms V)]

lemma Data.excerpt_fep N : {p | N ⊓ D.eigenPart V p ≠ ⊥}.Finite := finite_ne_bot_of_iSupIndep
    (.mono (.iInf _ fun _ ↦ End.eigenspaces_iSupIndep _) inf_le_right)
