-- Excerpt of grh-compact New/Selmer/FitTwists.lean:155 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.FitTwists

seal Finset.univ Finset.sum Finset.prod
open Module Complex Fint LinearMap Matrix MonoidHom Submodule LevelPlaces.LevelForm ComplexOrder Gf
  Representation
variable {E r n} [Field E] [CMType E] [WeilData E] [Fintype r] [Fintype n] {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ) (O : AuxPair E r n) {w} (hw : _ ≠ w) (hS :
  w ∉ O.places.conjClosure) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV) {e₀' :
  MonoidAlgebra ℂ (O.ChosenGL r)} {Z' : Submodule ℂ O.FormV}
variable {P} (D : Data P) {s} (V : Space D.E D.RowIndex s) {p y} {w : _}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem Data.excerpt_dvd_card_resField_sub_one x : let q := .card (ResField (D.chosen x)); 3 ^ 2 ∣ q - 1 ∧
    P.Mω D.s ^ 2 ∣ q - 1 ∧ P.Mω D.s + 1 < q := (card_ResField _).trans (D.q_eq_g x.2.2.2) ▸
  ⟨by grw [← dvd_g_sub_one, Parameters.Mω, ← P.3, pow_add]; lia, D.dvd_g_sub_one _,
  D.nat_lt_of_hasLogBound⟩

