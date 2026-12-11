-- Excerpt of grh-compact New/Selmer/FitTwists.lean:78 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.FitTwists

seal Finset.univ Finset.sum Finset.prod
open Module Complex Fint LinearMap Matrix MonoidHom Submodule LevelPlaces.LevelForm ComplexOrder Gf
  Representation
variable {E r n} [Field E] [CMType E] [WeilData E] [Fintype r] [Fintype n] {ℓ : ℕ} [Fact ℓ.Prime]
  (ι : ℂ ≃+* PadicAlgCl ℓ) (O : AuxPair E r n) {w} (hw : _ ≠ w) (hS :
  w ∉ O.places.conjClosure) (e₀ : MonoidAlgebra ℂ (O.ChosenGL r)) (Z : Submodule ℂ O.FormV) {e₀' :
  MonoidAlgebra ℂ (O.ChosenGL r)} {Z' : Submodule ℂ O.FormV}
section
omit [WeilData E]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For places w ≠ w̄ and u ≠ ū at which the Hecke polynomial operators `AuxPair.heckePolyOnForms`
are defined, H_w(X) and H_u(Y) commute on forms on V, for all X and Y. -/
theorem AuxPair.excerpt_heckePolyOnForms_comm {u} (h : star u ≠ u) s X Y y : O.heckePolyOnForms hw hS X
  (O.heckePolyOnForms h s Y y) = O.heckePolyOnForms h s Y (O.heckePolyOnForms hw hS X
  y) := Subtype.ext (by (repeat erw [coe_restrict_apply]); simpa [heckeSplit_comm hw, heckePolyOp,
  heckePolyEval, Finset.smul_sum, smul_smul, *, mul_comm, ↓mem_sphericalAt, -Set.Sum.elim_range]
  using Finset.sum_comm)

end
