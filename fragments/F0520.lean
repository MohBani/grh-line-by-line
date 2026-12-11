-- Excerpt of grh-compact New/Selmer/DeterminantBound.lean:50 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.DeterminantBound

noncomputable section
open Module Finset IsAlgClosed Matrix MvPolynomial Real Submodule Algebra.IsAlgebraic
variable {ℓ : ℕ} [ThePrime ℓ] {n} [Fintype n] {E} [Field E] [UnramCMField E] (v :
  placesDividing E ℓ) {O : CoeffRing ℓ}
  (u : Gal(Ω/E) →* Matrix n n O) (O' : CoeffRing ℓ) (g : Gp ℓ) {E'} [Field E'] {P} (D : Data P)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_obeying_crysRels {a : ↑O} : obeying (crysRels u) (QuotSpan a) = ⨅ v : placesDividing E ℓ,
  (obeying (relationsOn (ZfAt v u))
  _).comap (.funLeft O _ (↑)) := by ext; simp [crysRels, obeying, @forall_comm (_ →₀ _)]; rfl

end
