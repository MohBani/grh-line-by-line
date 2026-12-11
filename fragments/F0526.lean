-- Excerpt of grh-compact New/Selmer/TiltingLemma.lean:40 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.TiltingLemma

section
open Matrix.Module Module Nat Ideal Matrix MonoidHom Set Subgroup commutatorElement
variable {E n O B} [Field E] [UnramCMField E] [Fintype n] [CommRing O] [CommRing B] [Algebra O B]
  [TopologicalSpace B] [DiscreteTopology B] {ρ : Gal(Ω/E) →* Matrix n n O} {S L}
variable {ℓ} {E : _} {ι} {O : _} [ThePrime ℓ] [Field E] [UnramCMField E] [CommRing O]
  {V W S₀ M N P₀ J} {x : _ → AuxPrimeData E _ × (ι → O)} (hp :
  IsPencil ℓ S₀ V W N P₀ J x) {n : Type} [Fintype n] {ρ : Gal(Ω/E) →* Matrix n n O}
include hp

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- The character χ = ∏_w y_w^{h_w} takes the value y_v at the tame generator γ_v and at
γ_v^{−c}; for v ≠ P₀ it takes the value y_{P₀} at the Frobenius φ_v and at φ_v^{−c}, P₀ the
helper prime. -/
theorem IsPencil.excerpt_pointChar_idOrConjInv {R} [CommRing R] {y : J → R} hy (v :
  J) b : let χ := pointChar (x ·.1 |>.1.h) y hy
  χ (idOrConjInv b (x v).1.γ) = y v ∧ (v ≠ P₀ → χ (idOrConjInv b (x v).1.φ) = y ⟨_, hp.2⟩) := by
  simp_all [(hp.3 ..).apply_idOrConjInv, hp.char_tame_gen, hp.4, Subtype.coe_eq_iff, hp.2,
    apply_ite, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod]

end
