-- Excerpt of grh-compact New/Selmer/TiltingLemma.lean:33 at commit 72fead1, modified as described in REFERENCE.md.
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
omit [ThePrime ℓ] in
theorem IsPencil.excerpt_char_tame_gen {v} (hv : v ∈ J) w (hw : w ∈ J) : (x w).1.h (x v).1.γ =
  ite (w = v) (.ofAdd 1)
  1 := by grind [IsPencil, IsAnticyclotomicAt, (hp.3 w hw).eq_one_of_mem_inertiaAbove, inertiaAbove]

end
