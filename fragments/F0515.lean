-- Excerpt of grh-compact New/Selmer/TiltingLemma.lean:21 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.TiltingLemma

section
open Matrix.Module Module Nat Ideal Matrix MonoidHom Set Subgroup commutatorElement
variable {E n O B} [Field E] [UnramCMField E] [Fintype n] [CommRing O] [CommRing B] [Algebra O B]
  [TopologicalSpace B] [DiscreteTopology B] {ρ : Gal(Ω/E) →* Matrix n n O} {S L}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_mem_selmerZ1_of_mem_selmerModule {x A P Q K c} (h : x ∈ selmerModule ρ S L B) (l : K ⊆ L) (k :
  S ⊆ P ∪ Q := by simp [unionWithConj])
  : x ∈ selmerZ1 ⟨actionRep O _ ρ, c⟩ P A (fun _ ↦ localCocycles ρ K _ B) Q :=
  ⟨(mem_selmerModule_iff.1 (selmerModule_mono h .rfl (by grind))).imp (⟨h.2.continuous, ·⟩) (·.1),
  fun _ _ ↦ ⟨x, selmerModule_mono h l, rfl⟩, (nomatch ·, ·.false_of_isTotallyComplex)⟩

end
