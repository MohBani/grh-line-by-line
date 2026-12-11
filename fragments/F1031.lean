-- Excerpt of grh-compact New/Filling/NearTerms.lean:120 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.NearTerms

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

section
open Module ENNReal Fintype MatMul Matrix NumberField Prod Space
attribute [local simp] Filling.ratToFin_toBesselH Filling.termPosition mul_assoc
variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰}

@[simp] lemma Filling.excerpt_unipotentChar_one : S.unipotentChar 1 = 1 := by simp [unipotentChar,
  simpleRootSum_eq_zero_of_mem_besselH]

end
