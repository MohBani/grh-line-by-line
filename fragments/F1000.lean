-- Excerpt of grh-compact New/Core/ModuleIndex.lean:28 at commit 72fead1, modified as described in REFERENCE.md.
import New.Core.ModuleIndex

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

open Matrix Submodule Finset Pointwise Module
variable {O U V ι} [CommRing O] [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]
  {M N P : Submodule O V} {M' N' : Submodule O U} {z z' a : O} {f : V →ₗ[O] V}
attribute [local simp] sum_smul_mem

/-- If M ⊆ N, then `IndexDvd` holds for M, N and every scalar z. -/
@[simp] lemma IndexDvd.excerpt_of_le : M ≤ N → IndexDvd M N z := fun _ _ _ _ ↦ ⟨1, by aesop⟩
