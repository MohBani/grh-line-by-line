-- Excerpt of grh-compact New/Core/ModuleIndex.lean:46 at commit 72fead1, modified as described in REFERENCE.md.
import New.Core.ModuleIndex

open Matrix Submodule Finset Pointwise Module
variable {O U V ι} [CommRing O] [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]
  {M N P : Submodule O V} {M' N' : Submodule O U} {z z' a : O} {f : V →ₗ[O] V}
attribute [local simp] sum_smul_mem

lemma IndexDvd.excerpt_sup {f : ι → V →ₗ[O] U} (h : ∀ i, IndexDvd M (.comap (f i) N') z) (s : Finset ι) :
    IndexDvd (span O (.image2 (f ·) s M ∪ N')) N' (z ^ #s) := s.cons_induction (by simp) fun i _
  _ ↦ by simp [pow_succ', *]; use ((h i).map _ (by order) (by simp [map_comap_eq])).trans
