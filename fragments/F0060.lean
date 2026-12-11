-- Excerpt of grh-compact New/Core/ModuleIndex.lean:60 at commit 72fead1, modified as described in REFERENCE.md.
import New.Core.ModuleIndex

open Matrix Submodule Finset Pointwise Module
variable {O U V ι} [CommRing O] [AddCommGroup U] [Module O U] [AddCommGroup V] [Module O V]
  {M N P : Submodule O V} {M' N' : Submodule O U} {z z' a : O} {f : V →ₗ[O] V}
attribute [local simp] sum_smul_mem

lemma HasType.excerpt_prod {s T t} (L : List ι) : (∀ l ∈ L, HasType z M s (T l) (t l)) →
    HasType z M s (L.map T).prod (L.map t).sum := by
  induction L <;> simp [HasType, End.one_eq_id, End.mul_eq_comp, map_comp]
  next I => exact fun e i _ _ H ↦
    (I H).imp (by grw [·, e]) (.imp' (i + ·) (by grind [IndexDvd.comp]))
