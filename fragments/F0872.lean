-- Excerpt of grh-compact New/Filling/StableCells.lean:34 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.StableCells

open Matrix Fin Fintype Sum Function
attribute [local simp] fromBlocks_mulVec neg_mulVec comp_def
variable {F} [CommRing F] [StarRing F] {𝔰} {T : Shape.Form 𝔰 F} {j} {γ u u' : T.G}
attribute [local simp ↓] SetLike.mem_coe

lemma IsNormalForm.excerpt_IsNormalForm_inv : IsNormalForm j γ → IsNormalForm j γ⁻¹ := .imp' star fun c h ↦
  h.imp (by simp [mul_comm]) (forall₂_imp fun _ _ ⟨x, y, _⟩ ↦ ⟨star c • y, star c • x, by
    simp_all [↓frameImage_mulVec (Units.val _), mul_comm]⟩)
