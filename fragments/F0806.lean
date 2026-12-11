-- Excerpt of grh-compact New/Filling/StableCells.lean:57 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.StableCells

open Matrix Fin Fintype Sum Function
attribute [local simp] fromBlocks_mulVec neg_mulVec comp_def
variable {F} [CommRing F] [StarRing F] {𝔰} {T : Shape.Form 𝔰 F} {j} {γ u u' : T.G}
attribute [local simp ↓] SetLike.mem_coe

lemma Filling.excerpt_frameDisc_frameGram_besselU_mul (a : u ∈ besselU) (b : u' ∈ besselU) N :
  frameDisc N (T.frameGram (u⁻¹ * γ * u').1.1) = frameDisc
  N (T.frameGram γ) := by erw [frameDisc, leadingMinor_frameGram_besselU_mul,
  @id (det _ = _) (leadingMinor_frameGram_besselU_mul a b ⊤)] <;> tauto
