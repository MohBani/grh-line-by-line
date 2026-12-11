-- Excerpt of grh-compact New/Filling/StableCells.lean:64 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.StableCells

open Matrix Fin Fintype Sum Function
attribute [local simp] fromBlocks_mulVec neg_mulVec comp_def
variable {F} [CommRing F] [StarRing F] {𝔰} {T : Shape.Form 𝔰 F} {j} {γ u u' : T.G}
attribute [local simp ↓] SetLike.mem_coe
variable {E} [Field E] [CMType E] {S : Filling E 𝔰}

lemma Filling.excerpt_isStable_hasLevel j : S.IsStable {γ | S.HasLevel j γ} := fun _ a _ b _ ↦ .and ⟨(by
  simpa [mul_assoc] using ·.besselU_mul a |>.inv.besselU_mul b |>.inv),
  (·.besselU_mul (inv_mem a) |>.inv.besselU_mul (inv_mem b)
  |>.inv)⟩ (by simp [leadingMinor_frameGram_besselU_mul, frameDisc_frameGram_besselU_mul, *])
