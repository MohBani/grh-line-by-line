-- Excerpt of grh-compact New/Filling/EichlerFlag.lean:155 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.EichlerFlag

noncomputable section
open Fin ComplexOrder Filling Finset Function Matrix MeasureTheory Sum
variable {C U τ : Type} [CommRing C] [MeasureSpace C] [TopologicalSpace U]
  [Fintype τ] {u : C → U} {ι : U → C} {n J} {ψ : C → ℂ} {En Λ}
  {β : C → ℝ} {A} [CommRing A] {R} {𝔰 : Shape} {i'}

lemma excerpt_frameImage_mulVec γ x : @frameImage A 𝔰 γ *ᵥ x =
  γ *ᵥ frameImage 1 *ᵥ x := by simp [← mul_inclMatrix]

end
