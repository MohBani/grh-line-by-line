-- Excerpt of grh-compact New/Filling/EichlerFlag.lean:158 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.EichlerFlag

noncomputable section
open Fin ComplexOrder Filling Finset Function Matrix MeasureTheory Sum
variable {C U τ : Type} [CommRing C] [MeasureSpace C] [TopologicalSpace U]
  [Fintype τ] {u : C → U} {ι : U → C} {n J} {ψ : C → ℂ} {En Λ}
  {β : C → ℝ} {A} [CommRing A] {R} {𝔰 : Shape} {i'}

lemma excerpt_exists_star_vecMul_eq [StarRing A] (J : Matrix 𝔰.BesselIndex _ A) [h : IsHermUnit J] l :
    ∃ v, star v ᵥ* J = l := ⟨star (l ᵥ* ↑h.2.unit⁻¹), by simp [-coe_units_inv]⟩

end
