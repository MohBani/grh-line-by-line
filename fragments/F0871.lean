-- Excerpt of grh-compact New/RealPlace/ComplexShells.lean:28 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.ComplexShells

noncomputable section
open MeasureTheory Size Fintype Real Level Shape ENNReal Finset Gauge RealPlaceSizes
variable {j s : ℕ} {𝔰 : Shape} {I : Type} [Fintype I] (F : C(𝔰.G₁, EuclideanSpace ℂ I))
  {p q : ℕ → ℂˣ} {ρ L t ε b : ℝ} {rep F₀ n W}
namespace IsCutBessel
variable {F} (hF : IsCutBessel F rep ρ s b F₀ n) (hj : j ≤ 𝔰.ϱ)

lemma excerpt_isCut_complexLevel : hF.complexLevel.IsCut F := have h := hF.isBesselFunction .cut
  ⟨⟨h.1, by simpa using h.2⟩,
    (_root_.exists_norm_le_of_besselSize_le <| hF.rho_eq ▸ hF.inCut_of_ne_zero _ ·)⟩

end IsCutBessel
end
