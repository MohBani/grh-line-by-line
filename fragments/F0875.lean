-- Excerpt of grh-compact New/Filling/PoincareSeries.lean:99 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.PoincareSeries

noncomputable section
open MeasureTheory Matrix Complex Subgroup Finset PiLp
namespace Filling
variable {E 𝔰 ε} [Field E] [CMType E] [p : Frame 𝔰 ε] (S : Filling E 𝔰) (V :
  Space E _ ε)
namespace Fits
variable {S V l kw Y η} (X : S.Fits V l kw Y η) (a a' : S.Classes × S.BesselCoord)
  (φ : EuclideanSpace ℂ (S.Classes × S.BesselCoord)) (g : _root_.G E ε)
attribute [local simp] mul_assoc termPosition Set.subset_def map_splitGram_ratMiddle

lemma excerpt_cutBessel_ratEquiv_mul γ : X.cutBessel a
  (X.ratEquiv γ * g) = let y := S.ratToInf γ * X.realHomeo g.1; if (S.h a.1)⁻¹ * (S.ratToFin γ *
    (S.inclHFin η * X.finiteEquiv g.2)) ∈ S.principalLevel then (S.classCutoff a.1 y).toReal •
    S.besselFn y a.2 else 0 := by simp [cutBessel, X.mem_stdPrincipalLevel_iff,
  finiteEquiv_eq_adelicToFin, ↓realHomeo_mul, adelicEquiv_ratEquiv, ratToFin, ratToInf]

end Fits
end Filling
end
