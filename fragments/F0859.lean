-- Excerpt of grh-compact New/Filling/PoincareSeries.lean:58 at commit 72fead1, modified as described in REFERENCE.md.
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

lemma excerpt_adelicEquiv_ratEquiv γ : X.adelicEquiv (X.ratEquiv γ) =
  S.ratToAdelic γ := by erw [V.toRatCoords.trans_apply, V.toRatCoords.apply_symm_apply]; rfl

end Fits
end Filling
end
