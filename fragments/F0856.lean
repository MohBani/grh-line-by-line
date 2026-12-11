-- Excerpt of grh-compact New/Filling/PoincareSeries.lean:91 at commit 72fead1, modified as described in REFERENCE.md.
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

lemma excerpt_mem_stdPrincipalLevel_iff {k} : k ∈ S.stdPrincipalLevel ↔ X.finiteEquiv k ∈
  S.principalLevel := mem_levelOf.trans (by simp [principalLevel, reduction_finiteEquiv_iff])

end Fits
end Filling
end
