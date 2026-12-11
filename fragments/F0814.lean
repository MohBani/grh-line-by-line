-- Excerpt of grh-compact New/Filling/GlobalToLocal.lean:231 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.GlobalToLocal

open Complex Subgroup Classical ComplexOrder ENNReal Function Matrix MeasureTheory SemilocalField
  Set Valued
namespace Filling
variable {E} [Field E] [CMType E] {𝔰} (S : Filling E 𝔰) (T : Finset (FinPlace E))
variable {𝔰 : Shape} (S : Filling E 𝔰) (T : Finset (FinPlace E)) [T.StarStable] (x :
  S.GFin)
variable {S : Filling E 𝔰} {T : Finset (FinPlace E)} [T.StarStable] {x : S.GFin}
variable [P : IntegralPlace (LocProd T)] {F} [hF : S.IsFillingLevel T F] [hT :
  Fact (↑S.gIdele⁻¹ ∈ integralOff T)] (k l : S.latStabilizer)

lemma IsFillingLevel.excerpt_mem_principalLevel_iff : x ∈ S.principalLevel ↔ S.IsIntegralOff T x ∧
  S.toPlaces T x ∈ F.congGroup := by rw [principalLevel_eq_unitaryLevel, mem_unitaryLevel_iff hT.1,
  ← hF.g_eq]

end Filling
