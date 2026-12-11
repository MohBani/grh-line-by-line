-- Excerpt of grh-compact New/Filling/GlobalToLocal.lean:235 at commit 72fead1, modified as described in REFERENCE.md.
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

lemma IsFillingLevel.excerpt_reduction_eq_iff : S.reduction k = S.reduction l ↔
  (S.toPlaces T k)⁻¹ * S.toPlaces T l ∈ F.congGroup := by
  obtain ⟨l, rfl⟩ := mul_left_surjective k l
  simpa [principalLevel, mem_latStabilizer_iff.1 l.2] using hF.mem_principalLevel_iff (x := l)

end Filling
