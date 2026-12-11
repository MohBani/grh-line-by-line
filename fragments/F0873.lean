-- Excerpt of grh-compact New/Filling/GlobalToLocal.lean:240 at commit 72fead1, modified as described in REFERENCE.md.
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

lemma IsFillingLevel.excerpt_psi_simpleRootSum_eq_unipotentChar (h : S.IsIntegralOff T x) :
  P.ψ (F.g⁻¹ * simpleRootSum (S.toPlaces T x)) = S.unipotentChar x := .trans (by simp
  [hF.g_eq, hF.psi_eq, simpleRootSum, toPlaces, U.map])
  (S.charOnPlaces_evalPlaces T (mul_mem hT.1 (sum_mem fun _ _ ↦ h.isIntMatrix _ _)) :)

end Filling
