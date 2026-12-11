-- Excerpt of grh-compact New/Rows/LineCoordinates.lean:240 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.LineCoordinates

noncomputable section
open Finset Complex ComplexOrder Equiv Fintype PolyRep Ideal Matrix MvPolynomial LevelPlaces Sum
  WeilData Matrix.Module
namespace Data
variable {P} (D : Data P) (ϑ : D.TameChar) (j : D.LiftIndex) (h : ℕ)
variable {D}
attribute [local grind .] reducedHalfGap auxPair rowParameter
attribute [local simp↓] card_rowIndex detRows Matrix.mul_apply inclMatrix ite_apply
open Norms.L2Operator
variable (i : D.LineChoice) (Y : Matrix _ _ D.E) (φ : ℂ →+* ℂ)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
lemma excerpt_toPoly_linePolyCoords : toPoly _ _ (linePolyCoords j i Y) =
  inFirstCols (stackedDetProd (posEquiv j) (detRows j i Y)) := MvPolynomial.ext _ _ fun d ↦ funext
  fun z ↦ by
    simpa [← coeff_map] using! congr(($((weylNormSq_linePolyCoords_le j i Y 1 z).1)).coeff d)

end Data
end
