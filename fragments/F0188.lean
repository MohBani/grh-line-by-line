-- Excerpt of grh-compact New/Rows/LineCoordinates.lean:117 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.LineCoordinates

noncomputable section
open Finset Complex ComplexOrder Equiv Fintype PolyRep Ideal Matrix MvPolynomial LevelPlaces Sum
  WeilData Matrix.Module
namespace Data
variable {P} (D : Data P) (ϑ : D.TameChar) (j : D.LiftIndex) (h : ℕ)
variable {D}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_carrierChar_hasWeight : (carrierChar j).HasWeight (↑(D.m + bigCharExp j) - D.w j ·) 1 := by
  convert! D.muFlat_hasWeight.mul (hasWeight_upsilonU1_zpow _) <;> grind [Pi.add_def]

end Data
end
