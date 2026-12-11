-- Excerpt of grh-compact New/Rows/LineCoordinates.lean:69 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.LineCoordinates

noncomputable section
open Finset Complex ComplexOrder Equiv Fintype PolyRep Ideal Matrix MvPolynomial LevelPlaces Sum
  WeilData Matrix.Module
namespace Data
variable {P} (D : Data P) (ϑ : D.TameChar) (j : D.LiftIndex) (h : ℕ)
variable {D}

lemma excerpt_twc : (twistedChi ϑ j).HasWeight 0 (D.liftTamePart ϑ j) :=
  (D.chi_hasWeight.zpow j).mul ϑ.hasWeight

end Data
end
