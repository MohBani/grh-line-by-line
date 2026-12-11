-- Excerpt of grh-compact New/Rows/ComparisonForms.lean:46 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.ComparisonForms

noncomputable section
open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory LinearMap
  Fintype LevelPlaces AuxPair
variable {P} {D : Data P} (j : D.LiftIndex)
variable (ϑ : D.Twist)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- The level J_s (`rowFixingLevel`, rows s and ϖ·1) on V″ is free: the stabiliser in the rational
unitary group of every coset gJ_s is trivial. -/
theorem excerpt_classAut_rowFixingLevel_eq_bot s : ∀ g, classAut (stdSpace ..).embFin.range
  (rowFixingLevel _ ((splittingV j ϑ).stackOverGenScalar s) (splittingV j ϑ).fixedEmb) g = ⊥ :=
  D.classAut_eq_bot_of_le_chosenLevel (rowFixingLevel_le_levelOf ..)
  (by grind [rank_bounds_card_bigIndex j])

end
