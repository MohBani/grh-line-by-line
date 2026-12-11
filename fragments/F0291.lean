-- Excerpt of grh-compact New/Curve/ConjugateGenerator.lean:18 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.ConjugateGenerator

namespace Parameters
open Real NeZero Space CMLattice Finset Submodule MvPowerSeries Fintype Set Notation

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- The scale per of the derivatives is non-zero, for all parameters and every s. -/
@[simp] theorem excerpt_jetScale_ne_zero {P s} :
  jetScale P s ≠ 0 := by simpa [jetScale, periodFactor, ne_of_gt, rootDiscr_pos, ne] using
  (congr($(P.norm_gal_vacuumRoot s 1) / $(P.cmCurve.chowla_selberg.choose_spec.2 1) ≠ 0)).mpr

end Parameters
