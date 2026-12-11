-- Excerpt of grh-compact New/Trace/GoodFormTransfer.lean:116 at commit 72fead1, modified as described in REFERENCE.md.
import New.Trace.GoodFormTransfer

namespace Data
open Kf Matrix Module Submodule LinearMap Gf Finset SetLike GradeZero Fint
variable {P} (D : Data P) {s s'} {V : Space D.E _ s} {V' : Space D.E _ s'}
  [∀ v, (toHCParam s (D.paramW v)).HasGap D.h] [∀ v, (toHCParam s' (D.paramW v)).HasGap D.h] (o :
  D.HasRigidLabels V) (o' : D.HasRigidLabels V')
include o o'
omit o o'

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For 1 ≤ j ≤ m, the space of rows (good forms on Y₀) has the same complex dimension as the
space of good forms on W_j. -/
lemma excerpt_finrank_rows_eq_finrank_goodForms (j : D.LiftIndex) : D.rowDim =
    finrank ℂ (D.goodForms (D.spaceW j)) := by
  simpa using D.trace_heckeOnGood_eq D.hasRigidLabels_spaceY_zero (D.hasRigidLabels_spaceW j) 1

end Data
