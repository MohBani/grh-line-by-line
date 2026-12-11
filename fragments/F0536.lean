-- Excerpt of grh-compact New/Selmer/RankOneDenominator.lean:34 at commit 72fead1, modified as described in REFERENCE.md.
import New.Selmer.RankOneDenominator

variable {P} {D : Data P} {n} [Fintype n] (Y : LValueData D.E n) (z)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem LValueData.excerpt_twistedCentralOp_trivialLift : Y.twistedCentralOp z Y.trivialLift =
  Y.trivialLift := (map_classSum ..).trans (by simp [Y.trivialLift_eq_stdClassSum_translate z⁻¹,
  ← twistedCentralOp_kernelForm])

