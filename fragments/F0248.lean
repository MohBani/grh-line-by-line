-- Excerpt of grh-compact New/Rows/RowVolume.lean:67 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.RowVolume

open Finset Fint LinearMap Module
variable {U V} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] {P} (D : Data P)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem Data.excerpt_groupAlgAction_auxLift {ϑ} {j : D.LiftIndex} {x} y :
  D.auxLift ϑ j ((D.principalRep _).asAlgebraHom x y) = (D.auxPair ϑ j).groupAlgAction x (D.auxLift
  ϑ j y) := by erw [AuxPair.groupAlgAction, asAlgebraHom_eq_sum,
  asAlgebraHom_eq_sum]; simp [auxLift_principalRep]; rfl

