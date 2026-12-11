-- Excerpt of grh-compact New/Rows/RowVolume.lean:30 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.RowVolume

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

open Finset Fint LinearMap Module
variable {U V} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] {P} (D : Data P)

/-- The volume 𝔷(ϑ) = det(u*u) of u = ι_ϑ (`Data.iotaAtLevel`) restricted to the space of rows. -/
noncomputable def Data.excerpt_𝔷 ϑ := ((D.Θ ϑ).normDet : ℂ) ^ 2
