-- Excerpt of grh-compact New/DiscreteSeries/BesselExistence.lean:67 at commit 72fead1, modified as described in REFERENCE.md.
import New.DiscreteSeries.BesselExistence

open Matrix
open Fin Subgroup Complex ComplexConjugate Filling Finset IsHermInvolution MatMul MeasureTheory
  Norms.L2Operator
variable (𝔰 : Shape)
variable {𝔰} (s : 𝔰.besselGraph) {x : 𝔰.G₁} {ε} [p : Frame 𝔰 ε]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
@[simp] lemma excerpt_besselGraph_fst_mem_besselS : s.1.1 ∈ besselS := mem_besselS.2 ⟨_, inv_mem s⁻¹.2,
  embedH s.1.2, by simp⟩
