-- Excerpt of grh-compact New/Curve/FrameSections.lean:76 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.FrameSections

open Finset CMLattice Complex ComplexConjugate Fintype MeasureTheory MvPowerSeries NormedSpace
  NumberField Space WeilData
variable {P s} {E : Type} {n} [Fintype n] {ε} (V : Space (Parameters.E P s) n ε) [i : V.IsStd]
attribute [local simp] Parameters.areaScale WeilData.j dotProduct funext_iff mul_assoc
  thetaShift_prod

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- The period Ω₀ lies in the lattice of the CM datum 𝓔 (`Parameters.cmCurve`). -/
theorem Parameters.excerpt_omega₀_mem_cmCurve_lattice : ↑P.Ω₀ ∈ P.cmCurve.Λ :=
  (latticeModule_cmCurve ▸ QuadField.mem_scaledIdeal).2 (by simp)

