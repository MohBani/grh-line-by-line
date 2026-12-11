-- Excerpt of grh-compact New/DiscreteSeries/BesselExistence.lean:73 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- Unfolding: for x in G₁ and measurable f ≥ 0 on G₁, ∫f(g)dg = ∫∫f(xsy) dν_S(s) dν(y), with s
in S = `Shape.besselGraph` read in G₁, ν_S = `Shape.besselGraphMeasure`, and ν = `besselQuotMeasure`
the measure for integrating over G₁ modulo 𝖴. -/
theorem excerpt_lintegral_unfold_besselGraphMeasure f (m : Measurable f) : ∫⁻ g, f g = ∫⁻ y, ∫⁻ s,
  f (x * (s.1.1 * y)) ∂𝔰.besselGraphMeasure ∂besselQuotMeasure := by
  simp (disch := fun_prop) [lintegral_map, lintegral_prod, Shape.besselGraphMeasure, mul_assoc]
  erw [lintegral_orbitMeasure_lintegral (f := fun g ↦ ∫⁻ k, f (x * (embedH k * g))),
    lintegral_lintegral_swap] <;> simp [← mul_assoc, lintegral_mul_left_eq_self] <;> fun_prop

