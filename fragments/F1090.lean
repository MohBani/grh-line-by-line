-- Excerpt of grh-compact New/Filling/BesselSystem.lean:80 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.BesselSystem

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
open MeasureTheory Matrix ComplexConjugate Real Fintype Set Norms.L2Operator
variable (𝔰 : Shape)
variable {𝔰} (y : 𝔰.G₁) {I : Type} [Fintype I] (b) (W : 𝔰.G₁ → EuclideanSpace ℂ I) (deg f)

/-- The Bessel function, or its cut. -/
class inductive excerpt_Side | full | cut

end
