-- Excerpt of grh-compact New/DiscreteSeries/BesselExistence.lean:56 at commit 72fead1, modified as described in REFERENCE.md.
import New.DiscreteSeries.BesselExistence

open Matrix
open Fin Subgroup Complex ComplexConjugate Filling Finset IsHermInvolution MatMul MeasureTheory
  Norms.L2Operator
variable (𝔰 : Shape)

theorem Shape.excerpt_bfc :
  IsFiniteMeasureOnCompacts 𝔰.besselGraphMeasure := by
  have h1 : IsFiniteMeasureOnCompacts 𝔰.besselGraphMeasure := Measure.IsFiniteMeasureOnCompacts.map ..
  exact h1

