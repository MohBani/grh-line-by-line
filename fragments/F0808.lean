-- Excerpt of grh-compact New/RealPlace/FloorKernels.lean:42 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.FloorKernels

namespace Level
open MeasureTheory Measure ProbabilityTheory Set
attribute [local simp] ite_eq_right mul_assoc
variable {R ι} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
  [Fintype ι] {m j l K} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {F :
  Level ι T m} {x g y s k d} (hk : F.IsPairingKernel j k d)
namespace IsPairingKernel
include hk

lemma excerpt_upperPairing_eq_integral_succ :
  Integrable (fun σ ↦ F.upperPairing (l + 1) k (σ * g) (σ * y)) (F.floorMeasure l) ∧
  F.upperPairing l k g y = ∫ σ, F.upperPairing (l + 1) k (σ * g) (σ * y) ∂F.floorMeasure l := by
  have I := hk.integrable_upperMeasure l g y
  simp [upperPairing, upperMeasure_eq_succ_mconv, ← mul_assoc] at *
  have J := I.comp_measurable measurable_mul
  use J.integral_prod_right, integral_mconv I ▸ integral_integral_swap J

end IsPairingKernel
end Level
