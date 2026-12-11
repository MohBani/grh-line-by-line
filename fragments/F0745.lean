-- Excerpt of grh-compact New/RealPlace/FloorKernels.lean:50 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.FloorKernels

namespace Level
open MeasureTheory Measure ProbabilityTheory Set
attribute [local simp] ite_eq_right mul_assoc
variable {R ι} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
  [Fintype ι] {m j l K} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {F :
  Level ι T m} {x g y s k d} (hk : F.IsPairingKernel j k d)
namespace IsPairingKernel
include hk

lemma excerpt_enorm_upperPairing_le : ‖F.upperPairing l k g y‖ₑ ≤ F.pivotModulus l k g y :=
  hk.upperPairing_eq_integral_succ.2 ▸ enorm_integral_le_lintegral_enorm _

end IsPairingKernel
end Level
