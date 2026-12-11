-- Excerpt of grh-compact New/RealPlace/FloorKernels.lean:32 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.FloorKernels

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

namespace Level
open MeasureTheory Measure ProbabilityTheory Set
attribute [-simp] Subtype.forall
attribute [local simp] ite_eq_right mul_assoc
variable {R ι} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
  [Fintype ι] {m j l K} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {F :
  Level ι T m} {x g y s k d} (hk : F.IsPairingKernel j k d)
namespace IsPairingKernel
include hk

@[fun_prop] lemma excerpt_stronglyMeasurable_upperPairing : StronglyMeasurable ↿(F.upperPairing l k) :=
  .integral_prod_right (hk.rec (by fun_prop))

end IsPairingKernel
end Level
