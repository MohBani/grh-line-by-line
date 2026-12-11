-- Excerpt of grh-compact New/RealPlace/FloorKernels.lean:35 at commit 72fead1, modified as described in REFERENCE.md.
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

lemma excerpt_mono (h : j ≤ l) : F.IsPairingKernel l k d :=
  {hk with conj_eq_self := (hk.conj_eq_self · <| floorGroup_anti h ·)}

end IsPairingKernel
end Level
