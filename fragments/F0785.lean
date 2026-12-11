-- Excerpt of grh-compact New/RealPlace/FloorKernels.lean:97 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.FloorKernels

namespace Level
open MeasureTheory Measure ProbabilityTheory Set
attribute [local simp] ite_eq_right mul_assoc
variable {R ι} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
  [Fintype ι] {m j l K} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {F :
  Level ι T m} {x g y s k d} (hk : F.IsPairingKernel j k d)
namespace IsPairingKernel
include hk

lemma excerpt_selfNorm_le_selfNorm_zero (hl : l ≤ 𝔰.n) : F.selfNorm l k x ≤ F.selfNorm 0 k x := by
  induction' l with l <;> grind [selfNorm_eq_add_succ (l := l), le_add_self]

end IsPairingKernel
end Level
