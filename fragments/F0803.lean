-- Excerpt of grh-compact New/RealPlace/FloorKernels.lean:38 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.FloorKernels

namespace Level
open MeasureTheory Measure ProbabilityTheory Set
attribute [local simp] ite_eq_right mul_assoc
variable {R ι} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
  [Fintype ι] {m j l K} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {F :
  Level ι T m} {x g y s k d} (hk : F.IsPairingKernel j k d)
namespace IsPairingKernel
include hk

lemma excerpt_integrable_upperMeasure l g y : Integrable (fun x ↦ k (x * g) (x * y)) (F.upperMeasure l) :=
  (hk.exists_lintegral_le l).elim fun _ ⟨a, b⟩ ↦
  ⟨⟨_, hk.rec (by fun_prop), .rfl⟩, (b ..).trans_lt a⟩

end IsPairingKernel
end Level
