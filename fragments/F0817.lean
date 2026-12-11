-- Excerpt of grh-compact New/RealPlace/FloorKernels.lean:18 at commit 72fead1, modified as described in REFERENCE.md.
import New.RealPlace.FloorKernels

namespace Level
open MeasureTheory Measure ProbabilityTheory Set
attribute [local simp] ite_eq_right mul_assoc
variable {R ι} {𝔰 : Shape} [CommRing R] [StarRing R] [TopologicalSpace R] [MeasureSpace R] [Place R]
  [Fintype ι] {m j l K} {T : 𝔰.Form R} [IsHermUnit T.splitGram] {F :
  Level ι T m} {x g y s k d} (hk : F.IsPairingKernel j k d)

lemma excerpt_exists_ne_zero_of_pivotModulus (h : F.pivotModulus l k g y ≠ 0) : ∃ x ∈ GT l,
  k (x * g) (x * y) ≠ 0 := (exists_ne_zero_of_ae ae_floorMeasure_mem h).elim fun σ
  h ↦ by grind [exists_ne_zero_of_ae (ae_descConv_mem ae_floorMeasure_mem) (ne_bot_of_le_ne_bot h.2
  (enorm_integral_le_lintegral_enorm _)), mul_mem, =_ mul_assoc, enorm_zero]

end Level
