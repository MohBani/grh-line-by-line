-- Excerpt of grh-compact New/Filling/AmplitudeSums.lean:16 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.AmplitudeSums

open NumberField MeasureTheory Measure Complex ENNReal Classical Finset Fintype
namespace Filling
variable {E} [Field E] [CMType E] {𝔰} {S :
  Filling E 𝔰}

lemma excerpt_isStable_besselS : S.IsStable (S.ratMiddle E).besselS := by
  simp +contextual [IsStable, mul_mem_cancel_right, mul_mem_cancel_left]

end Filling
