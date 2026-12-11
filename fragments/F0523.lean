-- Excerpt of grh-compact New/Trace/GoodIdempotent.lean:64 at commit 72fead1, modified as described in REFERENCE.md.
import New.Trace.GoodIdempotent

noncomputable section
variable {P} (D : Data P) (ϑ : D.TameChar) (j : ℕ) {s} (V : Space D.E D.RowIndex s)
namespace Data
open Ideal

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_piIdele_spec : IsSplitSquarefree D.piPlaces D.N D.piIdele := ⟨by simp [piIdele, ← map_mul,
  ← coe_star_ringOfIntegers, π_mul_star], (⟨by split <;> erw [v_algebraMap_eq_intValuation] <;>
  simp_all [piPlaces, intValuation_pi], D.isSplitLevel_piPlaces.star_notMem ·⟩)⟩

end Data
end
