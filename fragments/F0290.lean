-- Excerpt of grh-compact New/Columns/ColumnDefs.lean:30 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.ColumnDefs

noncomputable section
open Matrix Finset Subgroup Ideal Fintype
namespace Data
variable {P} (D : Data P) (j) {w}
attribute [local grind] κ keptColumns lastEntry n reducedHalfGap

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
protected lemma excerpt_isSplitLevel_piPlaces : IsSplitLevel D.piPlaces D.N := by grind [IsSplitLevel,
  mem_piPlaces, mem_star_place, v_N_eq_exp_neg_one, π, mul_comm, P.q_eq_of_modEq_one D.N_modEq_one,
  mul_mem_left, P.star_mem_iff D.N_modEq_one _ ⟨1, by simpa using D.π_mul_star⟩]

end Data
end
