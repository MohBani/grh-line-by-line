-- Excerpt of grh-compact New/Columns/ColumnDefs.lean:28 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.ColumnDefs

noncomputable section
open Matrix Finset Subgroup Ideal Fintype
namespace Data
variable {P} (D : Data P) (j) {w}
attribute [local grind] κ keptColumns lastEntry n reducedHalfGap

lemma excerpt_mpp : w ∈ D.piPlaces ↔ D.π ∈ w.1 := by simp [piPlaces]

end Data
end
