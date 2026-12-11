-- Excerpt of grh-compact New/Columns/ColumnDefs.lean:64 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.ColumnDefs

noncomputable section
open Matrix Finset Subgroup Ideal Fintype
namespace Data
variable {P} (D : Data P) (j) {w}
attribute [local grind] κ keptColumns lastEntry n reducedHalfGap

lemma excerpt_cx : card (D.X j) = D.n j := by simp; grind

end Data
end
