-- Excerpt of grh-compact New/Columns/ColumnDefs.lean:22 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.ColumnDefs

noncomputable section
open Matrix Finset Subgroup Ideal Fintype
namespace Data
variable {P} (D : Data P) (j) {w}
attribute [local grind] κ keptColumns lastEntry n reducedHalfGap

@[simp] lemma excerpt_pnz : D.π ≠ 0 := by grind [π, NeZero.natCast_ne]

end Data
end
