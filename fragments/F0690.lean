-- Excerpt of grh-compact New/Filling/BesselSystem.lean:20 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.BesselSystem

noncomputable section
open MeasureTheory Matrix ComplexConjugate Real Fintype Set Norms.L2Operator
variable (𝔰 : Shape)

lemma Shape.excerpt_openCellConst_pos : 0 < 𝔰.openCellConst := by simp [openCellConst]; positivity

end
