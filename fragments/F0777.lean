-- Excerpt of grh-compact New/Filling/LatticeChart.lean:74 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.LatticeChart

namespace Filling
attribute [local simp] IsIntMatrix Matrix.diagonal Matrix.mul_apply middleBaseChange ite_mem
variable {E} [Field E] [CMType E] {𝔰} (S :
  Filling E 𝔰) {k}

lemma excerpt_classSum_eq_sum f : classSum stdRatPoints S.columnLevel f = (∑ c : S.Classes,
  f c.out : ℝ) := by simp [classSum, aut_columnLevel, ← finsum_eq_sum_of_fintype]; rfl

end Filling
