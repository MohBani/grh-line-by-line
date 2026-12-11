-- Excerpt of grh-compact New/Filling/GramLiouville.lean:28 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.GramLiouville

open Module MatMul Matrix
namespace Filling
variable {E P σ τ m n k : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype P]
  [Field k] {y : Matrix P τ k} {A : Matrix σ P k} (M : Matrix m n E)

lemma excerpt_mul_eq_zero_of_range_le_ker [Fintype τ] : colSpan y ≤ A.mulVecLin.ker →
  A * y = 0 := by simp [LE.le, ext_iff_mulVec]

end Filling
