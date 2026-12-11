-- Excerpt of grh-compact New/Filling/GramLiouville.lean:20 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.GramLiouville

open Module MatMul Matrix
namespace Filling
variable {E P σ τ m n k : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype P]
  [Field k] {y : Matrix P τ k} {A : Matrix σ P k} (M : Matrix m n E)

lemma excerpt_finAdeleMat_conjTranspose : finAdeleMat Mᴴ = (finAdeleMat M)ᴴ := by aesop

end Filling
