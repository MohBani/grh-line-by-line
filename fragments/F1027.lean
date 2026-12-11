-- Excerpt of grh-compact New/Filling/GramLiouville.lean:25 at commit 72fead1, modified as described in REFERENCE.md.
import New.Filling.GramLiouville

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

open Module MatMul Matrix
namespace Filling
variable {E P σ τ m n k : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype P]
  [Field k] {y : Matrix P τ k} {A : Matrix σ P k} (M : Matrix m n E)

omit [NumberField.IsCMField E] in
@[simp] lemma excerpt_finAdeleMat_smul (a : E) : finAdeleMat (a • M) = (a :
  𝔸f E) • finAdeleMat M := by aesop

end Filling
