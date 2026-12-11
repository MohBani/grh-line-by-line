-- Excerpt of grh-compact New/Rows/StackedDeterminants.lean:124 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.StackedDeterminants

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
open Matrix NumberField ComplexConjugate Fintype Subgroup Space WeilData Sum MatMul
variable (E r n : Type) [Field E] [CMType E] [Fintype r] [Fintype n] (S : LevelPlaces E) (u : r ↪ n)
  [WeilData E]
namespace AuxPair
variable {E r n} (O : AuxPair E r n)

omit [WeilData E] in
@[simp] lemma excerpt_tensorPoly_vecMulVec a b : O.tensorPoly (vecMulVec b a).vec =
  letterPoly O.signs O.ord 1 _ a * letterPoly O.signs O.ord (-1) _ b
  := by rw [pi_eq_sum_univ' a, pi_eq_sum_univ' b]; simp [tensorPoly, linearCombination_apply,
  sum_prod_type, sum_mul_sum, vecMulVec_apply, mul_smul]

end AuxPair
end
