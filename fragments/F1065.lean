-- Excerpt of grh-compact New/Seesaw/EdgePair.lean:99 at commit 72fead1, modified as described in REFERENCE.md.
import New.Seesaw.EdgePair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

noncomputable section
open Finset Fintype Grading Kronecker Matrix Space Splitting
attribute [-simp] Unitary.mul_star_self_of_mem
variable {E ι ι' ι'' X X' X'' X₀ q : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [Fintype
  ι'] [Fintype ι''] [Fintype X] [Fintype X'] [Fintype X''] [Fintype X₀] [Fintype q] {ε ε' ε'' s s'
  s''} {V : Space E ι ε} {V' : Space E ι' ε'} {V'' : Space E ι'' ε''} {N p} (Y : Grading V N X s)
  (Y' : Grading V' N X' s') {Y'' : Grading V'' N X₀ s''} {w : ι → ℤ} (Y'' : Grading V'' N X₀ s'')

omit [WeilData E] in
lemma excerpt_ratCoordMatrix_sum g : (V.sum V').ratCoordMatrix (.sum g) = fromBlocks
  (V.ratCoordMatrix g.1) 0 0 (V'.ratCoordMatrix g.2) := by simp [ratCoordMatrix_eq, sum, blockGL]

end
