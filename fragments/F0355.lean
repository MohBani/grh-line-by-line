-- Excerpt of grh-compact New/Rows/GluedFormTheta.lean:219 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.GluedFormTheta

open Finset _root_.Nat CMLattice ComplexConjugate Fintype IsUltrametricDist Matrix Modulus
  MvPowerSeries PadicInt Parameters Real Sum
variable {E r n N m a} [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N] [Fintype m] [Fintype
  a] [WeilData E] {O : AuxPair E r n} {z} (V : DividedSplitting N m a O z) (s :
  Matrix a N O.chosenModulusSq.ResRing) (L : DividedLattice O)
section
omit [WeilData E]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
omit [Fintype a] in
/-- The level `rowFixingLevel`, formed from the rows of s stacked on ϖ·1 and the columns
`V.fixedEmb`, lies in the principal level at the places of M: its elements are integral and reduce
to 1 at each such place. -/
theorem excerpt_rowFixingLevel_le_levelOf : rowFixingLevel _ (V.stackOverGenScalar s) V.fixedEmb ≤
  levelOf O.chosenPlace ⊥ := fun _ ⟨k, a, b⟩ ↦ ⟨k, funext fun l ↦
  Units.ext ((reductionK₀_map_modulusResidue ..).symm.trans ((V.genResidue_smul_eq_iff _ id).1
  (by simpa [DividedSplitting.stackOverGenScalar, inclMatrix] using congrArg toRows₂ a.2) l)), b⟩

end
