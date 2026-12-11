-- Excerpt of grh-compact New/Rows/GluedFormTheta.lean:251 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem DividedSplitting.excerpt_exists_congruenceGroup_inv_eq_one_sub {Y} (h : V.genResidue • Y = 0) : ∃ A :
    V.congruenceGroup, A⁻¹.1.1 = 1 - Y := (IsNilpotent.isUnit_one_sub ⟨2,
  by choose X e using (reduction_surjective _ <| Y · ·)
     simp_all [-e, ← e, ↓← ext_iff, mul_apply, sq, ← map_mul, ↓reduction_levelModulus_eq_zero_iff,
       mul_mul_mul_comm, mul_mem,
       Finset.sum_eq_zero]⟩).elim (⟨⟨·, show _ * _ = _ by simp [*, smul_sub]⟩⁻¹, ·⟩)

end
