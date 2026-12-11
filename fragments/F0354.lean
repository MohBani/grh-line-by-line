-- Excerpt of grh-compact New/Rows/GluedFormTheta.lean:230 at commit 72fead1, modified as described in REFERENCE.md.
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
theorem DividedSplitting.excerpt_reduceAt_liftMod_congruenceGroup (Y : V.congruenceGroup) i : Kf.reduceAt
  (O.placeAt (inl i)) (liftMod Y.1) = 1 := Units.ext ((reductionK₀_map_modulusResidue ..).symm.trans
  ((V.genResidue_smul_eq_iff ..).1 (by simpa using! show _ * _ = _ from Y.2) i))

end
