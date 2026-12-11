-- Excerpt of grh-compact New/SiegelWeil/AuxPairVanishing.lean:51 at commit 72fead1, modified as described in REFERENCE.md.
import New.SiegelWeil.AuxPairVanishing

open Classical Finset Fint Gf IsLocalRing Kf MatMul Matrix Space Valued
variable {E r n} [Field E] [CMType E] [Fintype r] [Fintype n] {O : AuxPair E r n}
attribute [local simp] prod_eq_zero_iff vecMulVec_apply MulChar.star_apply' AuxPair.resDetDatum
  AuxPair.auxLevelChar add_mul residueDatum inclMatrix mul_assoc starRingEnd_apply matToVec v_inv

lemma AuxPair.excerpt_isa u (y : O.FormV) :
  (stdSpace ..).IsAutomorphic (star (algFormCoeff 1 u y.1)) := (isAutomorphic_algFormCoeff y.1).conj
