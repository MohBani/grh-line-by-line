-- Excerpt of grh-compact New/TwistedHecke/TwistingData.lean:119 at commit 72fead1, modified as described in REFERENCE.md.
import New.TwistedHecke.TwistingData

noncomputable section
open Fintype Finset MvPolynomial Matrix IsLocalRing Ideal
variable (k N) (W R R' : Type) [CommRing W] [IsLocalRing W] [CommRing R] [CommRing R']
  (φ : R →+* R')
attribute [local simp ←] prod_pow_eq_pow_sum add_assoc coeff_map Quotient.eq_zero_iff_dvd
attribute [local simp] polyOfCoeffs exponentOf Finsupp.weight_eq_sum prod_prod_type_right
  Fintype.prod_ite_zero prod_univ_sum sum_prod_type_right diagonal_apply linSubst_mul map_bind₁
  AlgHom.ext_iff smul_eq_C_mul
namespace TwistingData
variable {k N W R R'} [NeZero N] (T : TwistingData N W R) (n r : ℕ) (i) (a a' :
  Fin k) {τ} (g : GL (Fin k) W) (s : ZMod N) (x : Fin k × _)
attribute [local simp] symPowMatrix linSubst polyAction kroneckerPi letterRep pow_mul' excessWeight
  depth blockDiagonal mulVec_eq_sum
attribute [local grind!] TwistingData le_self_pow NeZero
variable {n r i a a' g x}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_p_dvd_letterMatrix_of_mem_parahoric (hg : g ∈ parahoric W τ) i j (h : ite (T.isEven s)
  (τ i < τ j) (τ j < τ i)) : ↑T.p ∣ T.letterMatrix s g i j := ((isUnit_one_sub_self_of_mem_nonunits
  _ (pow_mem_of_mem _ ((residue_eq_zero_iff (ite (T.isEven s) _ g⁻¹.1ᵀ i j)).1 (by
  split_ifs at * <;> apply_rules [inv_mem hg])) (T.q - 1) (by grind))).map (T.ι s)).dvd_mul_right.1
  (by simpa [letterMatrix, mul_sub, mul_pow_sub_one, T.prime.ne_zero] using
  T.frobenius_pow_congr N ..)

end TwistingData
end
