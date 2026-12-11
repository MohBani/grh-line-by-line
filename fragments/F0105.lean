-- Excerpt of grh-compact New/TwistedHecke/TwistingData.lean:144 at commit 72fead1, modified as described in REFERENCE.md.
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

@[simp] lemma excerpt_oav : 1 + (s - 1 - i).val = ite (s = i) N (s - i).val := by
  zify; simp [sub_right_comm, ZMod.cast_sub_one]

end TwistingData
end
