-- Excerpt of grh-compact New/TwistedHecke/FrobeniusFactors.lean:133 at commit 72fead1, modified as described in REFERENCE.md.
import New.TwistedHecke.FrobeniusFactors

noncomputable section
namespace TwistingData
open MvPolynomial Matrix Finsupp SetLike IsRealFiltration Ideal.Quotient Fintype Function List Nat
variable {N k W O R} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O] [CommRing R]
  (T : TwistingData N W O) (h : GL (Fin k) W) (s : ZMod N) (r ℓ n d : ℕ) (a a' : Fin k)
  (ψ : ZMod N → ℕ → Matrix (Fin k) (Fin k) R)
variable {r ℓ n d s a a' h ψ β γ ν}
attribute [local simp] weight_eq_sum sum_prod_type_right indexWeight letterConj mul_sub map
  Matrix.mul_apply letterMatrix deepIndicator

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_degree_le_of_coeff_frobOperator (e : (T.frobOperator (k := k) r ℓ n
  T.frobGenericMatrix β γ).coeff ν ≠ 0) j : degree (ν.curry j) ≤ N *
    (n * (k * ((ℓ + 2) * T.P ^ ℓ))) := by
  rify; simpa [degree_eq_sum] using (mt zero_pow (ne_zero_of_dvd_ne_zero e (T.frobOperator_mem
    (gaussFiltration _ (if ·.1 = j then -1 else 0)) 0 0 _ (by simp) (by simp) (fun s d h _ _ ↦
    antitone (by grw [← h] <;> bound [T.prime.pos]) (pow_mem_graded _ X_mem_gaussFiltration)) ..)))

end TwistingData
end
