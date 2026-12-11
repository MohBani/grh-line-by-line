-- Excerpt of grh-compact New/TwistedHecke/DeepFormCost.lean:13 at commit 72fead1, modified as described in REFERENCE.md.
import New.TwistedHecke.DeepFormCost

open Finset Finsupp Fintype Ideal MatMul Matrix MvPolynomial
variable {N k W K} [NeZero N] [CommRing W] [IsLocalRing W] [Field K] (T : TwistingData N W K)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For every r and every index b, the variable (b,s) is deep for exactly half of the letters s
in ℤ/N: the sum over s of `TwistingData.deepIndicator` at (b,s) is N/2. -/
theorem TwistingData.excerpt_sum_deepIndicator r (b : Fin k) : ∑ s, T.deepIndicator r (b, s) = N / 2 :=
  Nat.eq_div_of_mul_eq_right
  nofun (by nth_rw 1 [two_mul, ← sum_translate (-1), ← sum_add_distrib, sum_const_nat,
  mul_one] <;> simp; grind [deepIndicator, isEven_succ])

