-- Excerpt of grh-compact New/Columns/SizeEstimates.lean:75 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.SizeEstimates

open Nat ArithmeticFunction Finset NeZero NumberField Real Space Subgroup
namespace Data
variable {P} (D : Data P) (σ : ℂ ≃+* ℂ) {n : Type} [Fintype n] {K : Subgroup (Gf D.E n)}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_card_stdClasses_le_exp (h : principalLevel n (D.piGBar * D.π) ≤ K) (hn : Fintype.card n ≤
  D.n D.m := by simpa using D.nat_le_of_hasLogBound) : Nat.card (StdClasses K) ≤ exp (D.x ^ 30) :=
  (D.card_stdClasses_le_exp_mul_log (D.gProd * D.N) (by lia) (by
  grw [← h, principalLevel_le_of_dvd]; simp [← piGBar_mul_star, ← π_mul_star, mul_dvd_mul])).trans
  (by simpa using D.le_of_hasLogBound)

end Data
