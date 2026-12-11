-- Excerpt of grh-compact New/Curve/ThetaProducts.lean:19 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.ThetaProducts

open MvPowerSeries Finset ComplexConjugate LinearTopology NumberField IsLocalRing CharP
attribute [local simp] subst_comp_subst_apply subst_mul subst_smul constantCoeff_subst_eq_zero
  sum_pow_char_pow smul_sum pderiv_X sum_pow_char smul_pow Real.rpow_neg norm_p_eq_inv
variable {p Q J} [fp : Fact p.Prime] [CommRing Q] [CharP Q p] [Fintype J] (P : Parameters) (s)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- In characteristic p, let e = 2, or e = 1 and ρ hold; let t_i − t_i^{p^e} = L_i and t_i^{p^n}
= 0 for n ≥ B. If ∑L_i^{p^j+1} = 0 for odd j (all j if ρ), then ∑t_i^{p+1} = 0 and
∑t_i^{p+p^e} = 0. -/
theorem excerpt_sum_pow_eq_zero_of_null {B e ρ} {t L : J → Q} (he : e = 1 ∧ ρ ∨ e = 2) (ht : ∀ i,
  t i - t i ^ p ^ e = L i) (t0 : ∀ i, ∀ n ≥ B, t i ^ p ^ n = 0) (hq : ∀ j, Odd j ∨ ρ → ∑ i, L i ^
  p ^ j * L i = 0) : ∑ i, t i ^ (p + 1) = 0 ∧ ∑ i, t i ^ (p + p ^ e) = 0 := by simp (disch := grind)
  [(eq_sum_pow_of_sub_pow_eq (ht _) B).trans ∘ add_eq_left.2, sum_mul_sum, ← pow_mul,
  @sum_comm _ _ J, ← pow_add p, ← pow_succ, ↓pow_add (t _), fun a b (h : Odd (a + b) ∨ ρ) ↦ (by
  induction a, b using Nat.recDiagAux <;> simp (disch := grind [fp.1.pos]) [*, pow_succ, pow_mul,
    ← mul_pow, ← sum_pow_char, mul_comm (L _)] : ∑ i, L i ^ p ^ a * L i ^ p ^ b = 0)]

