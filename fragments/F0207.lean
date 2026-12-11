-- Excerpt of grh-compact New/Curve/ThetaProducts.lean:30 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.ThetaProducts

open MvPowerSeries Finset ComplexConjugate LinearTopology NumberField IsLocalRing CharP
attribute [local simp] subst_comp_subst_apply subst_mul subst_smul constantCoeff_subst_eq_zero
  sum_pow_char_pow smul_sum pderiv_X sum_pow_char smul_pow Real.rpow_neg norm_p_eq_inv
variable {p Q J} [fp : Fact p.Prime] [CommRing Q] [CharP Q p] [Fintype J] (P : Parameters) (s)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Over a commutative ring of prime characteristic p, let power series t_i have t_i(0) = 0, t_i
− t_i^{p²} = ∑_v r_{v,i}X_{v,c}. Then ∑_i r_{x,i}t_i^p has nonzero coefficients exactly at
the X_{y,c}^{p^j} with j odd and ∑_i r_{y,i}^{p^j}r_{x,i} ≠ 0. -/
theorem excerpt_coeff_sum_frob_ne_zero_iff {Φ I} [Fintype Φ] {r : Φ → J → Q} {t : J → MvPowerSeries (Φ × I) Q}
    (t0 : ∀ i, constantCoeff (t i) = 0) x {c} (ht : ∀ i, t i - t i ^ p ^ 2 = ∑ v, C (r v i) * X
    (v, c)) d : coeff d (∑ i, t i ^ p * C (r x i)) ≠ 0 ↔ ∃ n y,
    ∑ i, r y i ^ p ^ (2 * n + 1) * r x i ≠ 0 ∧ d = .single (y, c) (p ^ (2 * n + 1)) := by
  rcases fp.1.one_lt, charP_of_injective_ringHom (@C_injective (Φ × I) Q _)
  simp (disch := grind [Nat.lt_pow_self]) [congrArg (· ^ p) (eq_sum_pow_of_sub_pow_eq (ht _)
    d.degree), add_pow_char, ← pow_mul, ← pow_succ, ← smul_eq_C_mul, sum_mul, @sum_comm _ _ J,
    coeff_X_pow, coeff_eq_zero_of_constantCoeff_nilpotent (m := 1), ← sum_product']
  use (by grind [exists_ne_zero_of_sum_ne_zero ·]), fun ⟨n, y, _⟩ ↦ by rw [sum_eq_single (n, y)] <;>
    grind [Nat.lt_pow_self, Nat.pow_right_inj, Finsupp.degree_single, Finsupp.single_eq_single_iff]

