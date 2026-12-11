-- Excerpt of grh-compact New/Curve/FormalParameter.lean:72 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.FormalParameter

section
open PowerSeries Algebra ComplexConjugate Finset IsUltrametricDist Nat
attribute [local simp] Subring.smul_def add_mem mul_mem derivative_exp
variable {p e Q} [h : Fact (Prime p)]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let p ≥ 13, q = p^e = Q + 1, e ∈ {1, 2}, |ϖ^Q|² = p^{−e}, m′ = nZ′ with n′, Z′ integral,
n(0) = 0, m = O(X³), Z (beyond its constant) in degrees ≡ 1 mod Q, Z_q = −ϖ^{−Q}. Then μ =
pϖ^{−p−1}·m̃(ϖX), m̃ the part of m in degrees ≡ p + 1 mod Q, is b₁X^{p+1} + b₂X^{p+q} modulo
ϖ^Q, b₁, b₂ integral. -/
theorem excerpt_norm_coeff_le_of_deriv (hp : 13 ≤ p) (he : e = 1 ∨ e = 2) (hQ : p ^ e = Q + 1)
    {ϖ : ℂ_[p]} (hπ : ‖ϖ ^ Q‖ ^ 2 = (↑p)⁻¹ ^ e) (ϖ0 : ϖ ≠ 0) {m n Z μ} (hn : d⁄dX n ∈
    seriesToCp.range) (hw : d⁄dX Z ∈ seriesToCp.range) (hn0 : coeff 0 n = 0) (R : ∀ j, ¬Q ∣ j →
  coeff (j + 1) Z = 0) (nc : coeff (Q + 1) Z = -(ϖ ^ Q)⁻¹) (m0 : ∀ k ≤ 2, coeff k m = 0) (hm : d⁄dX
  m = n * d⁄dX Z) (hμ : μ = (ϖ ^ (p + 1) / p)⁻¹ • rescale ϖ (congruencePart Q (p + 1) m)) :
  ‖coeff (p + 1) μ‖ ≤ 1 ∧ ‖coeff (p + p ^ e) μ‖ ≤ 1 ∧ (ϖ ^ Q)⁻¹ • (μ - coeff (p + 1) μ •
  X ^ (p + 1) - coeff (p + p ^ e) μ • X ^ (p + p ^ e)) ∈ seriesToCp.range := by
  set P := ϖ ^ Q; simp [↓mem_range_seriesToCp, congruencePart] at *; have :=
    hQ ▸ le_self_pow (by omega) p
  have {k} : ‖μ.coeff k‖ ≤ ite (k ∈ [p + 1, p + p ^ e]) 1 ‖P‖ := by
    by_cases g : k ≡ p + 1 [MOD Q]; by_cases! 2 < k
    obtain ⟨I, rfl⟩ := (modEq_iff_exists_eq_add (g.symm.le_of_lt_add (by omega))).1 g.symm
    obtain ⟨a, na, A⟩ := exists_norm_eq_inv_pow_bounds (p + Q * I) 1 1 0 I hQ
    grw [← mul_le_mul_iff_left₀ (na.trans_gt _), ← norm_mul, show _ * _ = p * P ^ I *
      (d⁄dX m).coeff _ by simp [hμ, pow_add, pow_mul, add_right_comm, ModEq.rfl, coeff_derivative,
      field], hm, coeff_mul, mul_sum, norm_sum_le_of_forall_le_of_nonneg _]
    simp [coeff_derivative] at *; rintro (_ | i) j x; swap; obtain ⟨J, rfl⟩ | _ := em (Q ∣ j)
    obtain ⟨_ : J ≤ I + 1, c, nc', B⟩ := by nlinarith, exists_norm_eq_inv_pow_bounds i 1 0 J I hQ
    grw [(le_div_iff₀ _).2 (hn i), nc', ← sq_le_sq₀]; any_goals simp [*]; positivity
    by_cases! J ≠ 1; grw [hw]
    repeat simp [*, apply_ite, pow_right_comm _ I, field, ← cast_succ, -hQ, ← hQ, hQ ▸ nc, Fact.out,
      pow_le_pow_iff_right₀, norm_p_eq_inv, ← pow_mul, ← pow_add]; clear! Z ϖ n m; cases he <;>
      grind [ModEq.eq_of_abs_lt]
  grind [_root_.norm_zero, inv_mul_le_one_of_le₀]

end
