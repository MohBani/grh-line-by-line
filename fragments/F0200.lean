-- Excerpt of grh-compact New/Curve/FormalParameter.lean:59 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.FormalParameter

section
open PowerSeries Algebra ComplexConjugate Finset IsUltrametricDist Nat
attribute [local simp] Subring.smul_def add_mem mul_mem derivative_exp
variable {p e Q} [h : Fact (Prime p)]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
theorem excerpt_exists_norm_eq_inv_pow_bounds x t ε J k (hQ : p ^ e = Q + 1) (H : e ≠ 0 ∧ ε ≤ 1 ∧ x + 1 + Q *
  J = p * t + ε + Q * k := by omega) : ∃ a, ‖(x + 1 : ℂ_[p])‖ = (↑p)⁻¹ ^ a ∧ (1 < a → p < x + 1) ∧
  (a = 0 ∨ k ≡ ε + J [MOD p]) ∧ ∀ n ≤ p, n * (a - e) ≤ k + t := by
  obtain ⟨h1, h2, v, _⟩ := h.1.one_lt, le_of_dvd x.succ_pos pow_padicValNat_dvd, dvd_pow_self p H.1
  exact ⟨_, by grind [norm_natCast_eq_inv_pow_padicValNat], h2.trans_lt' ∘ lt_self_pow₀ h1,
    (em' _).imp padicValNat.eq_zero_of_not_dvd fun ⟨u, _⟩ ↦ modEq_of_dvd ⟨u - t + v * (J - k), by
    zify at *; grind⟩, fun n hn ↦ (le_total _ e).elim (tsub_eq_zero_of_le · ▸ bot_le) (by
    grw [hn, mul_le_pow h1.ne']; nlinarith [le_self_pow H.1 p, p.pow_sub_mul_pow ·])⟩

end
