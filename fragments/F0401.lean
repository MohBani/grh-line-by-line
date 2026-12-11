-- Excerpt of grh-compact New/Columns/SizeEstimates.lean:88 at commit 72fead1, modified as described in REFERENCE.md.
import New.Columns.SizeEstimates

open Nat ArithmeticFunction Finset NeZero NumberField Real Space Subgroup
namespace Data
variable {P} (D : Data P) (σ : ℂ ≃+* ℂ) {n : Type} [Fintype n] {K : Subgroup (Gf D.E n)}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For every finite set U of natural numbers, ∑_{p∈U} err(p) log p ≤ fa(log b)³, with
err = `Data.allowedLoss` the allowed loss; the bound is `Data.budget`. -/
lemma excerpt_sum_allowedLoss_mul_log_le U : ∑ p ∈ U, D.allowedLoss p * .log p ≤ D.budget := by
  obtain := (HasLogBound.pos D : 0 < D.logX₁).le, D.hasLogUpper_of_le_of_nonneg
    (log_exp _ ▸ harmonic_eq_sum_Icc ▸ harmonic_floor_le_one_add_log D.x₁ D.le_of_hasLogBound)
  grw [sum_le_sum fun p _ ↦ ?_, (Icc 1 ⌊D.x₁⌋₊ ×ˢ range 4).sum_fiberwise_eq_sum_filter _
    (fun (c, r) ↦ [D.N, D.m * c - 1, c, D.m * c + 1][r]!)
    (3 * D.f * D.a * D.logB ^ 2 * _ * 2 / ·.1), filter_subset]
  simp_all [sum_product, division_def, ← mul_sum]; use D.le_of_hasLogBound
  simp [allowedLoss, lt_ceil]; split_ifs with h h
  · obtain := h.2.1.two_le, le_floor h.1.le
    rsuffices ⟨u, a, b⟩ : ∃ u ∈ @filter .., @ite .. ≤ 2 * p / Prod.fst u
    grw [loss, b, ← single_le_sum (by bound) a, h.1, log_exp, cast_div_le]; simp [field]
    split; obtain ⟨c, _⟩ | ⟨c, _⟩ := ‹_› <;> [use (c, 3); use (c, 1)] <;>
      grind [c.div_lt_iff_lt_mul, mul_le_mul_left c D.le_m]
    use (p, 2); grind [mul_div_left]
  grw [h, ← single_le_sum (by bound) (a := (1, 0)) (by simpa)]
  exacts [D.le_of_hasLogBound (by grind [log_nonneg, scale]), by positivity]

end Data
