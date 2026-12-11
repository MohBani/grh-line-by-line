-- Excerpt of grh-compact New/Curve/LiveSum.lean:96 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.LiveSum

noncomputable section
namespace Data
variable {P} (D : Data P) (p : ℕ) (τ h)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- If (p/d) ≠ 1, the sum of p^{−e} over the e ≥ 1 with e odd or p = d is (1/(p − 1) − ρ_p)/ω_p,
where ω_p = (1 − (p/d))/2 and ρ_p is `nonsplitWeight`. -/
theorem _root_.excerpt_hasSum_live_inv_pow {d p : ℕ} [Fact d.Prime] [Fact p.Prime] (h : chiK d p ≠ 1) c :
    HasSum (fun e ↦ ite (0 < e ∧ (Odd e ∨ p = d)) (c / p ^ e : ℝ) 0)
    (2 / (1 - chiK d p) * c * (1 / (p - 1) - nonsplitWeight d p)) := by
    convert! (((@hasSum_geometric_of_abs_lt_one p⁻¹ _).sub (@hasSum_geometric_of_abs_lt_one
  (chiK d p / p) _)).div_const 2).mul_left _ using 2 <;> obtain ⟨⟨⟨⟨⟩⟩⟩ | _⟩ := chiK_cases d p,
  @Padic.norm_p_lt_one p <;>
  simp_all [nonsplitWeight, neg_one_pow_eq_ite, ↓div_pow, zero_pow_eq] <;> grind [NeZero.natCast_ne]

end Data
end
