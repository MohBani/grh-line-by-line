-- Excerpt of grh-compact New/Lift/ExponentLattices.lean:68 at commit 72fead1, modified as described in REFERENCE.md.
import New.Lift.ExponentLattices

noncomputable section
open Finset Algebra MulAction MulSemiringAction NeZero Pointwise Polynomial Set Submodule
  Lift.FrobGroup
variable {p} [P : ThePrime p] [Γ : GroupOverGp p] [k : Lift.KummerChart Γ]
variable {O} {L : Lift.KummerChart.JumpLattice O} (l i a) {n : ℤ} (c : ℕ → ℤ → ℤ)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- There are p^{d+3a} elements t_l of Γ', d = `Lift.KummerChart.differentExp`, such that φ^a(E)
divides g(∑ t_l s) − ∑ t_l s in A_inf for all g in Γ' and s in S. -/
lemma Lift.KummerChart.excerpt_exists_depth_step_zero : ∃ t : Fin (p ^ cost a 0) → galMonoid,
  ∀ (g : galMonoid) (s : k.S), (k.frobE a).1 ∣ g • ∑ l, t l • s.1 - ∑ l, t l • s.1 := by
  choose t _ using exists_smul_z
  use (⟨_, t ·, rfl⟩), fun ⟨_, g, rfl⟩ s ↦ (k.exists_dvd_sub_sum_z_pow a rfl s).rec fun w e ↦ ?_
  simp [frobE_dvd_iff, k.dvd_iff_coe_dvd] at *
  simp_rw [e, smul_sum (r := toGp (t _).1)]; rw [sum_comm, smul_sum]; congr! with m
  obtain ⟨n, e⟩ | h := em (p ^ a ∣ m)
  simp [e, pow_mul, ← phi_pow_smul_z, smul_def', ← thetaPhiInv_smul, fixes]
  have Z := by simpa [← theta_teichmuller, ← thetaPhiInv_phi_pow a, phi_pow_smul, ne,
    ← map_pow, ← ofAdd_nsmul] using isPrimitiveRoot_untilt_epsPow (.ofAdd (p ^ a)⁻¹)
  have := (mul_geom_sum (_ ^ m.1 : OC) (p ^ cost a 0)).trans (by
    rw [pow_right_comm, (Z.pow_eq_one_iff_dvd _).2 (by simp +arith [cost, pow_dvd_pow])])
  simp_all [← mul_sum, ← sum_mul, pow_right_comm _ _ m, sum_range,
    ← Z.pow_eq_one_iff_dvd, ← thetaPhiInv_smul, mul_pow, smul_def', fixes]

end
