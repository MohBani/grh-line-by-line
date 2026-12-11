-- Excerpt of grh-compact New/Lift/ExponentLattices.lean:32 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- For n ≠ 0 there are g in Γ', a unit ω and υ, X in A_inf with g p_a = ω p_a, p_a ∣ gs − s for
all s in S, zτX = ω^n − 1, and υX ≡ p^{cost(a,n)} modulo p_a = φ^a E. -/
lemma Lift.KummerChart.excerpt_exists_depth_step (hn : n ≠ 0) : ∃ g : galMonoid, ∃ ω : _ˣ, ∃ υ X,
  g • (k.frobE a).1 = ↑ω * k.frobE a ∧ (∀ s : k.S, (k.frobE a).1 ∣ g • s - s) ∧
  (k.frobE a).1 ∣ υ * X - p ^ cost a n ∧ zTau * X = (ω ^ n).1 - 1 := by
  obtain ⟨⟨g, hg⟩, ⟨F, ⟨G, hG⟩, T⟩, ⟨t, ht⟩, u, he⟩ := exists_smul_z (p ^ a),
    exists_derivative_dvd_p_pow,
    exists_add_pow_prime_eq P.out (theta tau) 1, k.associated_E_mul_tau_mu
  obtain ⟨⟨ω, h₀⟩, D⟩ := k.associated_smul_E (toGp g.1), zTau_mul_E_dvd_smul_sub ⟨_, g, rfl⟩ k.E
  erw [← h₀, ← mul_sub_one, mul_comm, mul_dvd_mul_iff_left k.E_ne_zero] at D
  have A : Associated (ω.1 ^ n.natAbs - 1) ((ω ^ n).1 - 1) :=
    n.rec (by simp) (⟨-ω⁻¹ ^ ·.succ, by simp [sub_mul, ← mul_pow]⟩)
  obtain ⟨⟨X, hX⟩, r, hr⟩ := (k.zTau_dvd_phi_pow_smul a).trans
    (_root_.map_dvd (toRingHom _ _ («φ» ^ a)) ((D.trans (sub_one_dvd_pow_sub_one ..)).trans A.dvd)),
    (F.map (algebraMap ..)).binomExpansion k.z.1 (toGp g • k.z - _)
  have ⟨υ, _⟩ := theta_surjective.exists.1 (?_ : thetaPhiInv a X ∣ p ^ cost a n)
  use ⟨_, g, rfl⟩, .map (toRingHom _ _ («φ» ^ a)).1 ω, «φ» ^ a • υ, X, by
    erw [frobE_eq, smul_phi_pow_comm, ← h₀]; simp [mul_comm], k.dvd_smul_sub_of_fixesLambda (hg ▸ by
    simp [frobE_dvd_iff, ← iterate_frobEnd_teichmuller, ← phi_pow_smul]) (fixes g).1, by
    simp [frobE_dvd_iff, *, mul_comm], by simp [← hX, smul_sub, ← map_zpow]
  grw [← mul_dvd_mul_iff_left (not_frobE_dvd_zTau a ∘ frobE_dvd_iff.2), ← map_mul, ← hX,
    toRingHom_apply, thetaPhiInv_phi_pow, A.dvd', lifting_the_exponent theta_surjective ω k.z
    k.chart.4 (dvd_of_mul_left_dvd D) (D.rec fun d e ↦ by
    simp [e, zTau, mul_pow]; grw [← sub_eq_of_eq_add (sub_eq_of_eq_add ht),
      ← pow_dvd_pow (theta k.z) P.out.two_le, ← dvd_pow_self (theta d) out]
    use -t; simp [tau, (map_pow _ epsRoot p).symm.trans untilt_epsTilt]; ring) (by omega)]
  erw [add_sub_cancel, eval_map_algebraMap, aeval_algHom_apply (AlgHom.mk (toRingHom ..) (fixes
    g).1), hg, ← sub_one_mul, ← mul_geom_sum, ← mu, ← he, toRingHom_apply] at hr
  simp [hG, ← h₀, k.E_ne_zero, mul_assoc, mul_left_comm _ k.E.1, ← mul_add, sq] at hr
  apply_fun theta at hr
  simp [k.theta_E, k.smul_theta_of_fixesThetaZ (fixes g), ← sub_eq_iff_eq_add', ← sub_one_mul] at hr
  grw [map_sub, map_one, Dvd.intro _ hr, T, u.coe_dvd (a := 1), cost, padicValInt]
  cases a; simp [zTau]; ring_nf; rfl
  grw [k.theta_z_dvd_p, tau_dvd_xi_sub_p]
  simp +arith [← pow_succ, ← pow_succ', ← pow_add, pow_dvd_pow, dvd_mul_of_dvd_right]

end
