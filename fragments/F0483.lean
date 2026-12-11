-- Excerpt of grh-compact New/Curve/JetDivisibility.lean:24 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.JetDivisibility

open Finset Real Matrix Valuation MvPolynomial Fintype IsUltrametricDist NormedField PolyRep

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For Y over 𝔬, any θ ∈ 𝔬 (θ = 0 allowed) and q = |θ| there are M_{σ,h} ∈ M_h(𝔬), with ∏|det M|
over all columns ≥ q^{∑`couplingCount`}, such that the pairings ∑_a m_a^{p^j} m′_a (j ∈ S, m of
M_{σ,h}Y_σ, m′ of M_{pr_jσ,h′}Y_{pr_jσ}) vanish modulo p and θ, unless h = 1 and σ ∈ ev, or
h = h′ = 1 and pr_jσ ∈ ev. -/
theorem excerpt_exists_null_coupling_frames {p : ℕ} [Fact p.Prime] {Φ n} [Fintype Φ] [Fintype n] (pr : ℕ → Φ →
  Φ) S N κ ev (Y : Φ → n → ℕ → valRingCp p) θ : ∃ M : ∀ _ h,
  Matrix (Fin h) (Fin h) _, ‖θ‖ ^ ∑ e ∈ S, ∑ σ, couplingCount p κ N
  ev σ (pr e σ) e ≤ ∏ j : Σ _, Fin N, ‖(M j.1 j.2).det‖ ^ κ j.1 j.2 ∧ ∀ {R} [CommRing R] [CharP R p]
  (g : _ →+* R), g θ = 0 → ∀ (j : S) σ {h} i {h'} i', ¬(h = 1 ∧ (σ ∈ ev ∨ h' = 1 ∧ pr j σ ∈ ev)) → g
  (∑ a, (M σ h i ⬝ᵥ (Y σ a ·)) ^ p ^ j.1 * M (pr j σ) h' i' ⬝ᵥ (Y (pr j σ) a ·)) = 0 := by
  delta couplingCount; extract_lets t r D
  choose ρ hρ using (@IsAIC.exists_pow_eq (valRingCp p) _ (.of_isIntegrallyClosedIn ℂ_[p]) <| p ^ ·)
  let A h e σ b s := (h = 1 → cond b σ (pr e σ) ∉ ev ∧ s = b) ∧ (ite (s ∧ h ≠ 1)
    ((D σ : ℝ) / p ^ e ≤ D (pr e σ)) (s = b → (t σ : ℝ) / p ^ e ≤ r (pr e σ) + t (pr e σ)) ↔ b)
  choose M hM v _ hA using fun τ h ↦ IndexDvd.of_det_dvd (det_diagonal (d :=
    fun ((e : S), σ, b, (o : Option (Fin h))) ↦ ite (cond b σ (pr e σ) = τ ∧
    A h e σ b o.isSome) (ρ (ite b e 0) θ) 1)).dvd le_rfl _ (fun j (e, σ, b, o) ↦ o.elim (∑ a,
    ite b (ρ e (Y (pr e σ) a 0)) (Y σ a 0 ^ p ^ ↑e) * Y τ a j) (diagonal 1 j)) (by simp)
  use M, ?_, fun g _ j σ h i h' _ _ ↦ ?_
  grw [← fun τ h ↦ show ‖(_ :
    valRingCp p)‖ ≤ ‖(M τ h).det‖ from (integer.integers _).le_of_dvd (hM ..)]
  simp (disch := intros; positivity) only [← rpow_mul_natCast, sum_mul, norm_prod,
    ← pow_boole, norm_pow, fun e ↦ show ‖ρ e θ‖ = ‖θ‖ ^ (p ^ e : ℝ)⁻¹ by
      simp [← congr(‖$(hρ e θ)‖), ← rpow_natCast_mul], ← S.sum_coe_sort, ← rpow_sum_of_nonneg,
    ← @sum_comm (Sigma _), min_def, Fintype.sum_prod_type]
  congr!
  split_ifs <;> simp [*, A, ite_and, Fintype.sum_sigma] <;> simp +zetaDelta [sum_range,
    sum_div, ← sum_add_distrib] <;> clear * - θ <;> grind [Nat.cast_eq_one]
  have D h b i o (_ : A h j σ b o.isSome) :=
    congr(g ($(hA (cond b σ (pr j σ)) h i) (j, σ, b, o) ^ p ^ ite b j.1 0)).symm
  simp [↓Option.forall, -pow_ite, @sum_comm n, hρ, mul_pow,
    @mul_sum n, mul_left_comm (M ..), ← mul_sum, ← map_pow _ (ρ ..), sum_pow_char_pow] at D
  obtain ⟨⟨⟩, ⟨⟩, H, ⟨⟩⟩ : ∃ b s, A (b.rec h' h) j σ b s ∧ 1 = s.rec (b.rec h h') 1; simp; lia
  repeat simp [sum_pow_char_pow, mul_pow, mul_assoc, mul_comm (∑ _, _), ← mul_sum, *, dotProduct]

