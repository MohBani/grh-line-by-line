-- Excerpt of grh-compact New/Curve/PeriodDefs.lean:19 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.PeriodDefs

open NumberField Real

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Every automorphism σ of ℂ over K preserves the absolute value of s₀ = `Parameters.vacuumRoot`:
|σ(s₀)|² = rootDiscr(E)/√d. -/
lemma Parameters.excerpt_norm_gal_vacuumRoot P s (σ : Gal(ℂ/K P)) : ‖σ (vacuumRoot P s)‖ ^ 2 =
  rootDiscr (P.E s) / √P.d := by
  obtain ⟨k, h, ⟨⟩⟩ := WeilData.exists_chiFin_pow_eq_prod (P.α s)
  erw [rootDiscr, ← pow_left_inj₀, div_pow, ← prod_varpi_eq_rootDiscr_pow, pow_right_comm,
    ← norm_pow, ← map_pow]
  simp [vacuumRoot, by simpa [h.ne'] using congr(‖$(σ.commutes ⟨chiFin (P.α s) ^ k, by simp_all
    [prod_phi_eq_norm]⟩)‖)]
  simpa [ideleAbs_toAdele, Finset.prod_pow, infinitePlace_apply_varpi, chiFin, Circle.norm_coe,
    ← InfinitePlace.apply, Finset.prod_nonneg, NeZero.ne, chiAdelic, field] using
    (ideleAbs_eq_prod_of_v_eq_one (x := finIdeleIncl _ * star (finIdeleIncl _) * .map toAdele.1
    (.mk0 _ (P.relDifferentGen_ne_zero s))) (by simpa using v_alpha_mul_relDifferentGen) :)
  repeat positivity
