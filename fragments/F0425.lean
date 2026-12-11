-- Excerpt of grh-compact New/Curve/FrameSections.lean:22 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.FrameSections

open Finset CMLattice Complex ComplexConjugate Fintype MeasureTheory MvPowerSeries NormedSpace
  NumberField Space WeilData

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For V with all signs 1 and f in the finite part, the Taylor series at 0 of u ↦ Θ_f(u·a·v) is
obtained from T_a f by substituting v_i·u for each variable z_i. -/
theorem Space.excerpt_taylor_line_eq_subst_jetSeries {E n} [Field E] [CMType E] [WeilData E] [Fintype n] {V :
  Space E n 1} {f} (hf : f ∈ V.finitePart) a v : taylorAtZero (entireTheta f <| a • · • v) =
  (V.jetSeries a f).subst (linearSeries fun _ ↦ v ·) := by
  ext k
  let L := a • ∑ p, innerSLFlip ℂ (v p) ∘SL .proj p
  rcases (hasFPowerSeriesAt_iff (p := .ofScalars ℂ _) (z₀ := 0).2
    (.of_forall fun t ↦ by simpa [mul_pow, mul_assoc, div_eq_inv_mul, mul_left_comm] using
    hasSum_integral_of_dominated_convergence (μ := realMeasure _) _ (by fun_prop [realVac]) (fun _ ↦
    .of_forall (by simp; grw [L.le_opNorm ·, norm_apply_le])) (by simp [Summable.mul_right,
    expSeries_div_summable]) (by simpa [tsum_mul_right, exp_eq_tsum_div, Real.exp_eq_exp_ℝ,
    mul_assoc] using (integrable_exp_mul_realVac (_ * _)).mul_const _) (.of_forall fun w ↦
    .mul_right
    (realVac w * f (realVec w)) (expSeries_div_hasSum_exp (t * L w))))).choose_spec.factorial_smul 1
    k, (jet_subst_linearSeries (.replicateCol _ v) (.X () ^ k) (V.jetSeries a f)).symm
  simp_all [entireTheta_eq_integral, L, mul_sum, linSubst, MvPolynomial.X_pow_eq_monomial, ↓map_pow,
    mul_assoc, ↓theta_integrated,
    holCoord_eq, iteratedDeriv, mul_left_comm, exp_eq_exp_ℂ, linearSeries]

