-- Excerpt of grh-compact New/DiscreteSeries/BesselExistence.lean:185 at commit 72fead1, modified as described in REFERENCE.md.
import New.DiscreteSeries.BesselExistence

open Matrix
open Fin Subgroup Complex ComplexConjugate Filling Finset IsHermInvolution MatMul MeasureTheory
  Norms.L2Operator
variable (𝔰 : Shape)
variable {𝔰} (s : 𝔰.besselGraph) {x : 𝔰.G₁} {ε} [p : Frame 𝔰 ε]
attribute [local simp] FI.level forall_fin_succ' BlockTriangular inclMatrix val_toBesselH_apply_coe
open ContinuousLinearMap ENNReal HCParam InnerProductSpace

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For continuous rep with ⟨v, rep(·)v⟩ = ψ_u, l `HCParam.HasLargeGap`, b ≥ 16, phase σ − σ̄ at x,
ν right Haar on `Shape.besselGraph`, ν(‖p⁻¹x⁻¹sxp − 1‖ ≤ 1) ≤ bⁿ|∫θ dν|: some Bessel W = W∗(deg·ψ)
has W(x) ≠ 0, ‖W(y)‖ ≤ ∫|ψ(x⁻¹sy)|dν, ∫(2/‖p⁻¹x⁻¹syp‖)^N dν ≤ b^{N+n}‖W(x)‖ for all y, N =
8·rank²+1; θ = `HCParam.laplaceIntegrand`, σ = `simpleRootSum`. -/
lemma excerpt_exists_isBesselFunction {𝔰 I ε} [Fintype I] [Frame 𝔰 ε] {x v A b l u n} {rep :
  _ →* unitaryGroup I ℂ} (c : Continuous rep) (hc : ∀ k, ⟪v, (besselValueRep rep k).1 v⟫_ℂ =
  u.dsCoeff k) (hG : l.HasLargeGap A) (b0 : 16 ≤ b)
  (La : 𝔰.besselGraphMeasure.real {s | ‖(subOnePair (besselPairHom x) s).1‖ ≤ 1} ≤ b ^ n * ‖∫ s,
  l.laplaceIntegrand u (besselPairHom x) (fun s ↦ simpleRootSum s.1.1 - conj (simpleRootSum s.1.1))
  s ∂𝔰.besselGraphMeasure‖) : ∃ W, HasPeakAt l rep W x (b ^ (8 * 𝔰.r ^ 2 + 1 + n)) := by
  have hj := isProperMap_fst_besselPairHom x
  let f y (s : 𝔰.besselGraph) := l.psiInFrame (x⁻¹ * (s.1.1 * y)) • wave (-simpleRootSum s.1.1) •
    (besselValueRep rep s.1.2⁻¹).1 v
  obtain ⟨C0, mf : Continuous f.uncurry, v1 : ‖v‖ = 1⟩ :=
    measure_ball_ne_top_of_isProperMap 𝔰.besselGraphMeasure hj 1, show Continuous fun _ ↦ _ • _ •
    WithLp.toLp 2 (_ *ᵥ _) by fun_prop [simpleRootSum, wave], by simpa using congr(√‖$(hc 1)‖)
  have nf y s := show ‖f y s‖ₑ = ‖(_ : ℂ)‖ₑ by
    simp [f, ← ofReal_norm, norm_smul, v1, Unitary.norm_map]; rfl
  have hd y := (lintegral_decay_le 𝔰.besselGraphMeasure hj .refl (frameEquiv (x⁻¹ * y))).trans_eq'
    (by simp [besselPairHom, ← map_mul, mul_assoc, -Fintype.card_sum]; rfl)
  have hb y := (hd y).trans' (lintegral_mono fun _ ↦ by grw [← norm_dsCoeff_le_pow hG
    (by simp [gapThreshold]; norm_cast; lia), ofReal_norm, ← psiInFrame, ← nf])
  have iF y : Integrable _ _ := ⟨by fun_prop, (hb y).trans_lt (by finiteness)⟩
  have E s y := (integral_mul_right_eq_self (f (s.1.1 * y)) s⁻¹).symm.trans (.trans
    (by simp [f, wave, simpleRootSum_mul, Filling.simpleRootSum_inv, mul_assoc, smul_smul,
    ← exp_add]; congr! 5; ring) ((wave _ • (besselValueRep rep s.1.2).1).integral_comp_comm (iF y)))
  erw [← le_ofReal_iff_toReal_le C0 (by bound), (congrArg _ (by simp [← hc, besselPairHom,
    laplaceIntegrand, f, wave, inner_smul_right, ← Unitary.star_eq_inv, star, adjoint_inner_right,
    neg_add_eq_sub, mul_assoc, mul_comm (cexp _), psiInFrame])).trans (integral_inner (iF x) v),
    ofReal_mul' (norm_nonneg _)] at La
  grw [norm_inner_le_norm, v1, one_mul, ofReal_norm] at La
  exact ⟨_, ⟨⟨mf.stronglyMeasurable.integral_prod_right, _, (toReal_mono (by finiteness) <|
    (enorm_integral_le_lintegral_enorm _).trans <| hb ·)⟩,
    (by simpa using E <| 𝔰.besselGraphChart ⟨⟨·, ·⟩, 1⟩), (by
    simpa [simpleRootSum_eq_zero_of_mem_besselH, wave] using! E <| 𝔰.besselGraphChart ⟨1, ·⟩)⟩, by
    ext1; simp [convolve, ← integral_smul]
    rw [integral_integral_swap ⟨⟨_, by fun_prop, .rfl⟩, (lintegral_prod_le _).trans_lt _⟩]
    simp [f, smul_smul, ← mul_assoc, integral_smul_const, (by
      simpa [psiInFrame.eq_1 l 1, ne_of_gt, ← mul_assoc, mul_right_comm _ (ofReal _)] using
        (isIdempotentKernel_psiInFrame hG).integral_inv_mul_translate · 1)]
    simp [enorm_smul, lintegral_const_mul', -enorm_mul]
    grw [hb, lintegral_mul_const'] <;> finiteness [(isIdempotentKernel_psiInFrame hG).2.comp_inv.2],
    measure_sublevel_ne_zero _ ∘
    _root_.le_zero_iff.1 ∘ (La.trans_eq <| by simp [·]), by simp [enorm_integral_le_lintegral_enorm,
    ← nf], fun y ↦ by grw [hd, La, pow_add, ENNReal.ofReal_mul (by bound), b0, mul_assoc]⟩
