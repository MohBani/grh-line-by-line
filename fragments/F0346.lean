-- Excerpt of grh-compact New/Curve/FormalParameter.lean:27 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.FormalParameter

section
open PowerSeries Algebra ComplexConjugate Finset IsUltrametricDist Nat
attribute [local simp] Subring.smul_def add_mem mul_mem derivative_exp

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let 0 ≠ δ ∈ 𝓞_K, δy_i ∈ Λ, and c_{i,x}/(δ̄d) integral under ι. Then the jet of ∏_i
(U_{y_i}θ)(∑_x c_{i,x}z_x) along any polynomial with coefficients in ι⁻¹𝔬, read in ℂ_p, lies
in 𝔬. -/
theorem CMLattice.excerpt_jet_theta_prod_integral {d} [PrimeSevenModEight d] (C : CMLattice d) {p} [Fact
  p.Prime] [PadicPlace p] {I σ} [Fintype I] [Fintype σ] {c : I → σ → _} {δ} (k : ∀ i x, ‖(ιₚ (conj
  δ))⁻¹ * c i x / d‖ ≤ 1) (u : δ ∈ quadInt d) (h0 : δ ≠ 0) {y : I → ℂ} (w : ∀ i, δ * y i ∈ C.Λ) Q :
  jet _ (.map ιₚ (.map ((valRingCp p).comap ιₚ).subtype Q)) (∏ i, (taylorVia ιₚ (C.twistedTranslate
  1 (y i) C.θ)).subst (linearSeries (c i))) ∈ valRingCp p := have ⟨L, _, l⟩ := C.exists_log_theta
  have s i : HasSubst ((ιₚ (conj δ))⁻¹ • linearSeries (c i)) := by simp
  let S := adjoin (valRingCp p)
    {f.substAlgHom (s i) | (i) (f ∈ C.phiSeriesRing.carrier ∪ {d⁄dX L, expSubst (-L)})}
  have m {i f} hf : _ ∈ S := subset_adjoin ⟨i, f, hf, rfl⟩
  have h {F} : F ∈ S → F.constantCoeff ∈ valRingCp p ∧ ∀ x, F.pderiv x ∈ S := by
    apply adjoin_induction
    rintro _ ⟨i, f, hf, ⟨⟩⟩
    simp [coe_substAlgHom]
    refine .imp_right (fun (h : (d • d⁄dX f).substAlgHom (s i) ∈ S) x ↦ ?_) ?_
    simpa [subst, linearSeries, MvPowerSeries.pderiv_X, coe_substAlgHom,
      ← Nat.cast_smul_eq_nsmul ℂ_[p], ← smul_assoc] using! S.smul_mem h ⟨_, k ..⟩
    obtain g | ⟨⟨⟩⟩ := hf
    use (C.isSeriesGenerator_translatedWpDeriv.norm_coeff_le_one g).1, by simp [*,
      C.deriv_mem_phiSeriesRing g]
    use by simp [*, ← coeff_zero_eq_constantCoeff, coeff_derivative], m (.inl ?_)
    simpa [*, ↓← mul_assoc, ↓← sq, ↓map_sqrt_neg_sq, smul_eq_C_mul, add_mem_cancel_right,
      taylorVia_translatedWp_mem_phiSeriesRing] using
      C.isSeriesGenerator_translatedWpDeriv.smul_mem ((valRingCp p).mul_mem
      (C.norm_le_one_of_isogeny (C.5 (sqrt_neg_mem_quadInt _))) l.2.2.2.2.1) (one_mem _)
    repeat simp_all [algebraMap_eq_smul_one, S, derivative_subst]
  (by apply Q.induction_on <;> simp_all [jet_mul_X, ← MvPolynomial.monomial_zero'] : ∀ F ∈ S, jet _
  _ F ∈ _) _ (prod_mem fun i ↦ (C.rescale_translate_eq_theta_pow_mul
    (exists_isIsogeny_of_mul_mem_lattice (C.5 (conj_mem_quadInt u))).choose_spec h0 (w i)).elim
  fun _ ⟨_, e⟩ ↦ by simpa [coe_substAlgHom, h0] using congr(substAlgHom (s i) $e ∈ S).ge (by aesop))

end
