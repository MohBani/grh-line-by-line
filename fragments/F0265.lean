-- Excerpt of grh-compact New/Rows/Carrier.lean:52 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.Carrier

open Subgroup Fintype IsLevel MatMul Matrix MeasureTheory Space WeilData Ideal.Quotient
variable {E n b : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype b] {𝔪}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let ββ′ be tame for (𝔪,χ), 𝔫 ∣ 𝔪, κΣ_hΞ(h)θ^{V,I_b}[χ∘det,1](x,h) = F(x), and κ′Σ_u
K(Φ,h,u) = ∫θ^{V,I_b⊕U}[Ψ,P](x,(h,g))dx for all χ⁻¹-partners Φ, Ψ. Then for Φ(x′,x″) = χ(det x″)Σ_k
f(x″⁻¹x′k), k in GL_b(O/𝔫): κκ′|GL_b(O/𝔫)|⁻¹Σ_uΣ_hΞ(h)K(Φ,h,u) = ∫F·θ^{V,U}[f,P](·,g).

Exchange of theta kernels with explicit determinant polynomials. -/
theorem excerpt_explicit_matching_of_sum {s t} (V : Space E b t) {𝔪} (U : Space E n s) {a β β' e χ} (hχ :
  IsTameFor 𝔪 (β * β') e χ) {Ξ F : _ → ℂ} {κ} (hF : ∀ x, κ * stdClassSum (Kf ..) (fun h ↦
  Ξ h * modKernelI V a β 𝔪 (χ ·.det) 1 x h) = F x) 𝔫 (φ : 𝔪.ideal ≤ 𝔫.ideal) f {P g} {K : _ → _ →
  _} {κ'} (hK : ∀ Φ Ψ, IsPartner ⊤ (.refl _) χ⁻¹ Φ Ψ → ∀ h, κ' * stdClassSum (Kf E n) (K Φ h) = ∫ x,
  modKernel V ((stdSpace ..).sum U) a (β * β') 𝔪 Ψ (renameRowsCols .inr id P) x (.sum ((1, h),
  g)) ∂V.quotMeasure) : κ' * (κ / card (GL b 𝔫.ResRing)) * stdClassSum (Kf ..) (stdClassSum (Kf ..)
  fun h ↦ Ξ h * K (fun x ↦ χ x.toCols₂.det * ∑ k : GL b 𝔫.ResRing, f ((x.toCols₂⁻¹ * x.toCols₁).map
  (factor φ) * k.1)) h ·) = ∫ x, F x * modKernel V U a β' 𝔫 f P x g ∂V.quotMeasure := by
  simp_rw [modKernel, ← modDatum_factor φ, ← modKernel.eq_1, @classSum_comm (Gf E n), mul_classSum]
  let Ψ y := χ (toRows₁ y).det * f (y.toRows₂.map (factor φ))
  have d P h := (fun c ↦ And.intro ((isRapid_modKernel V ((stdSpace ..).sum U) a (β * β') hχ.1 (Ψ :=
    Ψ) (fun y h ↦ ⟨fromCols y.toRows₁⁻¹ 0, y.fromRows_toRows ▸ by simp_all [-fromRows_toRows, Ψ,
    χ.apply_eq_zero_iff]⟩) P h).integrable c) fun x : Kf E b ↦ V.integral_comp_mul_right x
    (pairThetaKer ..).theta_rat_mul c) (by fun_prop [modKernel])
  specialize hK _ (∑ i : GL b 𝔫.ResRing, (χ (𝔪.reductionK₀ (liftMod i)).det)⁻¹ •
    (Ψ <| · * (𝔪.reductionK₀ (liftMod i)).1)) ((funext (fromRows_toRows · ▸ by
    simp [-fromRows_toRows, ← mul_assoc, ← Finset.mul_sum, Ψ, χ.apply_eq_zero_iff, inv_mul_eq_div]
    use (em _).imp_left fun h ↦ Finset.sum_equiv (.mulLeft (.map (factor φ) (-.mk'' _ h)⁻¹))
      (by simp) (by simp [Matrix.map_neg]))).subst
    (partner_block _ _ (∑ g : GL b 𝔫.ResRing, (f <| ·.map (factor φ) * g.1))))
  simp_all [← mul_classSum, mul_left_comm κ', ← modKernel_sum_right, ← hF, mul_assoc, Ψ,
    modKernel_mul_Kf_left, ↓hχ.apply_det]
  simp_all [← modKernelBilin_apply, classSum, Rat.smul_def, Finset.mul_sum,
    Integrable.const_mul, ← mul_assoc, integral_finsetSum]; field

