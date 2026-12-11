-- Excerpt of grh-compact New/Curve/ThetaProducts.lean:57 at commit 72fead1, modified as described in REFERENCE.md.
import New.Curve.ThetaProducts

open MvPowerSeries Finset ComplexConjugate LinearTopology NumberField IsLocalRing CharP
attribute [local simp] subst_comp_subst_apply subst_mul subst_smul constantCoeff_subst_eq_zero
  sum_pow_char_pow smul_sum pderiv_X sum_pow_char smul_pow Real.rpow_neg norm_p_eq_inv
variable {p Q J} [fp : Fact p.Prime] [CommRing Q] [CharP Q p] [Fintype J] (P : Parameters) (s)
namespace Parameters
variable [PadicPlace p]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let (p/d) ≠ 1, (w_i) a tight frame of length M, β ∈ 𝔬. Then z_{v,i} = βι(w̄_{i,v}) ∈ 𝔬, and in
characteristic p, modulo elements of valuation ≥ (1 − (p/d))/2,
∑_i z_{v,i}^{p^j} z_{v′,i} is β^{p^j+1}M if
v′ = −p^j v, else 0 (j odd or p = d). -/
theorem excerpt_exists_frame_rows_frob (hp : chiK P.d p ≠ 1) {w : J → _} {M} (hw : IsTightFrame w 1 M) β :
  ∃ z : _ → _ → valRingCp p, (∀ v i, z v i = β.1 * ιₚ (conj (Φ v (w i)))) ∧ ∀ (Q : Type)
  [CommRing Q] [CharP Q p] (g : _ →+* Q), (∀ x, ‖x.1‖ ≤ p ^ ((chiK P.d p - 1) / 2 : ℝ) → g x = 0) →
  ∀ j, Odd j ∨ p = P.d → ∀ v v', ∑ i, g (z v i) ^ p ^ j * g (z v' i) =
  ite (P.placeOfInt s (-p ^ j) * v = v') (g β ^ p ^ j * g β * M) 0 := by
  let N := P.N₁ s
  let x i := IsIntegralClosure.mk' (𝓞 (P.E s)) (N * w i) (algebraMap_mem_Ô.1 (by
    simpa [N, mul_assoc, finiteImage, WeilData.α] using mul_mem N₁_mul_α_mem (hw.1 i)))
  have hd := hp ∘ @chiK_eq_one_of_dvd P p s fp.1; obtain ⟨α, ⟨⟩⟩ : ↑N ∣ β := IsUnit.dvd (by
    simpa [← residue_ne_zero_iff_isUnit, cast_eq_zero_iff])
  let f v := ((ιₚ.comp (Φ v)).comp (algebraMap _ (P.E s))).codRestrict (valRingCp p)
    (id (norm_ringOfIntegers_le (ιₚ.comp _)))
  use fun v i ↦ f v (star (x i)) * α, by simp [f, x, field], fun Q _ _ g h j _ v v' ↦ ?_
  simpa [by simpa using (frob_ext hd (g.comp (f v)) j (.inr ⟨rfl, rfl⟩)).2 ⟨rfl, by
    obtain ⟨⟨⟨⟩, _⟩ | _⟩ := chiK_cases P.d p, h (f v (P.sqrtNegDInE s)), congr(√‖(f v (algebraMap _
      _ $(QuadField.sqrtNegDInt_sq P.d))).1‖) <;> simp_all [sqrtNegDInE, Real.sqrt_eq_rpow P.d,
      neg_div]⟩, apply_ite, sum_mul, ← iterateFrobenius_def, mul_mul_mul_comm _ (iterateFrobenius Q
    p j _), mul_right_comm _ (M : Q)] using congrArg (g · * (g α ^ p ^ j * g α)) (show
    ∑ i, f v (galOfPlaceInt (P.placeOfInt s (-p ^ j)) (x i)) * f v' (star (x i)) = ite (_ = v') (N *
    N * M) 0 by ext; simpa [f, x, ← phi_mul, mul_comm v, mul_mul_mul_comm _, mul_sum, apply_ite]
    using congr(N * N * ιₚ $(hw.2 ..)))

end Parameters
