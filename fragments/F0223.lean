-- Excerpt of grh-compact New/DiscreteSeries/TwoFactorSetup.lean:119 at commit 72fead1, modified as described in REFERENCE.md.
import New.DiscreteSeries.TwoFactorSetup

noncomputable section
open Finset Matrix Norms.Frobenius Complex ComplexConjugate Set ComplexOrder Int HCParam Sgn
variable {n m X S : Type} [Fintype n] [Fintype m] [Fintype X] [Group S] {ε} (l : @HCParam n ε) {η}
  (k : @HCParam m η) (j : S →* USign ε × USign η) (τ : X → m) (B : ℝ) {M} (e : X ⊕ Fin M ≃ n) (φ :
  S → ℂ) {u : Matrix X X ℂ}
attribute [local simp] diagonal_apply phase Matrix.mul_apply
variable {l k j τ B e φ}
open MatMul

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Assume `IsTwoFactor`, B ≥ 1, 0 < r ≤ 1/100. If j(s) = (g, g') has ‖g−a_g‖²+‖g'−a_{g'}‖² ≤ r²
(Frobenius, a the block diagonal part), some t has θ(t) = θ(s), θ = `HCParam.laplaceIntegrand`, with
both components of j(t)−1 of norm ≤ 10r. -/
theorem IsTwoFactor.excerpt_exists_near_one (H : IsTwoFactor l k j τ B e φ) r (hB : 1 ≤ B) (e0 : 0 < r) (he :
  r ≤ 100⁻¹) s (h : ‖(j s).1.1.1 - blockDiagPart ε (j s).1‖ ^ 2 + ‖(j s).2.1.1 - blockDiagPart η
  (j s).2‖ ^ 2 ≤ r ^ 2) : ∃ t, l.laplaceIntegrand k j φ s =
  l.laplaceIntegrand k j φ t ∧ ‖(subOnePair j t).1‖ ≤ 10 * r ∧ ‖(subOnePair j t).2‖ ≤ 10 * r := by
  let χ i : ℤ := (e.symm i).elim 0 1
  obtain ⟨K, R⟩ := H.exists_diagonal, norm_sq_add_re_trace_le (j s).1 B (3 * B) χ (-l.lowestKType),
    H.phase_eq s ▸ H.re_phase s, norm_sq_add_re_trace_le (j s).1 (-1) 0 χ (-χ),
    norm_sq_add_re_trace_le (j s).2 0 _ 0 _ (mod_cast H.weight_bounds_right)
  set Q := inclMatrix ℂ _
  have : Qᴴ * Q = 1 ∧ intDiagonal χ = 1 - Q * Qᴴ ∧ signMatrix ε * Q = Q := by
    simp [← ext_iff, reindex_equiv e, Q, inclMatrix, signMatrix, χ, H.sign_inl]
  simp [reindex_equiv e, χ, H.weight_eq_zero, ← diagonal_neg, -Matrix.mul_sub, -Matrix.sub_mul] at *
  set c := _ * (subOnePair j s).1
  have : ‖c‖ ^ 2 ≤ 6 * r ^ 2 := by nlinarith [R (by bound) (by grind [IsTwoFactor, IsSteep])]
  have ⟨⟨_, f, _⟩, v⟩ := inv_one_add_bounds (norm_smul_of_nonneg one_half_pos.le c).le
  set W : Matrix n n ℂ := _⁻¹
  let N := (subOnePair j s).1 * W * Q
  have a := mem_unitaryGroup_iff (A := 1 + Nᴴ * Q).2 (by
    linear_combination (norm := (simp [star, N, c, *, IsHermInvolution.isHermitian.eq,
      ← (signMatrix ε).mul_assoc Q]; module)) congr(Qᴴ * Wᴴ *
      $((j s).1.2) * W * Q - (signMatrix ε * $f * Q)ᴴ * N - Nᴴ * signMatrix ε * $f * Q))
  let ⟨s₀, h₁, h₂⟩ := K _ a
  let T := (subOnePair j (s₀ * s)).1
  obtain ⟨k₁, k₂⟩ := dsCoeff_mul_eq_of_zero_weight_block (⟨H.sign_inl ·, H.weight_eq_zero _⟩)
    h₁ congr($(j.map_mul _ s).1), H.trace_eq _ ▸ dsCoeff_mul_eq_of_zero_weight_block
    H.sign_weight_right h₂ congr($(j.map_mul _ s).2), ((re_le_norm _).trans (norm_trace_mul_le
    (norm_sub_le T c) v)).trans_eq' (by linear_combination (norm := (simp +zetaDelta
    [eq_add_of_sub_eq h₁, Q.trace_mul_comm, star, ← Qᴴ.mul_assoc Q, *]; ring)) congr(($(a.2) +
    Nᴴ * Q * Qᴴ * $f * Q).trace.re) : _ = c.trace.re - T.trace.re), sq_nonneg (‖T‖ - 2 * ‖c‖)
  use s₀ * s, by simp [laplaceIntegrand, H.phase_mul, ← H.phase_eq, ↓k₁, ↓k₂], ?_, ?_ <;> nlinarith

end
