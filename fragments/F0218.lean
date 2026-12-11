-- Excerpt of grh-compact New/DiscreteSeries/MinorExpansion.lean:18 at commit 72fead1, modified as described in REFERENCE.md.
import New.DiscreteSeries.MinorExpansion

open Ring Matrix Norms.Frobenius Complex intervalIntegral
variable {n} [Fintype n] {P Q X Y : Matrix n n ℂ} {ε h} {l : @HCParam n ε} {δ c : ℝ}
attribute [local simp] mul_add add_mul mul_assoc lie_def IsIdempotentElem.eq
  IsIdempotentElem.mul_self_mul IsStarProjection.isIdempotentElem principalMinor_eq_det coordProj

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For orthogonal projections P, Q and Hilbert–Schmidt norms, let ‖X‖ ≤ δ ≤ ½, tr([P,Q]Y) = 0,
‖[P,X]−Y‖ ≤ δc, ‖Y‖, ‖Q−P‖ ≤ c. Then det(1+PX) = exp(tr(Q·lg X) − ¼tr Y² + r) with |r| ≤
100δc², where lg is `logOneAdd`. -/
theorem excerpt_exists_det_compress_eq_exp_logOneAdd (hP : IsStarProjection P) (hQ : IsStarProjection Q) (hδ :
  δ ≤ 2⁻¹) (hX : ‖X‖ ≤ δ) (h0 : (⁅P, Q⁆ * Y).trace = 0) (h1 : ‖⁅P, X⁆ - Y‖ ≤ δ * c) (hY : ‖Y‖ ≤
  c) (hD : ‖Q - P‖ ≤ c) : ∃ r, (1 + P * X).det = cexp
  ((Q * logOneAdd X).trace - 4⁻¹ * (Y * Y).trace + r) ∧ ‖r‖ ≤ 100 * δ * c ^ 2 := by
  obtain ⟨p, ⟨δ0, _⟩ : 0 ≤ δ ∧ 0 ≤ c⟩ := norm_proj_mul_le hP hX, by grind [norm_nonneg]
  obtain ⟨a, ⟨i, d⟩, j, k⟩ := (norm_le_insert' _ Y).trans (by grw [hY, h1, hδ]),
    trace_mul_logOneAdd (p.trans hδ) 1, trace_mul_logOneAdd (hX.trans hδ) Q
  refine ⟨_, ?_, congr(‖$(integral_add (i.sub j) (.mul_const (continuous_ofReal.intervalIntegrable
    ..) (2⁻¹ * (Y * Y).trace)))‖).ge.trans
    ((norm_integral_le_of_norm_le_const fun s h ↦ ?_).trans (by aesop))⟩
  simp_all [det_one_add_eq_exp_trace_logOneAdd (p.trans hδ), integral_ofReal]; ring
  obtain ⟨⟨⟨_, f, F⟩, w⟩, ⟨_, e, E⟩, v⟩ := inv_one_add_bounds (norm_smul_le_of_le_one s hX),
    inv_one_add_bounds (norm_smul_le_of_le_one s p)
  set W := (1 + s • X)⁻¹; set V := (1 + s • (P * X))⁻¹; set A := ⁅P, X⁆; set D := Q - P
  let Z := W - 1; let N := Z * (A * Z + A) + A * Z
  rw [show _ + _ = trace ((P * D + Q * D - D) * (A - Y + Z * A - s • (N + A) * X)) - trace (s • (P *
    A) * ((N + A) * (V - 1) + N)) - trace ((D - P * D - P * D) * D * (X + Z * X)) - trace ((s / 2) •
    (A - Y) * (A + Y)) by
      linear_combination (norm := (
      simp +zetaDelta [hP, hQ, trace_mul_comm P, trace_mul_comm V, trace_mul_comm Y (_ * _),
        trace_mul_comm X (P * X), mul_sub, sub_mul]; ring))
        h0 + congr(($E * P * W * X * P + V * P * (A * ($F * P * (1 - W) + W * P *
      $f) - $f * X * P) + (1 - P) * $e * P * X - ⁅P, D⁆ * ($F * P * W - W * P * $f) * X).trace)]
  apply le_trans; apply_rules (transparency :=
    .reducible) (maxDepth := 99) [@norm_smul_le_of_le_one, norm_proj_mul_le hP, norm_proj_mul_le hQ,
    @norm_trace_mul_le, norm_sub_le_of_le, norm_add_le_of_le, norm_mul_le_of_le] <;> grind
  nlinarith [mul_nonneg δ0 (sq_nonneg c), sq_nonneg (δ * c)]

