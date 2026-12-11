-- Excerpt of grh-compact New/Heights/Heights.lean:65 at commit 72fead1, modified as described in REFERENCE.md.
import New.Heights.Heights

open Filter Finset IntermediateField Module Real AdjoinSimple
variable {c c' : ℝ} {y y' : PrimePadicIso → ℂ}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Product formula: if the constant family 1 has height at most c, then c ≥ 0.

Heights of families indexed by ℓ-adic embeddings; product formula. -/
lemma HeightLe.excerpt_nonneg (h : HeightLe c 1) : 0 ≤ c := by
  choose H _ _ d _ f _ g using by simpa [HeightLe] using h
  have := @NumberField.mk _ _ _ (adjoin.finiteDimensional (isAlgebraic_of_padic
    (by simpa using f ⟨default, ·⟩)).isIntegral)
  have k {F c} [NormedField F] [CharZero F] [IsAlgClosed F] (e : _ = _) (h : ∀ ι : _ ≃+* F, ‖ι H‖ ≤
      exp c) := show ‖algebraMap ℚ F (Algebra.norm ℚ (gen ℚ H))‖.log / finrank ℚ ℚ⟮H⟯ ≤ c by grw [
    Algebra.norm_eq_prod_embeddings, norm_prod, prod_le_prod₀ _ fun σ _ ↦
    (exists_ringEquiv_extend e ℚ⟮H⟯.val
    σ.1).choose_spec ⟨H, _⟩ ▸ h _] <;> simp_all [finrank_pos.ne', prod_pos, Subtype.ext_iff]
  grw [← g _ le_self_add, ← k rfl d, ← sum_le_sum fun l h ↦ @Padic.eq_padicNorm l .. ▸
    @PadicAlgCl.norm_extends .. ▸ k (@mk_complex_eq_mk_padicAlgCl ..)
    (f ⟨⟨l, (mem_filter.1 h).2⟩, ·⟩)]
  simp [← sum_div, field]; rw [log_product_formula (Nat.le_add_left ..), zero_div]
