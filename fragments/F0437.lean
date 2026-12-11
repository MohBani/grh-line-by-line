-- Excerpt of grh-compact New/Rows/RowVolume.lean:37 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.RowVolume

open Finset Fint LinearMap Module
variable {U V} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] {P} (D : Data P)

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- There are c(ϑ) with 0 ≠ 𝔷(ϑ) = |c(ϑ)|^D ∏_{j=1}^m λ_j(ϑ^j), D = `Data.rowDim`, for all ϑ whose
first m powers are twists; under `Data.IsFitFamily`, |c(θ(ι))/c(1)|^{−2} has height at most
2m²t·x^999. Here λ_j(ϑ^j) is `Data.liftVolume` ϑ j.

The rows repay the cost of the idle directions. -/
lemma Data.excerpt_volume_iota_eq_prod_liftVolume : ∃ c, D.CostsSquares (D.m * D.m) c ∧ ∀ ϑ, D.𝔷 ϑ ≠ 0 ∧
  D.𝔷 ϑ = ‖c ϑ‖ ^ D.rowDim * ∏ j ∈ Icc 1 D.m, D.liftVolume ϑ j := by
  choose! A n H using (@auxLift_injective_and_hasSum_inner _ D ⟨·, ·⟩)
  choose! C _ g using D.hasSum_inner_triLift false
  choose! p e e' using fun (ϑ : D.MFoldTwist) i h ↦
    D.exists_common_hecke_rallis (ϑ.pow _) _ (a' := _ * (D.auxPair ϑ 1).gramFactor)
    (V := D.spaceY 0) (fun _ ↦ (g i h ϑ · _)) (H (i + 1) (by simpa) _).2
  choose _ k _ t K using (exists_isTriangle ..).choose_spec.inner_weightedChain_eq rfl (fun ϑ i ↦
    C i • D.heckeOnGood _ _)
    (fun i h ϑ x ↦ (e ϑ i h x ·.1 |>.trans (inner_smul_right ..).symm)) _ _ (zero_add _)
  refine D.stdLevelIndex_lastResLevel_eq.elim fun γ ⟨l, H⟩ ↦
    ⟨_, k.mul (.of_norm_sq_eq_mul_card_zpow (c := fun ϑ ↦ (∏ i : Fin D.m, C i /
    A i.succ) * Nat.card (WeylIndex (D.Y D.m) D.columnsY) * γ * Nat.card (D.𝔪 ϑ 0).ResRing ^ l) 0 _
    (l * 2) (by simp [mul_pow, zpow_mul]; rfl)) .refl, fun ϑ ↦ ⟨by simp [𝔷, ker_eq_bot,
    normDet_eq_zero_iff_ker_ne_bot], prod_Ico_add' (D.liftVolume ϑ) 0 _ 1 ▸ ?_⟩⟩
  obtain ⟨L, Z⟩ := fun i ↦ congr((‖$(normDet_sq_eq_pow_mul_det (goodLift ..) (D.heckeOnGood _ _)
    fun _ _ ↦ e' ϑ _ (Fin.isLt i) ..)‖ : ℂ)), congr((‖$(normDet_sq_eq_pow_mul_det (D.Θ ϑ) _ fun x
    y ↦ by erw [inner_iotaAtLevel, K, ← mul_assoc]; rfl)‖ : ℂ))
  simp [𝔷, liftVolume, prod_range, D.det_heckeOnGood_eq (hasRigidLabels_spaceW _ ⟨_,
    _⟩) D.hasRigidLabels_spaceY_zero, ← D.finrank_rows_eq_finrank_goodForms ⟨_, _⟩, *] at L Z ⊢
  simp [*, univ.prod_pow, div_pow, prod_eq_zero_iff, div_eq_iff, mul_div,
    div_mul_eq_mul_div, eq_div_iff]; ring
