-- Excerpt of grh-compact New/Rows/ComparisonForms.lean:170 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.ComparisonForms

noncomputable section
open Finset Real ComplexConjugate Data WeilData Submodule Function.Embedding MeasureTheory LinearMap
  Fintype LevelPlaces AuxPair
variable {P} {D : Data P} (j : D.LiftIndex)
variable (ϑ : D.Twist)
attribute [local simp] apply_eq_evalForm map_classSum levelOf_le_Kf classSum

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- If Ξ is a good form on V_j, killed by the Hecke polynomial at a split place w off the level,
evaluated at `AuxPair.testValue` w, and
orthogonal to the lifts of good forms, then the functions θ°ζ_i (`Data.tableTheta`) of the table
ζ = gl* Ξ, gl = `comparisonForm`, all vanish. -/
theorem excerpt_tableTheta_adjoint_eq_zero {w} {hw : _ ≠ w} {hS Ξ} (h : Ξ ∈ (groupAlgAction _ D.e₀).range ⊓
  ((D.auxPair ϑ j).heckePolyOnForms hw hS ((D.auxPair ϑ j).testValue w)).ker ⊓
  (D.goodLift ϑ j).rangeᗮ) i g : tableTheta j ((comparisonForm j ϑ).adjoint Ξ ⟨i, ·⟩) g = 0 := by
  obtain ⟨⟨⟨x, a⟩, z⟩, N, _⟩ := h, rank_bounds_card_bigIndex j, D.card_V
  have H := (splittingV j ϑ).stdClassSum_inner_productForm_eq_zero (D.fitsParams_auxPair _ j)
    ((liftTamePart_eq_of_mem_Q ..).trans_ne <| ϑ.psi_ne_one _ ·.2) (fun i _ h ↦ range_le_ker_iff.2
    ((map_mul ..).symm.trans (by erw [D.reflectionSum_mul_e₀ i (D.omega_zpow_mul_pow_eq_one j (ϑ.1.5
    _ fun h ↦ (D.levelNorm_mem_and_notMem_of_mem_Q ϑ (.inl h)).2.1 i.2.2.1)) h rfl, map_zero])) x)
    (by rw [← (exists_theta_to_principalForms ..).choose_spec j.2,
    inner_self_eq_zero.1 ((adjoint_inner_left ..).symm.trans ((D.isCentralProj_e₀.1.map
    _).mem_range_iff.1 x ▸ (innerAt_groupAlgAction _ D.isCentralProj_e₀ ..).symm.trans (z _ ⟨⟨_, _,
    rfl⟩, groupAlgAction_auxLift ..⟩)))]; rfl) a (by omega) D.ideal_untwistedModulus_eq_span
  simp [↓D.classAut_eq_bot_of_le_chosenLevel (n :=
    D.SmallIndex) (D.principalLevel_le_chosenLevel ⟨_, sq _⟩) (by simp [N]; omega)] at H
  refine .trans ?_ ((adjoint_inner_right (comparisonForm j ϑ) (.toLp 2 fun b ↦
    ite (b.1 = i) (star ∘ kernelVector (untwistedAuxPair j) (upsilonU1 ^ (D.m / 2 - j : ℤ))
    (D.untwistedModulus 2) (Pi.single (inclMatrix _ .inl) 1) _ g b.2.out) 0) Ξ).trans ?_)
  · rw [PiLp.inner_apply, sum_prod_type, Fintype.sum_eq_single i (by simp +contextual)]
    simp [tableTheta, kernelVector, inner, letterPoly, toPoly, linearCombination_apply,
      ← modKernelBilin_apply, entrywise]; rfl
  simp [comparisonForm_apply, @sum_prod_type _ _ D.SmallClasses, ← classSum_sum, -classSum]
  simpa [↓classAut_rowFixingLevel_eq_bot, inner_smul_left, sum_inner] using
    .inr (sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by split_ifs; exacts [H .., by simp])

end
