-- Excerpt of grh-compact New/Rows/Carrier.lean:80 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.Carrier

open Subgroup Fintype IsLevel MatMul Matrix MeasureTheory Space WeilData Ideal.Quotient
variable {E n b : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype b] {𝔪}

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let α be tame with character χ mod 𝔪, v_P fixed by U(b)(ℝ), F left invariant under
H = `rowStabilizer`. The class sum at level K₀ of the kernel with datum χ(det x″)F(x″⁻¹x′) equals
that at level H with datum `columnDatum`(x″_e)·1[x″ is 1 off e]·F(x′). -/
lemma excerpt_stdClassSum_rowStabilizer_eq {r c S} [Fintype r] [CommRing S] {s α β γ χ P g} {W : Space E _
  s} (hα : IsTameFor 𝔪 α γ χ) (hP : ∀ u, realPairWeil (s := s) (s' := 1) γ 0 (1, u) (polyVector _
  P) = polyVector _ P) (φ : 𝔪.ResRing →+* S) (w : Matrix c b S) (e : r ↪ b) {F : Matrix b n _ → ℂ}
  (hF : ∀ A ∈ rowStabilizer φ w e, ∀ y, F (A.1 * y) = F y) : stdClassSum
  (𝔪.levelOfSubgroup (rowStabilizer φ w e)) (modKernelI W α β 𝔪 (fun x ↦ columnDatum χ φ w e
  (x.toCols₂.submatrix id e) * ite (FixesColsOff e x.toCols₂) (F x.toCols₁) 0) P g) = stdClassSum
  (Kf E b) (modKernelI W α β 𝔪 (fun x ↦ χ x.toCols₂.det * F (x.toCols₂⁻¹ * x.toCols₁)) P g) := by
  rw [stdClassSum, ← (eq_inv_smul_iff₀ (by simp)).1 (classIntegral_eq_of_le ?l ?s le),
    ← classIntegral_eq_classSum (Subtype.forall'.2 fun k h ↦ ?_), eq_comm,
    classIntegral_sum Finset.univ (fun _ ↦ .id ℂ) (fun q : _ ⧸ rowStabilizer φ w e ↦
    ↑(liftMod q.out)) (fun _ ↦ ⟨?l, isOpen_mono ?s isOpen⟩) fun h ↦ ?_]
  simp [Rat.smul_def, 𝔪.stdLevelIndex_levelOfSubgroup, index]
  dsimp; rotate_left 2
  · rintro _ ⟨δ, rfl⟩ h; refine .trans ?_ ((pairThetaKer ..).swap.theta_rat_mul _ ⟨δ, rfl⟩ h)
    nth_rw 1 [modKernelI, modKernel, modDatum, ← hP (ratEmbed _ δ).1, ← pairWeil_integrated_right
      (ha := hα.2.choose_spec.1), ← pairTheta_mul]; simp [modDatum, pairTheta, embFin, Prod.mul_def]
  rintro _ ⟨k, m, rfl : k.1 = _⟩ h
  all_goals
    simp only [columnDatum_mul_ite_eq _ _ w e hF, ↓modKernel_mul_Kf_right, hα.apply_det,
      ← modKernelBilin_apply, ← LinearMap.sum_apply, ← map_sum]
    congr with x; rw [← x.fromCols_toCols]; generalize x.toCols₂ = y
    obtain _ | ⟨y, rfl⟩ := em' (IsUnit y) <;> simp_all [χ.map_nonunit, isUnit_iff_isUnit_det,
      ← mul_assoc (χ _), ← map_mul, ← det_mul] <;> norm_cast <;>
      simp_all [← QuotientGroup.eq, mul_mem_cancel_left]
