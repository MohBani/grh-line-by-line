-- Excerpt of grh-compact New/Rows/GluedFormTheta.lean:172 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.GluedFormTheta

open Finset _root_.Nat CMLattice ComplexConjugate Fintype IsUltrametricDist Matrix Modulus
  MvPowerSeries PadicInt Parameters Real Sum
variable {E r n N m a} [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N] [Fintype m] [Fintype
  a] [WeilData E] {O : AuxPair E r n} {z} (V : DividedSplitting N m a O z) (s :
  Matrix a N O.chosenModulusSq.ResRing) (L : DividedLattice O)
section
omit [WeilData E]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- If j ∈ K₀ is 1 modulo M², then γ⁻¹jγ lies in K₀ and reduces to 1 at every chosen place. -/
theorem DividedLattice.excerpt_reduceAt_conj_eq_one j (t : O.chosenModulusSq.reductionK₀ j = 1) : ∃ h, ∀ i,
  Kf.reduceAt (O.chosenPlace i) ⟨L.γ⁻¹ * j.1 * L.γ,
  h⟩ = 1 := have F k (h : O.chosenModulusSq.reductionK₀ k = 1) c d :=
    reduction_levelModulus_eq_zero_iff.1 ((Kf.map_eq_one n).1 h c d)
  have H c d : star O.genIdele⁻¹.1 * (O.genIdele⁻¹ ^ 2 * (j.1.1.1 - 1) c d) ∈ _ :=
    mem_Ô.2 fun w ↦ by
    obtain _ := U.inv_val_eq_conjTranspose j.1,
      star_mem_Ô (mul_mem O.genIntAdele.2 (F j⁻¹ (by simp [t]) d c)), F j t c d
    obtain _ | _ := imp_iff_not_or.1 (@Set.disjoint_left.1 O.chosenModulusSq.disjoint_places_star
      w) <;> simp_all [-F, mem_Ô, places_levelModulus_false, genIdele_apply_of_notMem, sq,
      mul_assoc, v_inv, apply_ite star, @eq_comm n]
  have G a b : O.genIdele⁻¹ * ((L.γ⁻¹ * j * L.γ).1.1 - 1) a b ∈ Ô E := by
    rw [(by simp [mul_sub, sub_mul] : _ - 1 = L.γ⁻¹.1.1 * (j.1.1.1 - 1) * L.γ.1.1)]
    simpa [mul_apply, sum_mul, mul_sum, sq, mul_assoc, mul_left_comm, ← Units.coe_star,
      -Units.coe_star_inv] using sum_mem fun d _ ↦ sum_mem fun c _ ↦ mul_mem (mul_mem
      (L.integral a c) (H c d)) (star_mem_Ô (U.inv_val_eq_conjTranspose L.γ ▸ L.integral b d :))
  ⟨mem_Kf.2 (by simpa [sub_eq_add_neg, add_mem_cancel_right,
    ite_mem] using mul_mem O.genIntAdele.2 <| G · ·), fun i ↦ (Kf.map_eq_one _).2 fun a b ↦ by
    simp [← modulusResidue_reduction (O.levelModulus 1 _) (places_levelModulus_false.ge ⟨i, rfl⟩),
      reduction_levelModulus_eq_zero_iff.2, by simpa using G]⟩

end
