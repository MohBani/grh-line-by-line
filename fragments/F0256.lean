-- Excerpt of grh-compact New/Rows/GluedFormTheta.lean:259 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- For every matrix s modulo M² there is a lattice L glued for s (`DividedSplitting.IsGlued`). -/
theorem DividedSplitting.excerpt_exists_isGlued : ∃ L, V.IsGlued s L := by
  choose t hs using (reduction_surjective _ <| s · ·)
  obtain ⟨U, -, D, -, P, Q⟩ :=
    isValuationPair_Ohat.top.hermite .inr ((of t).fromRows (O.genIntAdele • 1))
  obtain ⟨L, e⟩ := DividedLattice.exists_reducedInverse_eq (O := O) ((fromBlocks U.1.toBlocks₂₂
    (inclMatrix (Ô E) V.fixedEmb * (inclMatrix (Ô E) z)ᵀ) 0 (.diagonal (if · ∈ Set.range z then 1
    else O.genIntAdele))).reindex V.ε V.ε) ((fromBlocks D (-D.submatrix id V.fixedEmb *
    (inclMatrix (Ô E) z)ᵀ) 0 (.diagonal (if · ∈ Set.range z then O.genIntAdele else 1))).reindex
    V.ε V.ε) (by simp +contextual [← mul_inclMatrix, ← U.1.toBlocks₂₂.mul_assoc,
                   inclMatrix_transpose_mul, Matrix.mul_assoc
                   _ _ᵀ, show U.1.toBlocks₂₂ * D = O.genIntAdele • 1 from congr(toRows₂ $P).symm]
                 simp [entrywise, reindex_equiv V.ε, inclMatrix, diagonal_apply, mul_sum])
  apply_fun (·.map O.chosenModulusSq.reduction) at P Q
  simp [map_smul', (Matrix.ext hs : (of t).map O.chosenModulusSq.reduction = s)] at P Q
  refine ⟨L, fun x c ↦ .trans ?_ (Finset.sum_congr rfl fun Y _ ↦ if_congr (P := x.submatrix O.incl
    id = Y⁻¹.1 ∧ L.reducedInverse * x = V.genResidue • inclMatrix _ O.incl) ?_ rfl rfl),
    ((isValuationPair_resRing _).exists_mul_clear_cols s V.dividedEmb).imp fun K h ↦ ?_⟩
  · split_ifs with h <;> simp [h]
    have ⟨Y, f⟩ := V.exists_congruenceGroup_inv_eq_one_sub (Y := 1 - x.submatrix O.incl id)
      (Matrix.ext (by simpa [e, ← V.ε_ι, apply_ite, mul_apply, inclMatrix, diagonal_apply,
      mul_sub, reindex_equiv V.ε] using congrFun₂ h.symm <| O.incl ·))
    simp at f; rw [← f]; norm_cast; simp
  · erw [show ∀ X Y : Matrix N r O.chosenModulusSq.ResRing, V.stackOverGenScalar s * X =
      V.stackOverGenScalar s * Y ↔ D.map O.chosenModulusSq.reduction * X =
      D.map O.chosenModulusSq.reduction * Y by grind [Matrix.mul_assoc, stackOverGenScalar],
      ← Units.mul_eq_one_iff_eq_inv, ← inclMatrix_transpose_mul, ←
      mul_left_inj_of_invertible (m := n) Y.1, smul_mul, ← Matrix.mul_smul,
      (mul_smul_one ..).symm.trans Y.2, Matrix.mul_assoc, L.reducedInverse.mul_assoc]
    generalize x * Y.1.1 = X
    simp +contextual [e, entrywise, reindex_equiv V.ε, ← V.ε_ι, inclMatrix,
      apply_ite O.chosenModulusSq.reduction, diagonal_apply, iff_def, sum_mul, sum_comm]
    grind
  simp [e, ← submatrix_map, reindex_equiv V.ε, mul_apply, -map_apply]
  simp +contextual [↓← mul_apply (M := D.map _), ← Q, Matrix.mul_assoc, h, mul_sum, ← map_mul, sq,
    mul_apply (N := fromRows _ _), mul_left_comm V.genResidue, reduction_levelModulus_eq_zero_iff.2,
    mul_assoc, ← mul_assoc V.genResidue]

end
