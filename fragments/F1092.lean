-- Excerpt of grh-compact New/Rows/GluedFormTheta.lean:308 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.GluedFormTheta

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option pp.unicode.fun true

open Finset _root_.Nat CMLattice ComplexConjugate Fintype IsUltrametricDist Matrix Modulus
  MvPowerSeries PadicInt Parameters Real Sum
variable {E r n N m a} [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N] [Fintype m] [Fintype
  a] [WeilData E] {O : AuxPair E r n} {z} (V : DividedSplitting N m a O z) (s :
  Matrix a N O.chosenModulusSq.ResRing) (L : DividedLattice O)
attribute [-simp] coe_units_inv Set.Sum.elim_range Sum.elim_inl Sum.elim_inr
variable {L : DividedLattice O} {s : Matrix a N O.chosenModulusSq.ResRing} {b b'} (H :
  V.IsGlued s L) (hb : b * b' = O.b)

omit [Fintype a] in
/-- The theta lift of the point form of v at hγ is conj(β_L·K), β_L = `DividedLattice.weilScalar`,
K the kernel at h
with polynomial P_v̄ and datum ∏_Q ψ(det S_e) where GS = ϖ·inc mod ϖ², else 0; G =
`DividedLattice.reducedInverse`. -/
lemma DividedSplitting.excerpt_theta_pointForm e v g h :
  O.θ (pointForm (h * L.γ) (fun _ ↦ inclMatrix_mulVecLin_injective O.incl _) e v) g = conj
  (L.weilScalar * modKernelI O.W O.a O.b (O.levelModulus 2) (fun S ↦
  ite (L.reducedInverse * S.map reduceToR₀ = V.genResidue • inclMatrix _ O.incl) (∏ i, O.ψ _
  ((S.map (levelResidueAt (inr i))).submatrix e id).det) 0) (O.harmonicPoly (star v)) g h) := by
  erw [_root_.theta_pointForm, ← mul_one g, ← Prod.one_mk_mul_one_mk, modKernel, ← Prod.mk_mul_mk,
    pairTheta_mul,
    pairWeil_integrated_fin, pairWeil_name_on (disjoint_places_star _), (_ : detOn _ _ = _)]
  simp [pairTheta, ← V.genResidue_smul_eq_iff, DividedLattice.weilScalar]; congr with y
  simp [liftFn_apply, vecToMat, ← ext_iff, mul_apply, DividedLattice.reducedInverse, ← map_mul,
    ← map_sum, Matrix.map]
  split <;> rename_i h
  · rw [dite_eq_left]; congr! 8
    · ext; simp [matToVec, mul_apply, mul_sum]; ring
    · congrm ⟦⟨_ * ?_, _⟩⟧
      set_option synthInstance.maxHeartbeats 200000 in
      simpa using! congr($(Matrix.map_mul.trans congr($(atPlace_twistPlace_eq_one
        (inv_mem L.mem_supportedOn) _).1 * _)) _ _)
    simp [idem_mul_mem_Ô]; exact fun a b w
      m ↦ by simpa [mul_assoc, mul_left_comm, ← mul_sum, matToVec, ← mul_apply, ← Matrix.mul_assoc,
      m, genIdele_apply_of_notMem fun ⟨i, e⟩ ↦ (disjoint_places_star _).le_bot ⟨m,
      places_levelModulus.ge ⟨inl i, e⟩⟩] using mem_Ô.1 (sum_mem (t := univ) fun c _ ↦
      mul_mem (star_mem_Ô (U.inv_val_eq_conjTranspose L.γ ▸ L.integral c a :)) (h c b)) w
  split_ifs with _ H; absurd h; peel H
  simpa [matToVec, mul_assoc, mul_apply, mul_sum, mul_left_comm, inclMatrix, sq,
    reduction_levelModulus_eq_zero_iff.2, ← map_mul,
    reduction_levelModulus_eq_zero_iff, ← map_sum] using congr(V.genResidue * $this)
  all_goals have := L.mem_supportedOn; aesop (add simp [places_levelModulus,
    atPlace_twistPlace_eq_one, Set.Sum.elim_range])
