-- Excerpt of grh-compact New/Rows/GluedFormTheta.lean:343 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.GluedFormTheta

seal Finset.univ Finset.sum Finset.prod
open Finset _root_.Nat CMLattice ComplexConjugate Fintype IsUltrametricDist Matrix Modulus
  MvPowerSeries PadicInt Parameters Real Sum
variable {E r n N m a} [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N] [Fintype m] [Fintype
  a] [WeilData E] {O : AuxPair E r n} {z} (V : DividedSplitting N m a O z) (s :
  Matrix a N O.chosenModulusSq.ResRing) (L : DividedLattice O)
attribute [-simp] coe_units_inv Set.Sum.elim_range Sum.elim_inl Sum.elim_inr
variable {L : DividedLattice O} {s : Matrix a N O.chosenModulusSq.ResRing} {b b'} (H :
  V.IsGlued s L) (hb : b * b' = O.b)
include H hb

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For L glued for s and bb′ = O.b, the theta lift of the form of y·η at (h, h′) is the
conjugate of β_L·S, with S the sum, over Y ≡ 1 mod ϖ, of the Y-translates of a product of
kernels on V″ (for y) and V° (for η). -/
theorem DividedSplitting.excerpt_theta_productForm h h' y η g : O.θ (V.productForm L (h, h') y η) g = conj
  (L.weilScalar * ∑ Y : V.congruenceGroup, let g := g * (liftMod Y.1).1
  modKernelI O.W O.a b _ (columnDatum (charOfTamePart _ O.ψ) reduceToR₀ (V.stackOverGenScalar s)
    V.fixedEmb) (letterPoly O.signs O.ord 1 _ (star y)) g h *
  modKernelI O.W O.a b' O.chosenModulusSq (Pi.single (inclMatrix _ z) 1)
    (letterPoly O.signs O.ord (-1) _ (star η)) g h') := by
  erw [V.theta_pointForm]
  simp_rw [modKernel, ← modDatum_factor levelModulus_ideal_le, ← modKernel.eq_1, ← modKernelI_block
    V.ε, hb, modKernel_mul_Kf_left, ← modKernelBilin_apply, ← LinearMap.sum_apply, ← map_sum]
  congr; ext
  simp [← ite_and, ← submatrix_map, columnDatum, reduceAt_liftMod_congruenceGroup,
    H.indicator_eq_sum, O.hasWeight.hasWeight_rankTwist.apply_det_eq_prod O.apart.1 O.tame_eq_one]
  congr!
  simp [finprod_eq_prod_of_fintype, RingHom.map_det, ← submatrix_map, -Matrix.map_mul,
    show charOfTamePart _ _ _ = ∏ᶠ j, O.ψ _ (levelResidueAt j _) from (finprod_comp_equiv
    (.trans (.ofInjective _ O.apart.1) (Set.equivOfEq places_levelModulus.symm))).symm]
  rw [@Finset.prod_eq_one O.ChosenIndex]; simp [Kf.reduceAt_eq_one_of_atPlace (w :=
    O.placeAt (inr _)) (atPlace_twistPlace_eq_one (liftMod_mem_supportedOn _) _)]; rfl
  intros; rw [← Function.id_comp id, ← submatrix_submatrix, submatrix_map,
    (V.genResidue_smul_eq_iff _ V.fixedEmb).1
    (by simp_all [stackOverGenScalar, ← submatrix_map, fromRows_ext_iff])]; simp [inclMatrix]
  simp [show star _ = _ from map_cartanProduct V.low.1 V.low.2 _ _ _ conj, V.low, HasColumnsBelow,
    AuxPair.harmonicPoly, mixedCartan_mulVec_cartanProduct, letterPoly,
    rowSubst, fockLetters, inclMatrix, MvPolynomial.rename_bind₁, MvPolynomial.bind₁_bind₁]; rfl

