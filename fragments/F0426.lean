-- Excerpt of grh-compact New/Rows/GluedFormTheta.lean:372 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.GluedFormTheta

open Finset _root_.Nat CMLattice ComplexConjugate Fintype IsUltrametricDist Matrix Modulus
  MvPowerSeries PadicInt Parameters Real Sum
variable {E r n N m a} [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N] [Fintype m] [Fintype
  a] [WeilData E] {O : AuxPair E r n} {z} (V : DividedSplitting N m a O z) (s :
  Matrix a N O.chosenModulusSq.ResRing) (L : DividedLattice O)
variable {L : DividedLattice O} {s : Matrix a N O.chosenModulusSq.ResRing} {b b'} (H :
  V.IsGlued s L) (hb : b * b' = O.b)
include H hb

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- If `DividedSplitting.IsGlued` s L and bb′ = O.b, the theta lift at g of ∑_h
`DividedSplitting.productForm`(h, h′)(conj(c·y(h)), η), class sum at level `rowFixingLevel`, is
conj(β_L c)·∑_Y conj(`cosetKernelSum`(y)·θ^{W,V°}[1_{inc z}, η̄](·, h′)) at gỸ, over Y ∈ GL_r(O/M²),
Y ≡ 1 mod M, Ỹ lifts. -/
theorem DividedSplitting.excerpt_theta_stdClassSum_productForm h' c y η g : O.θ (stdClassSum (rowFixingLevel _
  (V.stackOverGenScalar s) V.fixedEmb) fun h ↦ V.productForm L (h, h') (star (c • y h)) η) g = conj
  (L.weilScalar * c) * ∑ Y : V.congruenceGroup, let g := g * (liftMod Y.1).1
  conj (cosetKernelSum O b (V.stackOverGenScalar s) V.fixedEmb y g * modKernelI O.W O.a b'
    O.chosenModulusSq (Pi.single (inclMatrix _ z) 1) (letterPoly O.signs O.ord (-1) _ (star η)) g
    h') := show (.proj g ∘ₗ O.θ) _ = _ by simp [cosetKernelSum, map_classSum, ← classSum_sum,
  mul_classSum, ↓V.theta_productForm H hb, ← modKernelBilin_apply, mul_sum, mul_assoc]

