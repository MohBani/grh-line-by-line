-- Excerpt of grh-compact New/Rows/GluedFormTheta.lean:194 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- If C and G are matrices over Ô with CG = ϖ·1, then some L has ϖγ⁻¹ ≡ G modulo M². -/
theorem DividedLattice.excerpt_exists_reducedInverse_eq (C G : Matrix n n (Ô E)) (h : C * G = O.genIntAdele •
  1) : ∃ L : DividedLattice O, L.reducedInverse = G.map O.chosenModulusSq.reduction := by
  let c := cutGL (idem_mul_self O.chosenModulusSq.places)
    ⟨C.map (Ô E).subtype, O.genIdele⁻¹.1 • G.map (Ô E).subtype, ?e, mul_eq_one_comm.1 ?e⟩
  case e => ext; simp [← Matrix.map_mul, h, apply_ite, -Subring.coe_subtype]
  have e := idem_mul_star O.chosenModulusSq.disjoint_places_star
  have k : Commute (star c) c := Units.ext (by
    simp [c, cutGL, mul_add, add_mul, smul_smul, e, mul_comm]; ac_rfl)
  refine ⟨⟨⟨star c⁻¹ * c, Units.val_inj.2 (by simp [k.inv_right.eq] : star (_ * c) * 1 * _ = 1)⟩,
    by simp +contextual [Gf.atPlace, c, map_evalAt_cutGL, Units.ext_iff,
    evalAt_star_GL (star_star _), places_levelModulus_false], fun a b ↦ ?_⟩, Matrix.ext fun a b ↦
    reduction_congr _ fun w m ↦ ?_⟩ <;> simp (maxDischargeDepth := 5) [c, cutGL, mul_add, add_mul,
    e, mul_left_comm O.genIdele.1, ← mul_assoc (star _), mul_comm (star _),
    star_mem_Ô, O.genIntAdele.2, add_mem, mul_mem, sub_mem, ite_mem]
  split <;> simp [idem_apply] <;> grind [disjoint_places_star]

end
