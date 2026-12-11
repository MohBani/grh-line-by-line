-- Excerpt of grh-compact New/Rows/MemberOrthogonality.lean:126 at commit 72fead1, modified as described in REFERENCE.md.
import New.Rows.MemberOrthogonality

open AutChar ComplexConjugate Fintype G Gf MatMul Matrix MeasureTheory AuxPair Prod Space Sum
  ThetaKernel
variable {E r n N a l} [Field E] [CMType E] [Fintype r] [Fintype n] [Fintype N] [Fintype l]
    [WeilData E] {O : AuxPair E r n} {z} (V : DividedSplitting N l a O z) {l₀} [Nonempty r] (hO :
  O.FitsParams l₀) (hQ : ∀ i, O.ψ (O.twistPlace i) ≠ 1) {Ξ} (hM :
  ∀ (i) (v : (x : O.ChosenIndex) → _), v i ≠ 0 → (O.formAction.asAlgebraHom
  (piTensorElem fun i ↦ reflectionSum (O.ψ _) (v i))) Ξ = 0) (h0 : O.θ Ξ = 0) {w} {hw : _ ≠ w} {hS}
  (hH : O.heckePolyOnForms hw hS (O.testValue w) Ξ = 0) (hn : 2 * card r + 2 * card N + 3 < card n)
include hO hQ hM h0 hH hn
set_option backward.isDefEq.respectTransparency false

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let O satisfy `FitsParams`, ψ ≠ 1 on Q, 2|r| + 2|N| + 3 < |n|, M² = (ϖ), and Ξ killed by θ,
the reflection
sums and one Hecke polynomial at `AuxPair.testValue`. Then the level-ϖ class sum over h of
⟨`DividedSplitting.productForm`(x, h)(y, conj `kernelVector`(g, h)), Ξ⟩ vanishes. -/
lemma DividedSplitting.excerpt_stdClassSum_inner_productForm_eq_zero {ϖ} [Fact (ϖ ≠ 0)] (t :
  O.chosenModulusSq.ideal = .span {ϖ}) L x y b Ψ g : stdClassSum (principalLevel l ϖ) (fun h ↦
  inner ℂ (V.productForm L (x, h) y (star (kernelVector O b O.chosenModulusSq Ψ _ g h))) Ξ) = 0 :=
  stdClassSum_period_eq_zero hO hQ hM h0 hH hn V.ε (fun _ ↦ inclMatrix_mulVecLin_injective ..) (𝔪 :=
  O.chosenModulusSq) (cartanProduct V.ε 1 y ∘ₛₗ (starLinearEquiv ℂ).1) (fun g u ζ h ↦ by
    simp [conjWeylRep, weylRep_cartanProduct, V.low, HasColumnsBelow]
    simp [cartanProduct, weylRep, star_mulVec, ← mulVec_transpose, conjTranspose_transpose,
      V.low.2.schur_mul_schur, ← map_inv, by simpa using (U.form_mul_inv_eq <| g ·)]
    congr! 6 <;> simp [h, entrywise, reindex_equiv V.ε]) (by simp [places_levelModulus_false])
  L.mem_supportedOn (by tauto) rfl fun k
  q ↦ have ⟨m, s⟩ := map_block_eq_blockGL O.chosenModulusSq.reduction V.ε 1 k; by
    simp_all [Modulus.mem_principalLevel_iff t,
      Modulus.reductionK₀]; peel L.reduceAt_conj_eq_one _ s; simp [*]
