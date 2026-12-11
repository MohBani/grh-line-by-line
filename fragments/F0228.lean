-- Excerpt of grh-compact New/Rows/MemberOrthogonality.lean:35 at commit 72fead1, modified as described in REFERENCE.md.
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

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- Let O satisfy `FitsParams`, with ψ ≠ 1 on Q, 2r + 2N + 3 < n, and Ξ killed by θ, the
reflection sums and the
Hecke polynomial at `AuxPair.testValue` w. Then each conjugate matrix coefficient of Ξ has theta
lift zero to W ⊕ H^N (character aυ^N) for data that are the vacuum off the level.

Non-lifts sharing one Hecke root have zero theta periods. -/
theorem excerpt_descentsVanish_hypSum u : DescentsVanish (hypSum N O.W) (stdSpace E n) (O.a *
  WeilData.upsilonU1 ^ card N) O.places.conjClosureᶜ (star (algFormCoeff 1 (gramForm u) Ξ.1)) := by
  have p := pairWeil_integrated O.W (stdSpace E n) O.a O.b
  simp [theta_eq_smul_star_lift_swap, -card_pi] at h0
  refine' descentsVanish_add_planes (descentsVanish_of_reflectionSum _ hQ hM fun P ↦ funext fun g ↦
    highestVector_cyclic (O.isHCParam_paramV · |>.1) O.detExp (.proj g ∘ₗ liftBilin _ _ ∘ₗ ⟨⟨fun u ↦
    ⟨_, (isAutomorphic_star_algFormCoeff (gramForm u) Ξ).mem_rapidFunctions⟩, _⟩, _⟩) u
    (.inr fun x ↦ _)) (removePlanes ..) _ hw _ (by grind [star_star]) (by simp [funext_iff,
    ← algFormCoeff_algFormRep, ↓mem_levelSpace.1 (Ξ.mem_sphericalAt hS)]) _
    ((map_heckePolyOp ((starLinearEquiv ℂ).1 ∘ₛₗ _) _ (by simp [funext_iff,
    algFormCoeff_algFormRep])).symm.trans ((congrArg _ congr(($hH).1)).trans (map_zero _))) hn
  any_goals simp [↓isAutomorphic_star_algFormCoeff, algFormCoeff,
    funext_iff, ↓HasWeight.charUnramifiedAt, testValue, frobValue]
  simpa [algFormCoeff_apply, ← gramForm_conjWeylRep (e := O.detExp) x (highestVector _ _),
    liftBilin, pairWeil_apply, realConv, lift, mul_left_comm _ _⁻¹, mul_assoc] using
    congrFun (((pairThetaKer ..).swap.lift_omega_left (isAutomorphic_star_algFormCoeff _ Ξ)
    (x⁻¹, 1)).symm.trans (congr(lift _ $(p ..) _).trans (((hO.isEdge.2.lift_isForm_and_eq_realConv _
    (by simp [realPairWeil_polyVector, negCount])).choose_spec _ (by simp [p])
    (isForm_ofAlgForm O.isHCParam_paramV Ξ.1).conj).2.trans (congrArg _ h0)))) g

