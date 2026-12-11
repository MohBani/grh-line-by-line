-- Excerpt of grh-compact New/Forms/AuxiliaryPair.lean:169 at commit 72fead1, modified as described in REFERENCE.md.
import New.Forms.AuxiliaryPair

open Finset Kf MatMul Matrix MulChar Fintype PolyRep
variable {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] [WeilData E] (O : AuxPair E n n')
variable {E : _} {r} {n : _} [Field E] [CMType E] [Fintype r] [Fintype n] (O :
  AuxPair E r n)
attribute [local simp] negCount
variable [WeilData E]

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- For a form Ξ on V, the lift θΞ to W is dim V_λ' · [K₀ : level] times the complex conjugate
of the descent of conj(F_Ξ) with datum P_{v⁺} ⊗ Υ, where F_Ξ and v⁺ are taken for the
parameter `AuxPair.paramV`. -/
theorem AuxPair.excerpt_theta_eq_smul_star_lift_swap Ξ : O.θ Ξ = (card (WeylIndex n O.κ) * stdLevelIndex
  O.levelGroup : ℂ) • star (Space.lift O.pairThetaKernel.swap
  (O.fockDatum (highestVector _ O.paramV)) (star (ofAlgForm O.paramV 1 Ξ.1))) := by
  ext y; simp [Space.lift, ← integral_conj, -Fintype.card_pi]
  have H k g := levelSpace_smoothFormRep_apply Ξ.2 1 g k ▸ O.conjKernel_equivariant _ _ _ y g
  erw [← star_highestVector, Space.integral_mul_eq_classIntegral O.isHCParam_paramV O.levelGroup
    ((O.pairThetaKernel.swap.isAutomorphic _ (by erw [pairWeil_integrated_fin O.W,
    (exists_level_pairWeil _ _ O.auxDatum.2).choose_spec.choose_spec _ (one_mem _) · ·]) y).conj)
    (O.conjKernel y) (by simpa [← pairTheta_mul]
    using! congr(star <| pairTheta _ _ O.a O.b $(O.pairWeil_fockDatum · 1 _) ⟨_, 1, ·⟩)),
    classIntegral_eq_classSum (by simpa using! H)]; simp [field, θ, -Fintype.card_pi]

