-- Excerpt of grh-compact New/Forms/AuxiliaryPair.lean:153 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- For x in the real group of V and k in the level of the auxiliary pair, ω(1, (x, k)) sends
J(ξ) to χ(k) J(ρ(x)ξ), where J(ξ) is the datum `AuxPair.fockDatum` at the conjugate vector ξ̄, ρ =
`conjWeylRep`, χ = `AuxPair.levelChar`. -/
theorem AuxPair.excerpt_pairWeil_fockDatum x k ξ : O.pairThetaKernel.ω (1, x, k.1) (O.fockDatum (star ξ)) =
  O.levelChar k • O.fockDatum (star (conjWeylRep _ O.detExp x ξ)) := by erw
  [pairWeil_integrated_all, realPairWeil_harmonicPoly, O.pairWeil_upsilon 1 ⟨k, _⟩] <;> aesop

