-- Excerpt of grh-compact New/Forms/AuxiliaryPair.lean:106 at commit 72fead1, modified as described in REFERENCE.md.
import New.Forms.AuxiliaryPair

open Finset Kf MatMul Matrix MulChar Fintype PolyRep
variable {E n n'} [Field E] [CMType E] [Fintype n] [Fintype n'] [WeilData E] (O : AuxPair E n n')
variable {E : _} {r} {n : _} [Field E] [CMType E] [Fintype r] [Fintype n] (O :
  AuxPair E r n)
attribute [local simp] negCount

set_option autoImplicit false in
set_option relaxedAutoImplicit false in
set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 4000000 in
/-- In the real Weil representation of the auxiliary pair with weights r₋ and any γ', a real
point y of U(V) sends the Fock vector of the harmonic polynomial P at conj(ξ) to that of P
at conj(ρ(y)ξ), ρ = `conjWeylRep`. -/
lemma AuxPair.excerpt_realPairWeil_harmonicPoly {γ'} y ξ : realPairWeil (s := O.signs) (s' := 1) (fun _ ↦
  negCount O.signs) γ' (1, y) (O.harmonicPoly (star ξ))
  = O.harmonicPoly (star (conjWeylRep _ O.detExp y ξ)) := by
  erw [star_mulVec, weylRep_map, ← mulVec_transpose]
  simp [harmonicPoly, conjTranspose_transpose, Function.comp_def,
    MixedCartanEmbedding.intertwines, -mulVec_mulVec]
  open Calc in rw [pi_eq_sum_univ' (_ *ᵥ _)]
  simp [by simpa [realPairWeil_polyVector, polyVector_injective.eq_iff] using
    realPairWeil_fockLetters O.signs O.ord γ' y, mulVec_sum, sum_prod_type, ← vec_single,
    realPairWeil_polyVector, single_eq_single_vecMulVec_single, letterPoly, -mulVec_single]
