-- Excerpt of grh-compact New/Forms/AuxiliaryPair.lean:97 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- If the first weight is the number of negative signs of s, then (1, y), y in ∏_w U(n), acts
on the Fock vector of `fockLetters` of F for sign c by substituting yᵀ (c = 1) or y⁻¹ (c =
−1) in F. -/
theorem excerpt_realPairWeil_fockLetters (s : r → _) ord γ' (y : GInf E 1) c F :
    realPairWeil (n' := n) (s := s) (fun _ ↦ negCount s) γ' (1, y) (fockLetters s ord c F) =
  fockLetters s ord c (rowSubst (fun τ ↦ ite (c = 1) (y τ).1.1ᵀ (y τ)⁻¹.1.1) F) := by
  simp [realPairWeil_polyVector, fockLetters, rowSubst, MvPolynomial.bind₁_bind₁, smul_sum]
  congr!; convert sum_comm; aesop

