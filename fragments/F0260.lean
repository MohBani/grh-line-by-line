-- Excerpt of grh-compact New/Forms/AuxiliaryPair.lean:145 at commit 72fead1, modified as described in REFERENCE.md.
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
/-- If W ≠ 0 and l fits O, then P_{v⁺}, with v⁺ = `highestVector` for l' = `AuxPair.paramV`, is an
edge e_l → e_{l'} for the real Weil representation `realPairWeil` of weights r₋ and ⌊n/2⌋ plus the
weight of μ (edge: `IsEdge`; e_l = `typeKernel` l). -/
theorem AuxPair.FitsParams.excerpt_isEdge [Nonempty r] {l} (h : O.FitsParams l) :
    IsEdge (realPairWeil (fun _ ↦ negCount O.signs) ((card n / 2 : ℕ) + O.weight ·))
  (typeKernel l O.signs) (typeKernel O.paramV 1) (O.harmonicPoly (highestVector _ O.paramV)) :=
  h.exists_isJointHarmonic.elim (by simp_all [isEdge_of_isJointHarmonic, Nonempty.map O.incl])

